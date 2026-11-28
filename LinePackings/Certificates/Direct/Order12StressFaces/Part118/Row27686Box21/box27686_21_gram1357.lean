module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1337_right.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_21_gram1357_run0 : Option (Grid 12) := box27686_21_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1357_run0_eq : (box27686_21_gram1337_right.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_21_gram1357_run0 := by decide +kernel

private theorem box27686_21_gram1357_run : box27686_21_gram1337_right.bind (run row27686Orientation.signs 1 0x75a3) = box27686_21_gram1357_run0 :=
  box27686_21_gram1357_run0_eq

private def box27686_21_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1357_run0 0 0 1 10 (184989043624472) false).map Grid.toRows)
private def box27686_21_gram1357_left : Option (Grid 12) := box27686_21_gram1357_leftRows.map Grid.ofRows
private theorem box27686_21_gram1357_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1357_run0 0 0 1 10 (184989043624472) false = box27686_21_gram1357_left := by decide +kernel

private def box27686_21_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1357_run0 0 0 1 10 (184989043624472) true).map Grid.toRows)
private def box27686_21_gram1357_right : Option (Grid 12) := box27686_21_gram1357_rightRows.map Grid.ofRows
private theorem box27686_21_gram1357_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1357_run0 0 0 1 10 (184989043624472) true = box27686_21_gram1357_right := by decide +kernel

private theorem box27686_21_gram1358_run : box27686_21_gram1357_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1357_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1357_left

private def box27686_21_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1357_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram1358_left : Option (Grid 12) := box27686_21_gram1358_leftRows.map Grid.ofRows
private theorem box27686_21_gram1358_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1357_left 0 0 1 7 (-93538505663266) false = box27686_21_gram1358_left := by decide +kernel

private def box27686_21_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1357_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram1358_right : Option (Grid 12) := box27686_21_gram1358_rightRows.map Grid.ofRows
private theorem box27686_21_gram1358_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1357_left 0 0 1 7 (-93538505663266) true = box27686_21_gram1358_right := by decide +kernel

private def box27686_21_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1358_left.bind (run row27686Orientation.signs 32 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a451a3517351543132a043a775a3a2735371a451a3517351a051543143a775a35371a451a3517351543143a775a35371a451a34154319230321043a775a353714351a34143a72173507375a1a471547163713271973175317031))).map Grid.toRows)
private def box27686_21_gram1359_run0 : Option (Grid 12) := box27686_21_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1359_run0_eq : (box27686_21_gram1358_left.bind (run row27686Orientation.signs 32 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a451a3517351543132a043a775a3a2735371a451a3517351a051543143a775a35371a451a3517351543143a775a35371a451a34154319230321043a775a353714351a34143a72173507375a1a471547163713271973175317031)) = box27686_21_gram1359_run0 := by decide +kernel

private def box27686_21_gram1359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1359_run0.bind (run row27686Orientation.signs 32 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a451a3517351543132a043a775a3a2735371a451a3517351a051))).map Grid.toRows)
private def box27686_21_gram1359_run32 : Option (Grid 12) := box27686_21_gram1359_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1359_run32_eq : (box27686_21_gram1359_run0.bind (run row27686Orientation.signs 32 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a451a3517351543132a043a775a3a2735371a451a3517351a051)) = box27686_21_gram1359_run32 := by decide +kernel

private def box27686_21_gram1359_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1359_run32.bind (run row27686Orientation.signs 32 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a273))).map Grid.toRows)
private def box27686_21_gram1359_run64 : Option (Grid 12) := box27686_21_gram1359_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1359_run64_eq : (box27686_21_gram1359_run32.bind (run row27686Orientation.signs 32 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a273)) = box27686_21_gram1359_run64 := by decide +kernel

private def box27686_21_gram1359_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1359_run64.bind (run row27686Orientation.signs 8 0x43a775a3a2735371a4517351a051a341))).map Grid.toRows)
private def box27686_21_gram1359_run96 : Option (Grid 12) := box27686_21_gram1359_run96Rows.map Grid.ofRows
private theorem box27686_21_gram1359_run96_eq : (box27686_21_gram1359_run64.bind (run row27686Orientation.signs 8 0x43a775a3a2735371a4517351a051a341)) = box27686_21_gram1359_run96 := by decide +kernel

private theorem box27686_21_gram1359_run : box27686_21_gram1358_left.bind (run row27686Orientation.signs 104 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a451a3517351543132a043a775a3a2735371a451a3517351a051543143a775a35371a451a3517351543143a775a35371a451a34154319230321043a775a353714351a34143a72173507375a1a471547163713271973175317031) = box27686_21_gram1359_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a451a3517351543132a043a775a3a2735371a451a3517351a051543143a775a35371a451a3517351543143a775a35371a451a34154319230321043a775a353714351a34143a72173507375a1a471547163713271973175317031 box27686_21_gram1359_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a451a3517351543132a043a775a3a2735371a451a3517351a051 box27686_21_gram1359_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a273 box27686_21_gram1359_run64_eq (box27686_21_gram1359_run96_eq)))

private def box27686_21_gram1359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1359_run96 0 0 1 10 (173557726379321) false).map Grid.toRows)
private def box27686_21_gram1359_left : Option (Grid 12) := box27686_21_gram1359_leftRows.map Grid.ofRows
private theorem box27686_21_gram1359_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1359_run96 0 0 1 10 (173557726379321) false = box27686_21_gram1359_left := by decide +kernel

private def box27686_21_gram1359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1359_run96 0 0 1 10 (173557726379321) true).map Grid.toRows)
private def box27686_21_gram1359_right : Option (Grid 12) := box27686_21_gram1359_rightRows.map Grid.ofRows
private theorem box27686_21_gram1359_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1359_run96 0 0 1 10 (173557726379321) true = box27686_21_gram1359_right := by decide +kernel

private def box27686_21_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1359_left.bind (run row27686Orientation.signs 32 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a3415431703150314031a62132a0a9409840974084a743a761a5a67587a375a392a390a380a370a3a27352732173a653765363525371a4517351a051a341543170315031403132a0a94043a775a390a3a273527363725371a4517351a051a34154315031403132a0a94043a775a390a3a273a4715371a4517351a051a3415431503132a0a940))).map Grid.toRows)
private def box27686_21_gram1360_run0 : Option (Grid 12) := box27686_21_gram1360_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1360_run0_eq : (box27686_21_gram1359_left.bind (run row27686Orientation.signs 32 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a3415431703150314031a62132a0a9409840974084a743a761a5a67587a375a392a390a380a370a3a27352732173a653765363525371a4517351a051a341543170315031403132a0a94043a775a390a3a273527363725371a4517351a051a34154315031403132a0a94043a775a390a3a273a4715371a4517351a051a3415431503132a0a940)) = box27686_21_gram1360_run0 := by decide +kernel

private def box27686_21_gram1360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1360_run0.bind (run row27686Orientation.signs 32 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a3415431703150314031a62132a0a9409840974084a743a761a5a67587a375a392a390a380a370a3a27352732173a653765363525371a4517351a051a3415431703150314031))).map Grid.toRows)
private def box27686_21_gram1360_run32 : Option (Grid 12) := box27686_21_gram1360_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1360_run32_eq : (box27686_21_gram1360_run0.bind (run row27686Orientation.signs 32 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a3415431703150314031a62132a0a9409840974084a743a761a5a67587a375a392a390a380a370a3a27352732173a653765363525371a4517351a051a3415431703150314031)) = box27686_21_gram1360_run32 := by decide +kernel

private def box27686_21_gram1360_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1360_run32.bind (run row27686Orientation.signs 32 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a34154317031))).map Grid.toRows)
private def box27686_21_gram1360_run64 : Option (Grid 12) := box27686_21_gram1360_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1360_run64_eq : (box27686_21_gram1360_run32.bind (run row27686Orientation.signs 32 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a34154317031)) = box27686_21_gram1360_run64 := by decide +kernel

private def box27686_21_gram1360_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1360_run64.bind (run row27686Orientation.signs 23 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a651))).map Grid.toRows)
private def box27686_21_gram1360_run96 : Option (Grid 12) := box27686_21_gram1360_run96Rows.map Grid.ofRows
private theorem box27686_21_gram1360_run96_eq : (box27686_21_gram1360_run64.bind (run row27686Orientation.signs 23 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a651)) = box27686_21_gram1360_run96 := by decide +kernel

private theorem box27686_21_gram1360_run : box27686_21_gram1359_left.bind (run row27686Orientation.signs 119 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a3415431703150314031a62132a0a9409840974084a743a761a5a67587a375a392a390a380a370a3a27352732173a653765363525371a4517351a051a341543170315031403132a0a94043a775a390a3a273527363725371a4517351a051a34154315031403132a0a94043a775a390a3a273a4715371a4517351a051a3415431503132a0a940) = box27686_21_gram1360_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a3415431703150314031a62132a0a9409840974084a743a761a5a67587a375a392a390a380a370a3a27352732173a653765363525371a4517351a051a341543170315031403132a0a94043a775a390a3a273527363725371a4517351a051a34154315031403132a0a94043a775a390a3a273a4715371a4517351a051a3415431503132a0a940 box27686_21_gram1360_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a3415431703150314031a62132a0a9409840974084a743a761a5a67587a375a392a390a380a370a3a27352732173a653765363525371a4517351a051a3415431703150314031 box27686_21_gram1360_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a34154317031 box27686_21_gram1360_run64_eq (box27686_21_gram1360_run96_eq)))

def box27686_21_gram1360 : Tree 12 := .close 119 0x928198619261826196318621632132a0914086b963a996b898b661a596a381a390a39873a273827321739143a6517351a3414031a6218621632132a0a940974086b943a761a5a67587a396a375a381a390a370a39873a27382732173967263525371a4517351a051a3415431703150314031a62132a0a9409840974084a743a761a5a67587a375a392a390a380a370a3a27352732173a653765363525371a4517351a051a341543170315031403132a0a94043a775a390a3a273527363725371a4517351a051a34154315031403132a0a94043a775a390a3a273a4715371a4517351a051a3415431503132a0a940
private theorem box27686_21_gram1360_checked : box27686_21_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1359_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1360_run (by decide +kernel)

private def box27686_21_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1359_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1361_run0 : Option (Grid 12) := box27686_21_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1361_run0_eq : (box27686_21_gram1359_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1361_run0 := by decide +kernel

private theorem box27686_21_gram1361_run : box27686_21_gram1359_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1361_run0 :=
  box27686_21_gram1361_run0_eq

def box27686_21_gram1361 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1361_checked : box27686_21_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1359_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1361_run (by decide +kernel)

def box27686_21_gram1359 : Tree 12 := .split 104 0x43a775a3a2735371a4517351a051a34154315031403132a043a775a3a2735371a4517351a341543132a043a775a35371a4517351a341543143a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a4517351a341543132a043a775a3a2735371a451a3517351543132a043a775a3a2735371a451a3517351a051543143a775a35371a451a3517351543143a775a35371a451a34154319230321043a775a353714351a34143a72173507375a1a471547163713271973175317031 1 10 (173557726379321) box27686_21_gram1360 box27686_21_gram1361
private theorem box27686_21_gram1359_checked : box27686_21_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1358_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1359_run box27686_21_gram1359_left_eq box27686_21_gram1359_right_eq box27686_21_gram1360_checked box27686_21_gram1361_checked

private def box27686_21_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1358_right.bind (run row27686Orientation.signs 5 0x92303270a47197317031))).map Grid.toRows)
private def box27686_21_gram1362_run0 : Option (Grid 12) := box27686_21_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1362_run0_eq : (box27686_21_gram1358_right.bind (run row27686Orientation.signs 5 0x92303270a47197317031)) = box27686_21_gram1362_run0 := by decide +kernel

private theorem box27686_21_gram1362_run : box27686_21_gram1358_right.bind (run row27686Orientation.signs 5 0x92303270a47197317031) = box27686_21_gram1362_run0 :=
  box27686_21_gram1362_run0_eq

private def box27686_21_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1362_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram1362_left : Option (Grid 12) := box27686_21_gram1362_leftRows.map Grid.ofRows
private theorem box27686_21_gram1362_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1362_run0 0 0 3 7 (53600824158824) false = box27686_21_gram1362_left := by decide +kernel

private def box27686_21_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1362_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram1362_right : Option (Grid 12) := box27686_21_gram1362_rightRows.map Grid.ofRows
private theorem box27686_21_gram1362_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1362_run0 0 0 3 7 (53600824158824) true = box27686_21_gram1362_right := by decide +kernel

private def box27686_21_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1362_left.bind (run row27686Orientation.signs 7 0x84a787a381a3507387a1a34143a7))).map Grid.toRows)
private def box27686_21_gram1363_run0 : Option (Grid 12) := box27686_21_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1363_run0_eq : (box27686_21_gram1362_left.bind (run row27686Orientation.signs 7 0x84a787a381a3507387a1a34143a7)) = box27686_21_gram1363_run0 := by decide +kernel

private theorem box27686_21_gram1363_run : box27686_21_gram1362_left.bind (run row27686Orientation.signs 7 0x84a787a381a3507387a1a34143a7) = box27686_21_gram1363_run0 :=
  box27686_21_gram1363_run0_eq

private def box27686_21_gram1363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1363_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1363_left : Option (Grid 12) := box27686_21_gram1363_leftRows.map Grid.ofRows
private theorem box27686_21_gram1363_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1363_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1363_left := by decide +kernel

private def box27686_21_gram1363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1363_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1363_right : Option (Grid 12) := box27686_21_gram1363_rightRows.map Grid.ofRows
private theorem box27686_21_gram1363_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1363_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1363_right := by decide +kernel

private def box27686_21_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1363_left.bind (run row27686Orientation.signs 29 0x92a35031a9405273537175a3a2735371a34143a775a3904376a26372a051a341503140313270984043a7a2738073a4718471a371637153717031))).map Grid.toRows)
private def box27686_21_gram1364_run0 : Option (Grid 12) := box27686_21_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1364_run0_eq : (box27686_21_gram1363_left.bind (run row27686Orientation.signs 29 0x92a35031a9405273537175a3a2735371a34143a775a3904376a26372a051a341503140313270984043a7a2738073a4718471a371637153717031)) = box27686_21_gram1364_run0 := by decide +kernel

private theorem box27686_21_gram1364_run : box27686_21_gram1363_left.bind (run row27686Orientation.signs 29 0x92a35031a9405273537175a3a2735371a34143a775a3904376a26372a051a341503140313270984043a7a2738073a4718471a371637153717031) = box27686_21_gram1364_run0 :=
  box27686_21_gram1364_run0_eq

private def box27686_21_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1364_run0 0 0 1 10 (173557726379321) false).map Grid.toRows)
private def box27686_21_gram1364_left : Option (Grid 12) := box27686_21_gram1364_leftRows.map Grid.ofRows
private theorem box27686_21_gram1364_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1364_run0 0 0 1 10 (173557726379321) false = box27686_21_gram1364_left := by decide +kernel

private def box27686_21_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1364_run0 0 0 1 10 (173557726379321) true).map Grid.toRows)
private def box27686_21_gram1364_right : Option (Grid 12) := box27686_21_gram1364_rightRows.map Grid.ofRows
private theorem box27686_21_gram1364_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1364_run0 0 0 1 10 (173557726379321) true = box27686_21_gram1364_right := by decide +kernel

private def box27686_21_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1364_left.bind (run row27686Orientation.signs 32 0x96b898b69671862176219740914086b961a596a390a3987382732173914376926352a62132a0a940974061a5a67587a375a392a381a390a3a27352732173a65396726352a341403192a032a0a940974043a7a471a051))).map Grid.toRows)
private def box27686_21_gram1365_run0 : Option (Grid 12) := box27686_21_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1365_run0_eq : (box27686_21_gram1364_left.bind (run row27686Orientation.signs 32 0x96b898b69671862176219740914086b961a596a390a3987382732173914376926352a62132a0a940974061a5a67587a375a392a381a390a3a27352732173a65396726352a341403192a032a0a940974043a7a471a051)) = box27686_21_gram1365_run0 := by decide +kernel

private def box27686_21_gram1365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1365_run0.bind (run row27686Orientation.signs 11 0x96b898b69671862176219740914086b961a596a390a3))).map Grid.toRows)
private def box27686_21_gram1365_run32 : Option (Grid 12) := box27686_21_gram1365_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1365_run32_eq : (box27686_21_gram1365_run0.bind (run row27686Orientation.signs 11 0x96b898b69671862176219740914086b961a596a390a3)) = box27686_21_gram1365_run32 := by decide +kernel

private theorem box27686_21_gram1365_run : box27686_21_gram1364_left.bind (run row27686Orientation.signs 43 0x96b898b69671862176219740914086b961a596a390a3987382732173914376926352a62132a0a940974061a5a67587a375a392a381a390a3a27352732173a65396726352a341403192a032a0a940974043a7a471a051) = box27686_21_gram1365_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b69671862176219740914086b961a596a390a3987382732173914376926352a62132a0a940974061a5a67587a375a392a381a390a3a27352732173a65396726352a341403192a032a0a940974043a7a471a051 box27686_21_gram1365_run0_eq (box27686_21_gram1365_run32_eq)

def box27686_21_gram1365 : Tree 12 := .close 43 0x96b898b69671862176219740914086b961a596a390a3987382732173914376926352a62132a0a940974061a5a67587a375a392a381a390a3a27352732173a65396726352a341403192a032a0a940974043a7a471a051
private theorem box27686_21_gram1365_checked : box27686_21_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1364_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1365_run (by decide +kernel)

private def box27686_21_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1364_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1366_run0 : Option (Grid 12) := box27686_21_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1366_run0_eq : (box27686_21_gram1364_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1366_run0 := by decide +kernel

private theorem box27686_21_gram1366_run : box27686_21_gram1364_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1366_run0 :=
  box27686_21_gram1366_run0_eq

def box27686_21_gram1366 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1366_checked : box27686_21_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1364_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1366_run (by decide +kernel)

def box27686_21_gram1364 : Tree 12 := .split 29 0x92a35031a9405273537175a3a2735371a34143a775a3904376a26372a051a341503140313270984043a7a2738073a4718471a371637153717031 1 10 (173557726379321) box27686_21_gram1365 box27686_21_gram1366
private theorem box27686_21_gram1364_checked : box27686_21_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1363_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1364_run box27686_21_gram1364_left_eq box27686_21_gram1364_right_eq box27686_21_gram1365_checked box27686_21_gram1366_checked

private def box27686_21_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1363_right.bind (run row27686Orientation.signs 28 0x61a5a653635232a0a2735273217332a021a7a67575a3a2735371a051a341403175a36372a4715371a341327075a3a173a072a47143717031))).map Grid.toRows)
private def box27686_21_gram1367_run0 : Option (Grid 12) := box27686_21_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1367_run0_eq : (box27686_21_gram1363_right.bind (run row27686Orientation.signs 28 0x61a5a653635232a0a2735273217332a021a7a67575a3a2735371a051a341403175a36372a4715371a341327075a3a173a072a47143717031)) = box27686_21_gram1367_run0 := by decide +kernel

private theorem box27686_21_gram1367_run : box27686_21_gram1363_right.bind (run row27686Orientation.signs 28 0x61a5a653635232a0a2735273217332a021a7a67575a3a2735371a051a341403175a36372a4715371a341327075a3a173a072a47143717031) = box27686_21_gram1367_run0 :=
  box27686_21_gram1367_run0_eq

private def box27686_21_gram1367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1367_run0 0 0 1 10 (172426504296653) false).map Grid.toRows)
private def box27686_21_gram1367_left : Option (Grid 12) := box27686_21_gram1367_leftRows.map Grid.ofRows
private theorem box27686_21_gram1367_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1367_run0 0 0 1 10 (172426504296653) false = box27686_21_gram1367_left := by decide +kernel

private def box27686_21_gram1367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1367_run0 0 0 1 10 (172426504296653) true).map Grid.toRows)
private def box27686_21_gram1367_right : Option (Grid 12) := box27686_21_gram1367_rightRows.map Grid.ofRows
private theorem box27686_21_gram1367_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1367_run0 0 0 1 10 (172426504296653) true = box27686_21_gram1367_right := by decide +kernel

private def box27686_21_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1367_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b921a761a590a3a273827321739671a621762132a0a94098409740914084a721a761a597a387a381a390a380a3a273217380739143769287a1a051a34150314031a62192a032a0a94043a721a761a597a392a381a390a3a27321735371a3414031a62132a0a94043a721a761a5a675a27375a1a471a051a341a031a621))).map Grid.toRows)
private def box27686_21_gram1368_run0 : Option (Grid 12) := box27686_21_gram1368_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1368_run0_eq : (box27686_21_gram1367_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b921a761a590a3a273827321739671a621762132a0a94098409740914084a721a761a597a387a381a390a380a3a273217380739143769287a1a051a34150314031a62192a032a0a94043a721a761a597a392a381a390a3a27321735371a3414031a62132a0a94043a721a761a5a675a27375a1a471a051a341a031a621)) = box27686_21_gram1368_run0 := by decide +kernel

private def box27686_21_gram1368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1368_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b921a761a590a3a273827321739671a621762132a0a94098409740914084a721a761a597a387a381a390a380a3a273217380739143769287a1a051a341))).map Grid.toRows)
private def box27686_21_gram1368_run32 : Option (Grid 12) := box27686_21_gram1368_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1368_run32_eq : (box27686_21_gram1368_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b921a761a590a3a273827321739671a621762132a0a94098409740914084a721a761a597a387a381a390a380a3a273217380739143769287a1a051a341)) = box27686_21_gram1368_run32 := by decide +kernel

private def box27686_21_gram1368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1368_run32.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621))).map Grid.toRows)
private def box27686_21_gram1368_run64 : Option (Grid 12) := box27686_21_gram1368_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1368_run64_eq : (box27686_21_gram1368_run32.bind (run row27686Orientation.signs 6 0x86b996b898b6967186217621)) = box27686_21_gram1368_run64 := by decide +kernel

private theorem box27686_21_gram1368_run : box27686_21_gram1367_left.bind (run row27686Orientation.signs 70 0x86b996b898b6967186217621984086b921a761a590a3a273827321739671a621762132a0a94098409740914084a721a761a597a387a381a390a380a3a273217380739143769287a1a051a34150314031a62192a032a0a94043a721a761a597a392a381a390a3a27321735371a3414031a62132a0a94043a721a761a5a675a27375a1a471a051a341a031a621) = box27686_21_gram1368_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x86b996b898b6967186217621984086b921a761a590a3a273827321739671a621762132a0a94098409740914084a721a761a597a387a381a390a380a3a273217380739143769287a1a051a34150314031a62192a032a0a94043a721a761a597a392a381a390a3a27321735371a3414031a62132a0a94043a721a761a5a675a27375a1a471a051a341a031a621 box27686_21_gram1368_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x86b996b898b6967186217621984086b921a761a590a3a273827321739671a621762132a0a94098409740914084a721a761a597a387a381a390a380a3a273217380739143769287a1a051a341 box27686_21_gram1368_run32_eq (box27686_21_gram1368_run64_eq))

def box27686_21_gram1368 : Tree 12 := .close 70 0x86b996b898b6967186217621984086b921a761a590a3a273827321739671a621762132a0a94098409740914084a721a761a597a387a381a390a380a3a273217380739143769287a1a051a34150314031a62192a032a0a94043a721a761a597a392a381a390a3a27321735371a3414031a62132a0a94043a721a761a5a675a27375a1a471a051a341a031a621
private theorem box27686_21_gram1368_checked : box27686_21_gram1368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1367_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1368_run (by decide +kernel)

private def box27686_21_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1367_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1369_run0 : Option (Grid 12) := box27686_21_gram1369_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1369_run0_eq : (box27686_21_gram1367_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1369_run0 := by decide +kernel

private theorem box27686_21_gram1369_run : box27686_21_gram1367_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1369_run0 :=
  box27686_21_gram1369_run0_eq

def box27686_21_gram1369 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1369_checked : box27686_21_gram1369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1367_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1369_run (by decide +kernel)

def box27686_21_gram1367 : Tree 12 := .split 28 0x61a5a653635232a0a2735273217332a021a7a67575a3a2735371a051a341403175a36372a4715371a341327075a3a173a072a47143717031 1 10 (172426504296653) box27686_21_gram1368 box27686_21_gram1369
private theorem box27686_21_gram1367_checked : box27686_21_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1363_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1367_run box27686_21_gram1367_left_eq box27686_21_gram1367_right_eq box27686_21_gram1368_checked box27686_21_gram1369_checked

def box27686_21_gram1363 : Tree 12 := .split 7 0x84a787a381a3507387a1a34143a7 1 7 (-82107188418115) box27686_21_gram1364 box27686_21_gram1367
private theorem box27686_21_gram1363_checked : box27686_21_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1362_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1363_run box27686_21_gram1363_left_eq box27686_21_gram1363_right_eq box27686_21_gram1364_checked box27686_21_gram1367_checked

private def box27686_21_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1362_right.bind (run row27686Orientation.signs 4 0x87a3403143a75073))).map Grid.toRows)
private def box27686_21_gram1370_run0 : Option (Grid 12) := box27686_21_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1370_run0_eq : (box27686_21_gram1362_right.bind (run row27686Orientation.signs 4 0x87a3403143a75073)) = box27686_21_gram1370_run0 := by decide +kernel

private theorem box27686_21_gram1370_run : box27686_21_gram1362_right.bind (run row27686Orientation.signs 4 0x87a3403143a75073) = box27686_21_gram1370_run0 :=
  box27686_21_gram1370_run0_eq

private def box27686_21_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1370_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1370_left : Option (Grid 12) := box27686_21_gram1370_leftRows.map Grid.ofRows
private theorem box27686_21_gram1370_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1370_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram1370_left := by decide +kernel

private def box27686_21_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1370_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1370_right : Option (Grid 12) := box27686_21_gram1370_rightRows.map Grid.ofRows
private theorem box27686_21_gram1370_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1370_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram1370_right := by decide +kernel

private def box27686_21_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1370_left.bind (run row27686Orientation.signs 32 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621327032a761a55371a35170515031a62161a575a3a27321735371a351a621327061a575a3a2732173a65363525371a35170515031327032a775a3527363725371a35170515031327075a3914376a253717051a3415031403143a732a7a67575a3a2735371a451a3415431984084a743a787a375a38073a471a371637153717031))).map Grid.toRows)
private def box27686_21_gram1371_run0 : Option (Grid 12) := box27686_21_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1371_run0_eq : (box27686_21_gram1370_left.bind (run row27686Orientation.signs 32 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621327032a761a55371a35170515031a62161a575a3a27321735371a351a621327061a575a3a2732173a65363525371a35170515031327032a775a3527363725371a35170515031327075a3914376a253717051a3415031403143a732a7a67575a3a2735371a451a3415431984084a743a787a375a38073a471a371637153717031)) = box27686_21_gram1371_run0 := by decide +kernel

private def box27686_21_gram1371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1371_run0.bind (run row27686Orientation.signs 32 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621327032a761a55371a35170515031a62161a575a3a27321735371a351a621327061a575a3a2732173a65363525371a35170515031327032a775a3527363725371))).map Grid.toRows)
private def box27686_21_gram1371_run32 : Option (Grid 12) := box27686_21_gram1371_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1371_run32_eq : (box27686_21_gram1371_run0.bind (run row27686Orientation.signs 32 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621327032a761a55371a35170515031a62161a575a3a27321735371a351a621327061a575a3a2732173a65363525371a35170515031327032a775a3527363725371)) = box27686_21_gram1371_run32 := by decide +kernel

private def box27686_21_gram1371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1371_run32.bind (run row27686Orientation.signs 14 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621))).map Grid.toRows)
private def box27686_21_gram1371_run64 : Option (Grid 12) := box27686_21_gram1371_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1371_run64_eq : (box27686_21_gram1371_run32.bind (run row27686Orientation.signs 14 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621)) = box27686_21_gram1371_run64 := by decide +kernel

private theorem box27686_21_gram1371_run : box27686_21_gram1370_left.bind (run row27686Orientation.signs 78 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621327032a761a55371a35170515031a62161a575a3a27321735371a351a621327061a575a3a2732173a65363525371a35170515031327032a775a3527363725371a35170515031327075a3914376a253717051a3415031403143a732a7a67575a3a2735371a451a3415431984084a743a787a375a38073a471a371637153717031) = box27686_21_gram1371_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621327032a761a55371a35170515031a62161a575a3a27321735371a351a621327061a575a3a2732173a65363525371a35170515031327032a775a3527363725371a35170515031327075a3914376a253717051a3415031403143a732a7a67575a3a2735371a451a3415431984084a743a787a375a38073a471a371637153717031 box27686_21_gram1371_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621327032a761a55371a35170515031a62161a575a3a27321735371a351a621327061a575a3a2732173a65363525371a35170515031327032a775a3527363725371 box27686_21_gram1371_run32_eq (box27686_21_gram1371_run64_eq))

private def box27686_21_gram1371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1371_run64 0 0 1 10 (173557726379321) false).map Grid.toRows)
private def box27686_21_gram1371_left : Option (Grid 12) := box27686_21_gram1371_leftRows.map Grid.ofRows
private theorem box27686_21_gram1371_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1371_run64 0 0 1 10 (173557726379321) false = box27686_21_gram1371_left := by decide +kernel

private def box27686_21_gram1371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1371_run64 0 0 1 10 (173557726379321) true).map Grid.toRows)
private def box27686_21_gram1371_right : Option (Grid 12) := box27686_21_gram1371_rightRows.map Grid.ofRows
private theorem box27686_21_gram1371_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1371_run64 0 0 1 10 (173557726379321) true = box27686_21_gram1371_right := by decide +kernel

private def box27686_21_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1371_left.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a381a390a3987382732173a653914387a19671a4517051a34154314031a621762132a0a9409740914043a732a761a587a375a381a390a3a973a273217376a2a471a451a351a0515031a6213270a9409740))).map Grid.toRows)
private def box27686_21_gram1372_run0 : Option (Grid 12) := box27686_21_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1372_run0_eq : (box27686_21_gram1371_left.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a381a390a3987382732173a653914387a19671a4517051a34154314031a621762132a0a9409740914043a732a761a587a375a381a390a3a973a273217376a2a471a451a351a0515031a6213270a9409740)) = box27686_21_gram1372_run0 := by decide +kernel

private def box27686_21_gram1372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1372_run0.bind (run row27686Orientation.signs 28 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a381a390a3987382732173a653914387a1))).map Grid.toRows)
private def box27686_21_gram1372_run32 : Option (Grid 12) := box27686_21_gram1372_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1372_run32_eq : (box27686_21_gram1372_run0.bind (run row27686Orientation.signs 28 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a381a390a3987382732173a653914387a1)) = box27686_21_gram1372_run32 := by decide +kernel

private theorem box27686_21_gram1372_run : box27686_21_gram1371_left.bind (run row27686Orientation.signs 60 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a381a390a3987382732173a653914387a19671a4517051a34154314031a621762132a0a9409740914043a732a761a587a375a381a390a3a973a273217376a2a471a451a351a0515031a6213270a9409740) = box27686_21_gram1372_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a381a390a3987382732173a653914387a19671a4517051a34154314031a621762132a0a9409740914043a732a761a587a375a381a390a3a973a273217376a2a471a451a351a0515031a6213270a9409740 box27686_21_gram1372_run0_eq (box27686_21_gram1372_run32_eq)

def box27686_21_gram1372 : Tree 12 := .close 60 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a381a390a3987382732173a653914387a19671a4517051a34154314031a621762132a0a9409740914043a732a761a587a375a381a390a3a973a273217376a2a471a451a351a0515031a6213270a9409740
private theorem box27686_21_gram1372_checked : box27686_21_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1371_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1372_run (by decide +kernel)

private def box27686_21_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1371_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1373_run0 : Option (Grid 12) := box27686_21_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1373_run0_eq : (box27686_21_gram1371_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1373_run0 := by decide +kernel

private theorem box27686_21_gram1373_run : box27686_21_gram1371_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1373_run0 :=
  box27686_21_gram1373_run0_eq

def box27686_21_gram1373 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1373_checked : box27686_21_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1371_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1373_run (by decide +kernel)

def box27686_21_gram1371 : Tree 12 := .split 78 0x32a761a55371a05170515031a62161a575a3a2732173a653a351a621327032a761a55371a35170515031a62161a575a3a27321735371a351a621327061a575a3a2732173a65363525371a35170515031327032a775a3527363725371a35170515031327075a3914376a253717051a3415031403143a732a7a67575a3a2735371a451a3415431984084a743a787a375a38073a471a371637153717031 1 10 (173557726379321) box27686_21_gram1372 box27686_21_gram1373
private theorem box27686_21_gram1371_checked : box27686_21_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1370_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1371_run box27686_21_gram1371_left_eq box27686_21_gram1371_right_eq box27686_21_gram1372_checked box27686_21_gram1373_checked

private def box27686_21_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1370_right.bind (run row27686Orientation.signs 10 0x63725371a27376536372327032a775a3a3717031))).map Grid.toRows)
private def box27686_21_gram1374_run0 : Option (Grid 12) := box27686_21_gram1374_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1374_run0_eq : (box27686_21_gram1370_right.bind (run row27686Orientation.signs 10 0x63725371a27376536372327032a775a3a3717031)) = box27686_21_gram1374_run0 := by decide +kernel

private theorem box27686_21_gram1374_run : box27686_21_gram1370_right.bind (run row27686Orientation.signs 10 0x63725371a27376536372327032a775a3a3717031) = box27686_21_gram1374_run0 :=
  box27686_21_gram1374_run0_eq

private def box27686_21_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1374_run0 0 0 1 10 (173557726379321) false).map Grid.toRows)
private def box27686_21_gram1374_left : Option (Grid 12) := box27686_21_gram1374_leftRows.map Grid.ofRows
private theorem box27686_21_gram1374_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1374_run0 0 0 1 10 (173557726379321) false = box27686_21_gram1374_left := by decide +kernel

private def box27686_21_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1374_run0 0 0 1 10 (173557726379321) true).map Grid.toRows)
private def box27686_21_gram1374_right : Option (Grid 12) := box27686_21_gram1374_rightRows.map Grid.ofRows
private theorem box27686_21_gram1374_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1374_run0 0 0 1 10 (173557726379321) true = box27686_21_gram1374_right := by decide +kernel

private def box27686_21_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1374_left.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621762132a086b921a7617597a3a273827321739671762132a0a94098409740914084a721a761a597a390a3a273217387a1a62132a0a94032a721a761a587a381a390a380a3a27321739143a051a34150314031a62132a0a94043a732a761a5a2732173a6537653904363525371a341403132a043a7a675527375a180a1a471a051))).map Grid.toRows)
private def box27686_21_gram1375_run0 : Option (Grid 12) := box27686_21_gram1375_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1375_run0_eq : (box27686_21_gram1374_left.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621762132a086b921a7617597a3a273827321739671762132a0a94098409740914084a721a761a597a390a3a273217387a1a62132a0a94032a721a761a587a381a390a380a3a27321739143a051a34150314031a62132a0a94043a732a761a5a2732173a6537653904363525371a341403132a043a7a675527375a180a1a471a051)) = box27686_21_gram1375_run0 := by decide +kernel

private def box27686_21_gram1375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1375_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621762132a086b921a7617597a3a273827321739671762132a0a94098409740914084a721a761a597a390a3a273217387a1a62132a0a94032a721a761a587a381a3))).map Grid.toRows)
private def box27686_21_gram1375_run32 : Option (Grid 12) := box27686_21_gram1375_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1375_run32_eq : (box27686_21_gram1375_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621762132a086b921a7617597a3a273827321739671762132a0a94098409740914084a721a761a597a390a3a273217387a1a62132a0a94032a721a761a587a381a3)) = box27686_21_gram1375_run32 := by decide +kernel

private def box27686_21_gram1375_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1375_run32.bind (run row27686Orientation.signs 17 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621))).map Grid.toRows)
private def box27686_21_gram1375_run64 : Option (Grid 12) := box27686_21_gram1375_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1375_run64_eq : (box27686_21_gram1375_run32.bind (run row27686Orientation.signs 17 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621)) = box27686_21_gram1375_run64 := by decide +kernel

private theorem box27686_21_gram1375_run : box27686_21_gram1374_left.bind (run row27686Orientation.signs 81 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621762132a086b921a7617597a3a273827321739671762132a0a94098409740914084a721a761a597a390a3a273217387a1a62132a0a94032a721a761a587a381a390a380a3a27321739143a051a34150314031a62132a0a94043a732a761a5a2732173a6537653904363525371a341403132a043a7a675527375a180a1a471a051) = box27686_21_gram1375_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621762132a086b921a7617597a3a273827321739671762132a0a94098409740914084a721a761a597a390a3a273217387a1a62132a0a94032a721a761a587a381a390a380a3a27321739143a051a34150314031a62132a0a94043a732a761a5a2732173a6537653904363525371a341403132a043a7a675527375a180a1a471a051 box27686_21_gram1375_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621762132a086b921a7617597a3a273827321739671762132a0a94098409740914084a721a761a597a390a3a273217387a1a62132a0a94032a721a761a587a381a3 box27686_21_gram1375_run32_eq (box27686_21_gram1375_run64_eq))

def box27686_21_gram1375 : Tree 12 := .close 81 0x409884a798b68732967182618621762186b996b898b661a521739671a651a6218621762132a086b921a7617597a3a273827321739671762132a0a94098409740914084a721a761a597a390a3a273217387a1a62132a0a94032a721a761a587a381a390a380a3a27321739143a051a34150314031a62132a0a94043a732a761a5a2732173a6537653904363525371a341403132a043a7a675527375a180a1a471a051
private theorem box27686_21_gram1375_checked : box27686_21_gram1375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1374_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1375_run (by decide +kernel)

private def box27686_21_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1374_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1376_run0 : Option (Grid 12) := box27686_21_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1376_run0_eq : (box27686_21_gram1374_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1376_run0 := by decide +kernel

private theorem box27686_21_gram1376_run : box27686_21_gram1374_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1376_run0 :=
  box27686_21_gram1376_run0_eq

def box27686_21_gram1376 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1376_checked : box27686_21_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1374_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1376_run (by decide +kernel)

def box27686_21_gram1374 : Tree 12 := .split 10 0x63725371a27376536372327032a775a3a3717031 1 10 (173557726379321) box27686_21_gram1375 box27686_21_gram1376
private theorem box27686_21_gram1374_checked : box27686_21_gram1374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1370_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1374_run box27686_21_gram1374_left_eq box27686_21_gram1374_right_eq box27686_21_gram1375_checked box27686_21_gram1376_checked

def box27686_21_gram1370 : Tree 12 := .split 4 0x87a3403143a75073 1 7 (-82107188418115) box27686_21_gram1371 box27686_21_gram1374
private theorem box27686_21_gram1370_checked : box27686_21_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1362_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1370_run box27686_21_gram1370_left_eq box27686_21_gram1370_right_eq box27686_21_gram1371_checked box27686_21_gram1374_checked

def box27686_21_gram1362 : Tree 12 := .split 5 0x92303270a47197317031 3 7 (53600824158824) box27686_21_gram1363 box27686_21_gram1370
private theorem box27686_21_gram1362_checked : box27686_21_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1358_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1362_run box27686_21_gram1362_left_eq box27686_21_gram1362_right_eq box27686_21_gram1363_checked box27686_21_gram1370_checked

def box27686_21_gram1358 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram1359 box27686_21_gram1362
private theorem box27686_21_gram1358_checked : box27686_21_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1357_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1358_run box27686_21_gram1358_left_eq box27686_21_gram1358_right_eq box27686_21_gram1359_checked box27686_21_gram1362_checked

private def box27686_21_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1357_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1377_run0 : Option (Grid 12) := box27686_21_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1377_run0_eq : (box27686_21_gram1357_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1377_run0 := by decide +kernel

private theorem box27686_21_gram1377_run : box27686_21_gram1357_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1377_run0 :=
  box27686_21_gram1377_run0_eq

def box27686_21_gram1377 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1377_checked : box27686_21_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1357_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1377_run (by decide +kernel)

def box27686_21_gram1357 : Tree 12 := .split 1 0x75a3 1 10 (184989043624472) box27686_21_gram1358 box27686_21_gram1377
theorem box27686_21_gram1357_checked : box27686_21_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1337_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1357_run box27686_21_gram1357_left_eq box27686_21_gram1357_right_eq box27686_21_gram1358_checked box27686_21_gram1377_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
