module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box11.Bounds

/-! # Gram checks for row 27516 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_11_gram21_run : box27516_11_gram20_left.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram20_left :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram20_left

private def box27516_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram20_left 0 0 5 9 (-65084246517412) false).map Grid.toRows)
private def box27516_11_gram21_left : Option (Grid 12) := box27516_11_gram21_leftRows.map Grid.ofRows
private theorem box27516_11_gram21_left_eq : splitChild? row27516Orientation.signs box27516_11_gram20_left 0 0 5 9 (-65084246517412) false = box27516_11_gram21_left := by decide +kernel

private def box27516_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram20_left 0 0 5 9 (-65084246517412) true).map Grid.toRows)
private def box27516_11_gram21_right : Option (Grid 12) := box27516_11_gram21_rightRows.map Grid.ofRows
private theorem box27516_11_gram21_right_eq : splitChild? row27516Orientation.signs box27516_11_gram20_left 0 0 5 9 (-65084246517412) true = box27516_11_gram21_right := by decide +kernel

private theorem box27516_11_gram22_run : box27516_11_gram21_left.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram21_left :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram21_left

private def box27516_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram21_left 0 0 1 9 (91906655816543) false).map Grid.toRows)
private def box27516_11_gram22_left : Option (Grid 12) := box27516_11_gram22_leftRows.map Grid.ofRows
private theorem box27516_11_gram22_left_eq : splitChild? row27516Orientation.signs box27516_11_gram21_left 0 0 1 9 (91906655816543) false = box27516_11_gram22_left := by decide +kernel

private def box27516_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram21_left 0 0 1 9 (91906655816543) true).map Grid.toRows)
private def box27516_11_gram22_right : Option (Grid 12) := box27516_11_gram22_rightRows.map Grid.ofRows
private theorem box27516_11_gram22_right_eq : splitChild? row27516Orientation.signs box27516_11_gram21_left 0 0 1 9 (91906655816543) true = box27516_11_gram22_right := by decide +kernel

private def box27516_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram22_left.bind (run row27516Orientation.signs 13 0x81937062769165b9639471946094918484934391409196419041))).map Grid.toRows)
private def box27516_11_gram23_run0 : Option (Grid 12) := box27516_11_gram23_run0Rows.map Grid.ofRows
private theorem box27516_11_gram23_run0_eq : (box27516_11_gram22_left.bind (run row27516Orientation.signs 13 0x81937062769165b9639471946094918484934391409196419041)) = box27516_11_gram23_run0 := by decide +kernel

private theorem box27516_11_gram23_run : box27516_11_gram22_left.bind (run row27516Orientation.signs 13 0x81937062769165b9639471946094918484934391409196419041) = box27516_11_gram23_run0 :=
  box27516_11_gram23_run0_eq

private def box27516_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram23_run0 0 0 5 9 (-84878384573569) false).map Grid.toRows)
private def box27516_11_gram23_left : Option (Grid 12) := box27516_11_gram23_leftRows.map Grid.ofRows
private theorem box27516_11_gram23_left_eq : splitChild? row27516Orientation.signs box27516_11_gram23_run0 0 0 5 9 (-84878384573569) false = box27516_11_gram23_left := by decide +kernel

private def box27516_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram23_run0 0 0 5 9 (-84878384573569) true).map Grid.toRows)
private def box27516_11_gram23_right : Option (Grid 12) := box27516_11_gram23_rightRows.map Grid.ofRows
private theorem box27516_11_gram23_right_eq : splitChild? row27516Orientation.signs box27516_11_gram23_run0 0 0 5 9 (-84878384573569) true = box27516_11_gram23_right := by decide +kernel

private def box27516_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram23_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_11_gram24_run0 : Option (Grid 12) := box27516_11_gram24_run0Rows.map Grid.ofRows
private theorem box27516_11_gram24_run0_eq : (box27516_11_gram23_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_11_gram24_run0 := by decide +kernel

private theorem box27516_11_gram24_run : box27516_11_gram23_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_11_gram24_run0 :=
  box27516_11_gram24_run0_eq

private def box27516_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram24_run0 0 0 1 9 (73827369148813) false).map Grid.toRows)
private def box27516_11_gram24_left : Option (Grid 12) := box27516_11_gram24_leftRows.map Grid.ofRows
private theorem box27516_11_gram24_left_eq : splitChild? row27516Orientation.signs box27516_11_gram24_run0 0 0 1 9 (73827369148813) false = box27516_11_gram24_left := by decide +kernel

private def box27516_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram24_run0 0 0 1 9 (73827369148813) true).map Grid.toRows)
private def box27516_11_gram24_right : Option (Grid 12) := box27516_11_gram24_rightRows.map Grid.ofRows
private theorem box27516_11_gram24_right_eq : splitChild? row27516Orientation.signs box27516_11_gram24_run0 0 0 1 9 (73827369148813) true = box27516_11_gram24_right := by decide +kernel

private def box27516_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram24_left.bind (run row27516Orientation.signs 22 0x87a585938591539187417590719075a881947194918485938493706276918591539143915091874190417190))).map Grid.toRows)
private def box27516_11_gram25_run0 : Option (Grid 12) := box27516_11_gram25_run0Rows.map Grid.ofRows
private theorem box27516_11_gram25_run0_eq : (box27516_11_gram24_left.bind (run row27516Orientation.signs 22 0x87a585938591539187417590719075a881947194918485938493706276918591539143915091874190417190)) = box27516_11_gram25_run0 := by decide +kernel

private theorem box27516_11_gram25_run : box27516_11_gram24_left.bind (run row27516Orientation.signs 22 0x87a585938591539187417590719075a881947194918485938493706276918591539143915091874190417190) = box27516_11_gram25_run0 :=
  box27516_11_gram25_run0_eq

def box27516_11_gram25 : Tree 12 := .close 22 0x87a585938591539187417590719075a881947194918485938493706276918591539143915091874190417190
private theorem box27516_11_gram25_checked : box27516_11_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram25_run (by decide +kernel)

private def box27516_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram24_right.bind (run row27516Orientation.signs 19 0x7062609496416174769196417190617470627691849140317190861060948193439180919031))).map Grid.toRows)
private def box27516_11_gram26_run0 : Option (Grid 12) := box27516_11_gram26_run0Rows.map Grid.ofRows
private theorem box27516_11_gram26_run0_eq : (box27516_11_gram24_right.bind (run row27516Orientation.signs 19 0x7062609496416174769196417190617470627691849140317190861060948193439180919031)) = box27516_11_gram26_run0 := by decide +kernel

private theorem box27516_11_gram26_run : box27516_11_gram24_right.bind (run row27516Orientation.signs 19 0x7062609496416174769196417190617470627691849140317190861060948193439180919031) = box27516_11_gram26_run0 :=
  box27516_11_gram26_run0_eq

private def box27516_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram26_run0 0 0 5 9 (-94775453601648) false).map Grid.toRows)
private def box27516_11_gram26_left : Option (Grid 12) := box27516_11_gram26_leftRows.map Grid.ofRows
private theorem box27516_11_gram26_left_eq : splitChild? row27516Orientation.signs box27516_11_gram26_run0 0 0 5 9 (-94775453601648) false = box27516_11_gram26_left := by decide +kernel

private def box27516_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram26_run0 0 0 5 9 (-94775453601648) true).map Grid.toRows)
private def box27516_11_gram26_right : Option (Grid 12) := box27516_11_gram26_rightRows.map Grid.ofRows
private theorem box27516_11_gram26_right_eq : splitChild? row27516Orientation.signs box27516_11_gram26_run0 0 0 5 9 (-94775453601648) true = box27516_11_gram26_right := by decide +kernel

private theorem box27516_11_gram27_run : box27516_11_gram26_left.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram26_left :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram26_left

private def box27516_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram26_left 0 0 1 9 (82867012482678) false).map Grid.toRows)
private def box27516_11_gram27_left : Option (Grid 12) := box27516_11_gram27_leftRows.map Grid.ofRows
private theorem box27516_11_gram27_left_eq : splitChild? row27516Orientation.signs box27516_11_gram26_left 0 0 1 9 (82867012482678) false = box27516_11_gram27_left := by decide +kernel

private def box27516_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram26_left 0 0 1 9 (82867012482678) true).map Grid.toRows)
private def box27516_11_gram27_right : Option (Grid 12) := box27516_11_gram27_rightRows.map Grid.ofRows
private theorem box27516_11_gram27_right_eq : splitChild? row27516Orientation.signs box27516_11_gram26_left 0 0 1 9 (82867012482678) true = box27516_11_gram27_right := by decide +kernel

private def box27516_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram27_left.bind (run row27516Orientation.signs 10 0x80a7a097a095a985a08385918091509187419031))).map Grid.toRows)
private def box27516_11_gram28_run0 : Option (Grid 12) := box27516_11_gram28_run0Rows.map Grid.ofRows
private theorem box27516_11_gram28_run0_eq : (box27516_11_gram27_left.bind (run row27516Orientation.signs 10 0x80a7a097a095a985a08385918091509187419031)) = box27516_11_gram28_run0 := by decide +kernel

private theorem box27516_11_gram28_run : box27516_11_gram27_left.bind (run row27516Orientation.signs 10 0x80a7a097a095a985a08385918091509187419031) = box27516_11_gram28_run0 :=
  box27516_11_gram28_run0_eq

def box27516_11_gram28 : Tree 12 := .close 10 0x80a7a097a095a985a08385918091509187419031
private theorem box27516_11_gram28_checked : box27516_11_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram28_run (by decide +kernel)

private def box27516_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram27_right.bind (run row27516Orientation.signs 32 0x90a5a095a0845091506160212190a970a47065b9a098a983a073706276919261964171902180a97092708260974092306120321073a8a3986094a98370628261874196418641a970827021606120a3986094a05470628691769184918091874196414031a4907190a9706174a0548193a083706276915491439180915091734190317190))).map Grid.toRows)
private def box27516_11_gram29_run0 : Option (Grid 12) := box27516_11_gram29_run0Rows.map Grid.ofRows
private theorem box27516_11_gram29_run0_eq : (box27516_11_gram27_right.bind (run row27516Orientation.signs 32 0x90a5a095a0845091506160212190a970a47065b9a098a983a073706276919261964171902180a97092708260974092306120321073a8a3986094a98370628261874196418641a970827021606120a3986094a05470628691769184918091874196414031a4907190a9706174a0548193a083706276915491439180915091734190317190)) = box27516_11_gram29_run0 := by decide +kernel

private def box27516_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram29_run0.bind (run row27516Orientation.signs 32 0x90a5a095a0845091506160212190a970a47065b9a098a983a073706276919261964171902180a97092708260974092306120321073a8a3986094a9837062826187419641))).map Grid.toRows)
private def box27516_11_gram29_run32 : Option (Grid 12) := box27516_11_gram29_run32Rows.map Grid.ofRows
private theorem box27516_11_gram29_run32_eq : (box27516_11_gram29_run0.bind (run row27516Orientation.signs 32 0x90a5a095a0845091506160212190a970a47065b9a098a983a073706276919261964171902180a97092708260974092306120321073a8a3986094a9837062826187419641)) = box27516_11_gram29_run32 := by decide +kernel

private def box27516_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram29_run32.bind (run row27516Orientation.signs 2 0x90a5a095))).map Grid.toRows)
private def box27516_11_gram29_run64 : Option (Grid 12) := box27516_11_gram29_run64Rows.map Grid.ofRows
private theorem box27516_11_gram29_run64_eq : (box27516_11_gram29_run32.bind (run row27516Orientation.signs 2 0x90a5a095)) = box27516_11_gram29_run64 := by decide +kernel

private theorem box27516_11_gram29_run : box27516_11_gram27_right.bind (run row27516Orientation.signs 66 0x90a5a095a0845091506160212190a970a47065b9a098a983a073706276919261964171902180a97092708260974092306120321073a8a3986094a98370628261874196418641a970827021606120a3986094a05470628691769184918091874196414031a4907190a9706174a0548193a083706276915491439180915091734190317190) = box27516_11_gram29_run64 :=
  run_from_eq row27516Orientation.signs 32 34 0x90a5a095a0845091506160212190a970a47065b9a098a983a073706276919261964171902180a97092708260974092306120321073a8a3986094a98370628261874196418641a970827021606120a3986094a05470628691769184918091874196414031a4907190a9706174a0548193a083706276915491439180915091734190317190 box27516_11_gram29_run0_eq (run_from_eq row27516Orientation.signs 32 2 0x90a5a095a0845091506160212190a970a47065b9a098a983a073706276919261964171902180a97092708260974092306120321073a8a3986094a9837062826187419641 box27516_11_gram29_run32_eq (box27516_11_gram29_run64_eq))

def box27516_11_gram29 : Tree 12 := .close 66 0x90a5a095a0845091506160212190a970a47065b9a098a983a073706276919261964171902180a97092708260974092306120321073a8a3986094a98370628261874196418641a970827021606120a3986094a05470628691769184918091874196414031a4907190a9706174a0548193a083706276915491439180915091734190317190
private theorem box27516_11_gram29_checked : box27516_11_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram29_run (by decide +kernel)

def box27516_11_gram27 : Tree 12 := .split 0 0x0 1 9 (82867012482678) box27516_11_gram28 box27516_11_gram29
private theorem box27516_11_gram27_checked : box27516_11_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram27_run box27516_11_gram27_left_eq box27516_11_gram27_right_eq box27516_11_gram28_checked box27516_11_gram29_checked

private def box27516_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram26_right.bind (run row27516Orientation.signs 25 0x7650762075a8509787a57095609465b35091874196417590719075a85098b395639461748593706276918591539187417190))).map Grid.toRows)
private def box27516_11_gram30_run0 : Option (Grid 12) := box27516_11_gram30_run0Rows.map Grid.ofRows
private theorem box27516_11_gram30_run0_eq : (box27516_11_gram26_right.bind (run row27516Orientation.signs 25 0x7650762075a8509787a57095609465b35091874196417590719075a85098b395639461748593706276918591539187417190)) = box27516_11_gram30_run0 := by decide +kernel

private theorem box27516_11_gram30_run : box27516_11_gram26_right.bind (run row27516Orientation.signs 25 0x7650762075a8509787a57095609465b35091874196417590719075a85098b395639461748593706276918591539187417190) = box27516_11_gram30_run0 :=
  box27516_11_gram30_run0_eq

def box27516_11_gram30 : Tree 12 := .close 25 0x7650762075a8509787a57095609465b35091874196417590719075a85098b395639461748593706276918591539187417190
private theorem box27516_11_gram30_checked : box27516_11_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram30_run (by decide +kernel)

def box27516_11_gram26 : Tree 12 := .split 19 0x7062609496416174769196417190617470627691849140317190861060948193439180919031 5 9 (-94775453601648) box27516_11_gram27 box27516_11_gram30
private theorem box27516_11_gram26_checked : box27516_11_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram26_run box27516_11_gram26_left_eq box27516_11_gram26_right_eq box27516_11_gram27_checked box27516_11_gram30_checked

def box27516_11_gram24 : Tree 12 := .split 1 0x8593 1 9 (73827369148813) box27516_11_gram25 box27516_11_gram26
private theorem box27516_11_gram24_checked : box27516_11_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram24_run box27516_11_gram24_left_eq box27516_11_gram24_right_eq box27516_11_gram25_checked box27516_11_gram26_checked

private theorem box27516_11_gram31_run : box27516_11_gram23_right.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram23_right :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram23_right

private def box27516_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram23_right 0 0 1 9 (73827369148813) false).map Grid.toRows)
private def box27516_11_gram31_left : Option (Grid 12) := box27516_11_gram31_leftRows.map Grid.ofRows
private theorem box27516_11_gram31_left_eq : splitChild? row27516Orientation.signs box27516_11_gram23_right 0 0 1 9 (73827369148813) false = box27516_11_gram31_left := by decide +kernel

private def box27516_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram23_right 0 0 1 9 (73827369148813) true).map Grid.toRows)
private def box27516_11_gram31_right : Option (Grid 12) := box27516_11_gram31_rightRows.map Grid.ofRows
private theorem box27516_11_gram31_right_eq : splitChild? row27516Orientation.signs box27516_11_gram23_right 0 0 1 9 (73827369148813) true = box27516_11_gram31_right := by decide +kernel

private def box27516_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram31_left.bind (run row27516Orientation.signs 11 0x10b5b195b095b16565b3b09365916391509196419041))).map Grid.toRows)
private def box27516_11_gram32_run0 : Option (Grid 12) := box27516_11_gram32_run0Rows.map Grid.ofRows
private theorem box27516_11_gram32_run0_eq : (box27516_11_gram31_left.bind (run row27516Orientation.signs 11 0x10b5b195b095b16565b3b09365916391509196419041)) = box27516_11_gram32_run0 := by decide +kernel

private theorem box27516_11_gram32_run : box27516_11_gram31_left.bind (run row27516Orientation.signs 11 0x10b5b195b095b16565b3b09365916391509196419041) = box27516_11_gram32_run0 :=
  box27516_11_gram32_run0_eq

def box27516_11_gram32 : Tree 12 := .close 11 0x10b5b195b095b16565b3b09365916391509196419041
private theorem box27516_11_gram32_checked : box27516_11_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram32_run (by decide +kernel)

private def box27516_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram31_right.bind (run row27516Orientation.signs 13 0x85a787a585918741759075a88593819353915091874190317190))).map Grid.toRows)
private def box27516_11_gram33_run0 : Option (Grid 12) := box27516_11_gram33_run0Rows.map Grid.ofRows
private theorem box27516_11_gram33_run0_eq : (box27516_11_gram31_right.bind (run row27516Orientation.signs 13 0x85a787a585918741759075a88593819353915091874190317190)) = box27516_11_gram33_run0 := by decide +kernel

private theorem box27516_11_gram33_run : box27516_11_gram31_right.bind (run row27516Orientation.signs 13 0x85a787a585918741759075a88593819353915091874190317190) = box27516_11_gram33_run0 :=
  box27516_11_gram33_run0_eq

def box27516_11_gram33 : Tree 12 := .close 13 0x85a787a585918741759075a88593819353915091874190317190
private theorem box27516_11_gram33_checked : box27516_11_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram33_run (by decide +kernel)

def box27516_11_gram31 : Tree 12 := .split 0 0x0 1 9 (73827369148813) box27516_11_gram32 box27516_11_gram33
private theorem box27516_11_gram31_checked : box27516_11_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram31_run box27516_11_gram31_left_eq box27516_11_gram31_right_eq box27516_11_gram32_checked box27516_11_gram33_checked

def box27516_11_gram23 : Tree 12 := .split 13 0x81937062769165b9639471946094918484934391409196419041 5 9 (-84878384573569) box27516_11_gram24 box27516_11_gram31
private theorem box27516_11_gram23_checked : box27516_11_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram23_run box27516_11_gram23_left_eq box27516_11_gram23_right_eq box27516_11_gram24_checked box27516_11_gram31_checked

private def box27516_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram22_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_11_gram34_run0 : Option (Grid 12) := box27516_11_gram34_run0Rows.map Grid.ofRows
private theorem box27516_11_gram34_run0_eq : (box27516_11_gram22_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_11_gram34_run0 := by decide +kernel

private theorem box27516_11_gram34_run : box27516_11_gram22_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_11_gram34_run0 :=
  box27516_11_gram34_run0_eq

private def box27516_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram34_run0 0 0 5 9 (-84878384573569) false).map Grid.toRows)
private def box27516_11_gram34_left : Option (Grid 12) := box27516_11_gram34_leftRows.map Grid.ofRows
private theorem box27516_11_gram34_left_eq : splitChild? row27516Orientation.signs box27516_11_gram34_run0 0 0 5 9 (-84878384573569) false = box27516_11_gram34_left := by decide +kernel

private def box27516_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram34_run0 0 0 5 9 (-84878384573569) true).map Grid.toRows)
private def box27516_11_gram34_right : Option (Grid 12) := box27516_11_gram34_rightRows.map Grid.ofRows
private theorem box27516_11_gram34_right_eq : splitChild? row27516Orientation.signs box27516_11_gram34_run0 0 0 5 9 (-84878384573569) true = box27516_11_gram34_right := by decide +kernel

private theorem box27516_11_gram35_run : box27516_11_gram34_left.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram34_left :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram34_left

private def box27516_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram34_left 0 0 1 9 (110690392624151) false).map Grid.toRows)
private def box27516_11_gram35_left : Option (Grid 12) := box27516_11_gram35_leftRows.map Grid.ofRows
private theorem box27516_11_gram35_left_eq : splitChild? row27516Orientation.signs box27516_11_gram34_left 0 0 1 9 (110690392624151) false = box27516_11_gram35_left := by decide +kernel

private def box27516_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram34_left 0 0 1 9 (110690392624151) true).map Grid.toRows)
private def box27516_11_gram35_right : Option (Grid 12) := box27516_11_gram35_rightRows.map Grid.ofRows
private theorem box27516_11_gram35_right_eq : splitChild? row27516Orientation.signs box27516_11_gram34_left 0 0 1 9 (110690392624151) true = box27516_11_gram35_right := by decide +kernel

private def box27516_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram35_left.bind (run row27516Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box27516_11_gram36_run0 : Option (Grid 12) := box27516_11_gram36_run0Rows.map Grid.ofRows
private theorem box27516_11_gram36_run0_eq : (box27516_11_gram35_left.bind (run row27516Orientation.signs 2 0x40314391)) = box27516_11_gram36_run0 := by decide +kernel

private theorem box27516_11_gram36_run : box27516_11_gram35_left.bind (run row27516Orientation.signs 2 0x40314391) = box27516_11_gram36_run0 :=
  box27516_11_gram36_run0_eq

private def box27516_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram36_run0 0 0 5 9 (-94775453601648) false).map Grid.toRows)
private def box27516_11_gram36_left : Option (Grid 12) := box27516_11_gram36_leftRows.map Grid.ofRows
private theorem box27516_11_gram36_left_eq : splitChild? row27516Orientation.signs box27516_11_gram36_run0 0 0 5 9 (-94775453601648) false = box27516_11_gram36_left := by decide +kernel

private def box27516_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram36_run0 0 0 5 9 (-94775453601648) true).map Grid.toRows)
private def box27516_11_gram36_right : Option (Grid 12) := box27516_11_gram36_rightRows.map Grid.ofRows
private theorem box27516_11_gram36_right_eq : splitChild? row27516Orientation.signs box27516_11_gram36_run0 0 0 5 9 (-94775453601648) true = box27516_11_gram36_right := by decide +kernel

private def box27516_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram36_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593))).map Grid.toRows)
private def box27516_11_gram37_run0 : Option (Grid 12) := box27516_11_gram37_run0Rows.map Grid.ofRows
private theorem box27516_11_gram37_run0_eq : (box27516_11_gram36_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593)) = box27516_11_gram37_run0 := by decide +kernel

private theorem box27516_11_gram37_run : box27516_11_gram36_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593) = box27516_11_gram37_run0 :=
  box27516_11_gram37_run0_eq

private def box27516_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram37_run0 0 0 1 9 (101298524220347) false).map Grid.toRows)
private def box27516_11_gram37_left : Option (Grid 12) := box27516_11_gram37_leftRows.map Grid.ofRows
private theorem box27516_11_gram37_left_eq : splitChild? row27516Orientation.signs box27516_11_gram37_run0 0 0 1 9 (101298524220347) false = box27516_11_gram37_left := by decide +kernel

private def box27516_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram37_run0 0 0 1 9 (101298524220347) true).map Grid.toRows)
private def box27516_11_gram37_right : Option (Grid 12) := box27516_11_gram37_rightRows.map Grid.ofRows
private theorem box27516_11_gram37_right_eq : splitChild? row27516Orientation.signs box27516_11_gram37_run0 0 0 1 9 (101298524220347) true = box27516_11_gram37_right := by decide +kernel

private def box27516_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram37_left.bind (run row27516Orientation.signs 32 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210a398ba9563946094a98370628691769182619641864171902180a9708270974082306120321075a8a3986094a9837062869176918741964171902180a970827097406120a398609470627691874196417190a9708230612032106094706276918491809140317190216071946094a0548193a083549143918091509196419031))).map Grid.toRows)
private def box27516_11_gram38_run0 : Option (Grid 12) := box27516_11_gram38_run0Rows.map Grid.ofRows
private theorem box27516_11_gram38_run0_eq : (box27516_11_gram37_left.bind (run row27516Orientation.signs 32 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210a398ba9563946094a98370628691769182619641864171902180a9708270974082306120321075a8a3986094a9837062869176918741964171902180a970827097406120a398609470627691874196417190a9708230612032106094706276918491809140317190216071946094a0548193a083549143918091509196419031)) = box27516_11_gram38_run0 := by decide +kernel

private def box27516_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram38_run0.bind (run row27516Orientation.signs 32 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210a398ba9563946094a98370628691769182619641864171902180a9708270974082306120321075a8a3986094a9837062869176918741964171902180a9708270))).map Grid.toRows)
private def box27516_11_gram38_run32 : Option (Grid 12) := box27516_11_gram38_run32Rows.map Grid.ofRows
private theorem box27516_11_gram38_run32_eq : (box27516_11_gram38_run0.bind (run row27516Orientation.signs 32 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210a398ba9563946094a98370628691769182619641864171902180a9708270974082306120321075a8a3986094a9837062869176918741964171902180a9708270)) = box27516_11_gram38_run32 := by decide +kernel

private def box27516_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram38_run32.bind (run row27516Orientation.signs 32 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210))).map Grid.toRows)
private def box27516_11_gram38_run64 : Option (Grid 12) := box27516_11_gram38_run64Rows.map Grid.ofRows
private theorem box27516_11_gram38_run64_eq : (box27516_11_gram38_run32.bind (run row27516Orientation.signs 32 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210)) = box27516_11_gram38_run64 := by decide +kernel

private theorem box27516_11_gram38_run : box27516_11_gram37_left.bind (run row27516Orientation.signs 96 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210a398ba9563946094a98370628691769182619641864171902180a9708270974082306120321075a8a3986094a9837062869176918741964171902180a970827097406120a398609470627691874196417190a9708230612032106094706276918491809140317190216071946094a0548193a083549143918091509196419031) = box27516_11_gram38_run64 :=
  run_from_eq row27516Orientation.signs 32 64 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210a398ba9563946094a98370628691769182619641864171902180a9708270974082306120321075a8a3986094a9837062869176918741964171902180a970827097406120a398609470627691874196417190a9708230612032106094706276918491809140317190216071946094a0548193a083549143918091509196419031 box27516_11_gram38_run0_eq (run_from_eq row27516Orientation.signs 32 32 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210a398ba9563946094a98370628691769182619641864171902180a9708270974082306120321075a8a3986094a9837062869176918741964171902180a9708270 box27516_11_gram38_run32_eq (box27516_11_gram38_run64_eq))

def box27516_11_gram38 : Tree 12 := .close 96 0xb052b261526150616021213061205210321065b9b09750976094b7a375a3b763b76270627691b2613261b0619641734163417190218082609740823061203210a398ba9563946094a98370628691769182619641864171902180a9708270974082306120321075a8a3986094a9837062869176918741964171902180a970827097406120a398609470627691874196417190a9708230612032106094706276918491809140317190216071946094a0548193a083549143918091509196419031
private theorem box27516_11_gram38_checked : box27516_11_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram38_run (by decide +kernel)

private def box27516_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram37_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031))).map Grid.toRows)
private def box27516_11_gram39_run0 : Option (Grid 12) := box27516_11_gram39_run0Rows.map Grid.ofRows
private theorem box27516_11_gram39_run0_eq : (box27516_11_gram37_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031)) = box27516_11_gram39_run0 := by decide +kernel

private theorem box27516_11_gram39_run : box27516_11_gram37_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031) = box27516_11_gram39_run0 :=
  box27516_11_gram39_run0_eq

def box27516_11_gram39 : Tree 12 := .close 12 0x61206094964161206094964161206094403196b143919031
private theorem box27516_11_gram39_checked : box27516_11_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram39_run (by decide +kernel)

def box27516_11_gram37 : Tree 12 := .split 4 0x86b9b895b1958593 1 9 (101298524220347) box27516_11_gram38 box27516_11_gram39
private theorem box27516_11_gram37_checked : box27516_11_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram37_run box27516_11_gram37_left_eq box27516_11_gram37_right_eq box27516_11_gram38_checked box27516_11_gram39_checked

private theorem box27516_11_gram40_run : box27516_11_gram36_right.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram36_right :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram36_right

private def box27516_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram36_right 0 0 1 9 (101298524220347) false).map Grid.toRows)
private def box27516_11_gram40_left : Option (Grid 12) := box27516_11_gram40_leftRows.map Grid.ofRows
private theorem box27516_11_gram40_left_eq : splitChild? row27516Orientation.signs box27516_11_gram36_right 0 0 1 9 (101298524220347) false = box27516_11_gram40_left := by decide +kernel

private def box27516_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram36_right 0 0 1 9 (101298524220347) true).map Grid.toRows)
private def box27516_11_gram40_right : Option (Grid 12) := box27516_11_gram40_rightRows.map Grid.ofRows
private theorem box27516_11_gram40_right_eq : splitChild? row27516Orientation.signs box27516_11_gram36_right 0 0 1 9 (101298524220347) true = box27516_11_gram40_right := by decide +kernel

private def box27516_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram40_left.bind (run row27516Orientation.signs 24 0xa980a97070a8a095a985706276918591809150918741503171907194609496548593849354938193a083539143919031))).map Grid.toRows)
private def box27516_11_gram41_run0 : Option (Grid 12) := box27516_11_gram41_run0Rows.map Grid.ofRows
private theorem box27516_11_gram41_run0_eq : (box27516_11_gram40_left.bind (run row27516Orientation.signs 24 0xa980a97070a8a095a985706276918591809150918741503171907194609496548593849354938193a083539143919031)) = box27516_11_gram41_run0 := by decide +kernel

private theorem box27516_11_gram41_run : box27516_11_gram40_left.bind (run row27516Orientation.signs 24 0xa980a97070a8a095a985706276918591809150918741503171907194609496548593849354938193a083539143919031) = box27516_11_gram41_run0 :=
  box27516_11_gram41_run0_eq

def box27516_11_gram41 : Tree 12 := .close 24 0xa980a97070a8a095a985706276918591809150918741503171907194609496548593849354938193a083539143919031
private theorem box27516_11_gram41_checked : box27516_11_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram41_run (by decide +kernel)

private def box27516_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram40_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031))).map Grid.toRows)
private def box27516_11_gram42_run0 : Option (Grid 12) := box27516_11_gram42_run0Rows.map Grid.ofRows
private theorem box27516_11_gram42_run0_eq : (box27516_11_gram40_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031)) = box27516_11_gram42_run0 := by decide +kernel

private theorem box27516_11_gram42_run : box27516_11_gram40_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031) = box27516_11_gram42_run0 :=
  box27516_11_gram42_run0_eq

def box27516_11_gram42 : Tree 12 := .close 12 0x61206094964161206094964161206094403196b143919031
private theorem box27516_11_gram42_checked : box27516_11_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram42_run (by decide +kernel)

def box27516_11_gram40 : Tree 12 := .split 0 0x0 1 9 (101298524220347) box27516_11_gram41 box27516_11_gram42
private theorem box27516_11_gram40_checked : box27516_11_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram40_run box27516_11_gram40_left_eq box27516_11_gram40_right_eq box27516_11_gram41_checked box27516_11_gram42_checked

def box27516_11_gram36 : Tree 12 := .split 2 0x40314391 5 9 (-94775453601648) box27516_11_gram37 box27516_11_gram40
private theorem box27516_11_gram36_checked : box27516_11_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram36_run box27516_11_gram36_left_eq box27516_11_gram36_right_eq box27516_11_gram37_checked box27516_11_gram40_checked

private def box27516_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram35_right.bind (run row27516Orientation.signs 32 0x209696b592b565b352b395b265915361b2619261526196319231603163216021216061206310321065b963946094964160212190612092b66094b2619641923121609230612032106094964160212160612060949641602121606120609440315210b19596b1439150919031))).map Grid.toRows)
private def box27516_11_gram43_run0 : Option (Grid 12) := box27516_11_gram43_run0Rows.map Grid.ofRows
private theorem box27516_11_gram43_run0_eq : (box27516_11_gram35_right.bind (run row27516Orientation.signs 32 0x209696b592b565b352b395b265915361b2619261526196319231603163216021216061206310321065b963946094964160212190612092b66094b2619641923121609230612032106094964160212160612060949641602121606120609440315210b19596b1439150919031)) = box27516_11_gram43_run0 := by decide +kernel

private def box27516_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram43_run0.bind (run row27516Orientation.signs 22 0x209696b592b565b352b395b265915361b2619261526196319231603163216021216061206310321065b96394))).map Grid.toRows)
private def box27516_11_gram43_run32 : Option (Grid 12) := box27516_11_gram43_run32Rows.map Grid.ofRows
private theorem box27516_11_gram43_run32_eq : (box27516_11_gram43_run0.bind (run row27516Orientation.signs 22 0x209696b592b565b352b395b265915361b2619261526196319231603163216021216061206310321065b96394)) = box27516_11_gram43_run32 := by decide +kernel

private theorem box27516_11_gram43_run : box27516_11_gram35_right.bind (run row27516Orientation.signs 54 0x209696b592b565b352b395b265915361b2619261526196319231603163216021216061206310321065b963946094964160212190612092b66094b2619641923121609230612032106094964160212160612060949641602121606120609440315210b19596b1439150919031) = box27516_11_gram43_run32 :=
  run_from_eq row27516Orientation.signs 32 22 0x209696b592b565b352b395b265915361b2619261526196319231603163216021216061206310321065b963946094964160212190612092b66094b2619641923121609230612032106094964160212160612060949641602121606120609440315210b19596b1439150919031 box27516_11_gram43_run0_eq (box27516_11_gram43_run32_eq)

def box27516_11_gram43 : Tree 12 := .close 54 0x209696b592b565b352b395b265915361b2619261526196319231603163216021216061206310321065b963946094964160212190612092b66094b2619641923121609230612032106094964160212160612060949641602121606120609440315210b19596b1439150919031
private theorem box27516_11_gram43_checked : box27516_11_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram43_run (by decide +kernel)

def box27516_11_gram35 : Tree 12 := .split 0 0x0 1 9 (110690392624151) box27516_11_gram36 box27516_11_gram43
private theorem box27516_11_gram35_checked : box27516_11_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram35_run box27516_11_gram35_left_eq box27516_11_gram35_right_eq box27516_11_gram36_checked box27516_11_gram43_checked

private theorem box27516_11_gram44_run : box27516_11_gram34_right.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram34_right :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram34_right

private def box27516_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram34_right 0 0 1 9 (110690392624151) false).map Grid.toRows)
private def box27516_11_gram44_left : Option (Grid 12) := box27516_11_gram44_leftRows.map Grid.ofRows
private theorem box27516_11_gram44_left_eq : splitChild? row27516Orientation.signs box27516_11_gram34_right 0 0 1 9 (110690392624151) false = box27516_11_gram44_left := by decide +kernel

private def box27516_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram34_right 0 0 1 9 (110690392624151) true).map Grid.toRows)
private def box27516_11_gram44_right : Option (Grid 12) := box27516_11_gram44_rightRows.map Grid.ofRows
private theorem box27516_11_gram44_right_eq : splitChild? row27516Orientation.signs box27516_11_gram34_right 0 0 1 9 (110690392624151) true = box27516_11_gram44_right := by decide +kernel

private def box27516_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram44_left.bind (run row27516Orientation.signs 18 0x87907062769173417190706276916094809187414031719485938193a083439180919031))).map Grid.toRows)
private def box27516_11_gram45_run0 : Option (Grid 12) := box27516_11_gram45_run0Rows.map Grid.ofRows
private theorem box27516_11_gram45_run0_eq : (box27516_11_gram44_left.bind (run row27516Orientation.signs 18 0x87907062769173417190706276916094809187414031719485938193a083439180919031)) = box27516_11_gram45_run0 := by decide +kernel

private theorem box27516_11_gram45_run : box27516_11_gram44_left.bind (run row27516Orientation.signs 18 0x87907062769173417190706276916094809187414031719485938193a083439180919031) = box27516_11_gram45_run0 :=
  box27516_11_gram45_run0_eq

private def box27516_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram45_run0 0 0 5 9 (-74981315545491) false).map Grid.toRows)
private def box27516_11_gram45_left : Option (Grid 12) := box27516_11_gram45_leftRows.map Grid.ofRows
private theorem box27516_11_gram45_left_eq : splitChild? row27516Orientation.signs box27516_11_gram45_run0 0 0 5 9 (-74981315545491) false = box27516_11_gram45_left := by decide +kernel

private def box27516_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram45_run0 0 0 5 9 (-74981315545491) true).map Grid.toRows)
private def box27516_11_gram45_right : Option (Grid 12) := box27516_11_gram45_rightRows.map Grid.ofRows
private theorem box27516_11_gram45_right_eq : splitChild? row27516Orientation.signs box27516_11_gram45_run0 0 0 5 9 (-74981315545491) true = box27516_11_gram45_right := by decide +kernel

private def box27516_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram45_left.bind (run row27516Orientation.signs 28 0xa084a480a470a098a095a0737062a490a980a9707640a398a0956094965454915490a980a9707395a0955091503175a8a985859385915391))).map Grid.toRows)
private def box27516_11_gram46_run0 : Option (Grid 12) := box27516_11_gram46_run0Rows.map Grid.ofRows
private theorem box27516_11_gram46_run0_eq : (box27516_11_gram45_left.bind (run row27516Orientation.signs 28 0xa084a480a470a098a095a0737062a490a980a9707640a398a0956094965454915490a980a9707395a0955091503175a8a985859385915391)) = box27516_11_gram46_run0 := by decide +kernel

private theorem box27516_11_gram46_run : box27516_11_gram45_left.bind (run row27516Orientation.signs 28 0xa084a480a470a098a095a0737062a490a980a9707640a398a0956094965454915490a980a9707395a0955091503175a8a985859385915391) = box27516_11_gram46_run0 :=
  box27516_11_gram46_run0_eq

def box27516_11_gram46 : Tree 12 := .close 28 0xa084a480a470a098a095a0737062a490a980a9707640a398a0956094965454915490a980a9707395a0955091503175a8a985859385915391
private theorem box27516_11_gram46_checked : box27516_11_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram46_run (by decide +kernel)

private def box27516_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram45_right.bind (run row27516Orientation.signs 19 0x918797a587a57154859354915341879075905490a98075a870a8a095a9858593859153915091))).map Grid.toRows)
private def box27516_11_gram47_run0 : Option (Grid 12) := box27516_11_gram47_run0Rows.map Grid.ofRows
private theorem box27516_11_gram47_run0_eq : (box27516_11_gram45_right.bind (run row27516Orientation.signs 19 0x918797a587a57154859354915341879075905490a98075a870a8a095a9858593859153915091)) = box27516_11_gram47_run0 := by decide +kernel

private theorem box27516_11_gram47_run : box27516_11_gram45_right.bind (run row27516Orientation.signs 19 0x918797a587a57154859354915341879075905490a98075a870a8a095a9858593859153915091) = box27516_11_gram47_run0 :=
  box27516_11_gram47_run0_eq

def box27516_11_gram47 : Tree 12 := .close 19 0x918797a587a57154859354915341879075905490a98075a870a8a095a9858593859153915091
private theorem box27516_11_gram47_checked : box27516_11_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram47_run (by decide +kernel)

def box27516_11_gram45 : Tree 12 := .split 18 0x87907062769173417190706276916094809187414031719485938193a083439180919031 5 9 (-74981315545491) box27516_11_gram46 box27516_11_gram47
private theorem box27516_11_gram45_checked : box27516_11_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram45_run box27516_11_gram45_left_eq box27516_11_gram45_right_eq box27516_11_gram46_checked box27516_11_gram47_checked

private def box27516_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram44_right.bind (run row27516Orientation.signs 32 0x30616321602121306120321063913261603121606120631060946391964163416021216061206094964160212160612060949641602121606120609496416021216061206094403196b143919031))).map Grid.toRows)
private def box27516_11_gram48_run0 : Option (Grid 12) := box27516_11_gram48_run0Rows.map Grid.ofRows
private theorem box27516_11_gram48_run0_eq : (box27516_11_gram44_right.bind (run row27516Orientation.signs 32 0x30616321602121306120321063913261603121606120631060946391964163416021216061206094964160212160612060949641602121606120609496416021216061206094403196b143919031)) = box27516_11_gram48_run0 := by decide +kernel

private def box27516_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram48_run0.bind (run row27516Orientation.signs 7 0x3061632160212130612032106391))).map Grid.toRows)
private def box27516_11_gram48_run32 : Option (Grid 12) := box27516_11_gram48_run32Rows.map Grid.ofRows
private theorem box27516_11_gram48_run32_eq : (box27516_11_gram48_run0.bind (run row27516Orientation.signs 7 0x3061632160212130612032106391)) = box27516_11_gram48_run32 := by decide +kernel

private theorem box27516_11_gram48_run : box27516_11_gram44_right.bind (run row27516Orientation.signs 39 0x30616321602121306120321063913261603121606120631060946391964163416021216061206094964160212160612060949641602121606120609496416021216061206094403196b143919031) = box27516_11_gram48_run32 :=
  run_from_eq row27516Orientation.signs 32 7 0x30616321602121306120321063913261603121606120631060946391964163416021216061206094964160212160612060949641602121606120609496416021216061206094403196b143919031 box27516_11_gram48_run0_eq (box27516_11_gram48_run32_eq)

def box27516_11_gram48 : Tree 12 := .close 39 0x30616321602121306120321063913261603121606120631060946391964163416021216061206094964160212160612060949641602121606120609496416021216061206094403196b143919031
private theorem box27516_11_gram48_checked : box27516_11_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram48_run (by decide +kernel)

def box27516_11_gram44 : Tree 12 := .split 0 0x0 1 9 (110690392624151) box27516_11_gram45 box27516_11_gram48
private theorem box27516_11_gram44_checked : box27516_11_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram44_run box27516_11_gram44_left_eq box27516_11_gram44_right_eq box27516_11_gram45_checked box27516_11_gram48_checked

def box27516_11_gram34 : Tree 12 := .split 1 0x96b1 5 9 (-84878384573569) box27516_11_gram35 box27516_11_gram44
private theorem box27516_11_gram34_checked : box27516_11_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram34_run box27516_11_gram34_left_eq box27516_11_gram34_right_eq box27516_11_gram35_checked box27516_11_gram44_checked

def box27516_11_gram22 : Tree 12 := .split 0 0x0 1 9 (91906655816543) box27516_11_gram23 box27516_11_gram34
private theorem box27516_11_gram22_checked : box27516_11_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram22_run box27516_11_gram22_left_eq box27516_11_gram22_right_eq box27516_11_gram23_checked box27516_11_gram34_checked

private theorem box27516_11_gram49_run : box27516_11_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram21_right

private def box27516_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram21_right 0 0 1 9 (91906655816543) false).map Grid.toRows)
private def box27516_11_gram49_left : Option (Grid 12) := box27516_11_gram49_leftRows.map Grid.ofRows
private theorem box27516_11_gram49_left_eq : splitChild? row27516Orientation.signs box27516_11_gram21_right 0 0 1 9 (91906655816543) false = box27516_11_gram49_left := by decide +kernel

private def box27516_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram21_right 0 0 1 9 (91906655816543) true).map Grid.toRows)
private def box27516_11_gram49_right : Option (Grid 12) := box27516_11_gram49_rightRows.map Grid.ofRows
private theorem box27516_11_gram49_right_eq : splitChild? row27516Orientation.signs box27516_11_gram21_right 0 0 1 9 (91906655816543) true = box27516_11_gram49_right := by decide +kernel

private def box27516_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram49_left.bind (run row27516Orientation.signs 16 0x6591956165909560965065106094506160519031403160946591439150919641))).map Grid.toRows)
private def box27516_11_gram50_run0 : Option (Grid 12) := box27516_11_gram50_run0Rows.map Grid.ofRows
private theorem box27516_11_gram50_run0_eq : (box27516_11_gram49_left.bind (run row27516Orientation.signs 16 0x6591956165909560965065106094506160519031403160946591439150919641)) = box27516_11_gram50_run0 := by decide +kernel

private theorem box27516_11_gram50_run : box27516_11_gram49_left.bind (run row27516Orientation.signs 16 0x6591956165909560965065106094506160519031403160946591439150919641) = box27516_11_gram50_run0 :=
  box27516_11_gram50_run0_eq

def box27516_11_gram50 : Tree 12 := .close 16 0x6591956165909560965065106094506160519031403160946591439150919641
private theorem box27516_11_gram50_checked : box27516_11_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram50_run (by decide +kernel)

private def box27516_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram49_right.bind (run row27516Orientation.signs 8 0x6094403170948193a08396b143919031))).map Grid.toRows)
private def box27516_11_gram51_run0 : Option (Grid 12) := box27516_11_gram51_run0Rows.map Grid.ofRows
private theorem box27516_11_gram51_run0_eq : (box27516_11_gram49_right.bind (run row27516Orientation.signs 8 0x6094403170948193a08396b143919031)) = box27516_11_gram51_run0 := by decide +kernel

private theorem box27516_11_gram51_run : box27516_11_gram49_right.bind (run row27516Orientation.signs 8 0x6094403170948193a08396b143919031) = box27516_11_gram51_run0 :=
  box27516_11_gram51_run0_eq

private def box27516_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram51_run0 0 0 5 9 (-45290108461255) false).map Grid.toRows)
private def box27516_11_gram51_left : Option (Grid 12) := box27516_11_gram51_leftRows.map Grid.ofRows
private theorem box27516_11_gram51_left_eq : splitChild? row27516Orientation.signs box27516_11_gram51_run0 0 0 5 9 (-45290108461255) false = box27516_11_gram51_left := by decide +kernel

private def box27516_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram51_run0 0 0 5 9 (-45290108461255) true).map Grid.toRows)
private def box27516_11_gram51_right : Option (Grid 12) := box27516_11_gram51_rightRows.map Grid.ofRows
private theorem box27516_11_gram51_right_eq : splitChild? row27516Orientation.signs box27516_11_gram51_run0 0 0 5 9 (-45290108461255) true = box27516_11_gram51_right := by decide +kernel

private theorem box27516_11_gram52_run : box27516_11_gram51_left.bind (run row27516Orientation.signs 0 0x0) = box27516_11_gram51_left :=
  run_from_zero row27516Orientation.signs 0 box27516_11_gram51_left

private def box27516_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram51_left 0 0 1 9 (110690392624151) false).map Grid.toRows)
private def box27516_11_gram52_left : Option (Grid 12) := box27516_11_gram52_leftRows.map Grid.ofRows
private theorem box27516_11_gram52_left_eq : splitChild? row27516Orientation.signs box27516_11_gram51_left 0 0 1 9 (110690392624151) false = box27516_11_gram52_left := by decide +kernel

private def box27516_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram51_left 0 0 1 9 (110690392624151) true).map Grid.toRows)
private def box27516_11_gram52_right : Option (Grid 12) := box27516_11_gram52_rightRows.map Grid.ofRows
private theorem box27516_11_gram52_right_eq : splitChild? row27516Orientation.signs box27516_11_gram51_left 0 0 1 9 (110690392624151) true = box27516_11_gram52_right := by decide +kernel

private def box27516_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram52_left.bind (run row27516Orientation.signs 27 0x907570627590764075a887a5609496548593706276915491874153414031759054907190719481937062769154914391509190317190))).map Grid.toRows)
private def box27516_11_gram53_run0 : Option (Grid 12) := box27516_11_gram53_run0Rows.map Grid.ofRows
private theorem box27516_11_gram53_run0_eq : (box27516_11_gram52_left.bind (run row27516Orientation.signs 27 0x907570627590764075a887a5609496548593706276915491874153414031759054907190719481937062769154914391509190317190)) = box27516_11_gram53_run0 := by decide +kernel

private theorem box27516_11_gram53_run : box27516_11_gram52_left.bind (run row27516Orientation.signs 27 0x907570627590764075a887a5609496548593706276915491874153414031759054907190719481937062769154914391509190317190) = box27516_11_gram53_run0 :=
  box27516_11_gram53_run0_eq

def box27516_11_gram53 : Tree 12 := .close 27 0x907570627590764075a887a5609496548593706276915491874153414031759054907190719481937062769154914391509190317190
private theorem box27516_11_gram53_checked : box27516_11_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram53_run (by decide +kernel)

private def box27516_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram52_right.bind (run row27516Orientation.signs 32 0x603160212130612032103261603163213270216061206310321073956094706263919641734163416021216097407640612075a86094706287419641602187907190216097406120609470629641602121607640612060949641612060948591809140318593819396b143919031))).map Grid.toRows)
private def box27516_11_gram54_run0 : Option (Grid 12) := box27516_11_gram54_run0Rows.map Grid.ofRows
private theorem box27516_11_gram54_run0_eq : (box27516_11_gram52_right.bind (run row27516Orientation.signs 32 0x603160212130612032103261603163213270216061206310321073956094706263919641734163416021216097407640612075a86094706287419641602187907190216097406120609470629641602121607640612060949641612060948591809140318593819396b143919031)) = box27516_11_gram54_run0 := by decide +kernel

private def box27516_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram54_run0.bind (run row27516Orientation.signs 23 0x60316021213061203210326160316321327021606120631032107395609470626391964173416341602121609740))).map Grid.toRows)
private def box27516_11_gram54_run32 : Option (Grid 12) := box27516_11_gram54_run32Rows.map Grid.ofRows
private theorem box27516_11_gram54_run32_eq : (box27516_11_gram54_run0.bind (run row27516Orientation.signs 23 0x60316021213061203210326160316321327021606120631032107395609470626391964173416341602121609740)) = box27516_11_gram54_run32 := by decide +kernel

private theorem box27516_11_gram54_run : box27516_11_gram52_right.bind (run row27516Orientation.signs 55 0x603160212130612032103261603163213270216061206310321073956094706263919641734163416021216097407640612075a86094706287419641602187907190216097406120609470629641602121607640612060949641612060948591809140318593819396b143919031) = box27516_11_gram54_run32 :=
  run_from_eq row27516Orientation.signs 32 23 0x603160212130612032103261603163213270216061206310321073956094706263919641734163416021216097407640612075a86094706287419641602187907190216097406120609470629641602121607640612060949641612060948591809140318593819396b143919031 box27516_11_gram54_run0_eq (box27516_11_gram54_run32_eq)

def box27516_11_gram54 : Tree 12 := .close 55 0x603160212130612032103261603163213270216061206310321073956094706263919641734163416021216097407640612075a86094706287419641602187907190216097406120609470629641602121607640612060949641612060948591809140318593819396b143919031
private theorem box27516_11_gram54_checked : box27516_11_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram54_run (by decide +kernel)

def box27516_11_gram52 : Tree 12 := .split 0 0x0 1 9 (110690392624151) box27516_11_gram53 box27516_11_gram54
private theorem box27516_11_gram52_checked : box27516_11_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram52_run box27516_11_gram52_left_eq box27516_11_gram52_right_eq box27516_11_gram53_checked box27516_11_gram54_checked

private def box27516_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram51_right.bind (run row27516Orientation.signs 32 0x639565b35341635065b3546150616350618465b386b1869150616350b895b39596b465b3706263507640b49560949681506185415341659463946094965486b163b154916051549086b985b9b895b19585935091))).map Grid.toRows)
private def box27516_11_gram55_run0 : Option (Grid 12) := box27516_11_gram55_run0Rows.map Grid.ofRows
private theorem box27516_11_gram55_run0_eq : (box27516_11_gram51_right.bind (run row27516Orientation.signs 32 0x639565b35341635065b3546150616350618465b386b1869150616350b895b39596b465b3706263507640b49560949681506185415341659463946094965486b163b154916051549086b985b9b895b19585935091)) = box27516_11_gram55_run0 := by decide +kernel

private def box27516_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram55_run0.bind (run row27516Orientation.signs 10 0x639565b35341635065b3546150616350618465b3))).map Grid.toRows)
private def box27516_11_gram55_run32 : Option (Grid 12) := box27516_11_gram55_run32Rows.map Grid.ofRows
private theorem box27516_11_gram55_run32_eq : (box27516_11_gram55_run0.bind (run row27516Orientation.signs 10 0x639565b35341635065b3546150616350618465b3)) = box27516_11_gram55_run32 := by decide +kernel

private theorem box27516_11_gram55_run : box27516_11_gram51_right.bind (run row27516Orientation.signs 42 0x639565b35341635065b3546150616350618465b386b1869150616350b895b39596b465b3706263507640b49560949681506185415341659463946094965486b163b154916051549086b985b9b895b19585935091) = box27516_11_gram55_run32 :=
  run_from_eq row27516Orientation.signs 32 10 0x639565b35341635065b3546150616350618465b386b1869150616350b895b39596b465b3706263507640b49560949681506185415341659463946094965486b163b154916051549086b985b9b895b19585935091 box27516_11_gram55_run0_eq (box27516_11_gram55_run32_eq)

private def box27516_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram55_run32 0 0 1 9 (110690392624151) false).map Grid.toRows)
private def box27516_11_gram55_left : Option (Grid 12) := box27516_11_gram55_leftRows.map Grid.ofRows
private theorem box27516_11_gram55_left_eq : splitChild? row27516Orientation.signs box27516_11_gram55_run32 0 0 1 9 (110690392624151) false = box27516_11_gram55_left := by decide +kernel

private def box27516_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_11_gram55_run32 0 0 1 9 (110690392624151) true).map Grid.toRows)
private def box27516_11_gram55_right : Option (Grid 12) := box27516_11_gram55_rightRows.map Grid.ofRows
private theorem box27516_11_gram55_right_eq : splitChild? row27516Orientation.signs box27516_11_gram55_run32 0 0 1 9 (110690392624151) true = box27516_11_gram55_right := by decide +kernel

private def box27516_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram55_left.bind (run row27516Orientation.signs 7 0x6354546365915491539143919651))).map Grid.toRows)
private def box27516_11_gram56_run0 : Option (Grid 12) := box27516_11_gram56_run0Rows.map Grid.ofRows
private theorem box27516_11_gram56_run0_eq : (box27516_11_gram55_left.bind (run row27516Orientation.signs 7 0x6354546365915491539143919651)) = box27516_11_gram56_run0 := by decide +kernel

private theorem box27516_11_gram56_run : box27516_11_gram55_left.bind (run row27516Orientation.signs 7 0x6354546365915491539143919651) = box27516_11_gram56_run0 :=
  box27516_11_gram56_run0_eq

def box27516_11_gram56 : Tree 12 := .close 7 0x6354546365915491539143919651
private theorem box27516_11_gram56_checked : box27516_11_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box27516_11_gram56_run (by decide +kernel)

private def box27516_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_11_gram55_right.bind (run row27516Orientation.signs 17 0x80a7a09797a587a5a095a98585937062506153418790759060945491439180919031))).map Grid.toRows)
private def box27516_11_gram57_run0 : Option (Grid 12) := box27516_11_gram57_run0Rows.map Grid.ofRows
private theorem box27516_11_gram57_run0_eq : (box27516_11_gram55_right.bind (run row27516Orientation.signs 17 0x80a7a09797a587a5a095a98585937062506153418790759060945491439180919031)) = box27516_11_gram57_run0 := by decide +kernel

private theorem box27516_11_gram57_run : box27516_11_gram55_right.bind (run row27516Orientation.signs 17 0x80a7a09797a587a5a095a98585937062506153418790759060945491439180919031) = box27516_11_gram57_run0 :=
  box27516_11_gram57_run0_eq

def box27516_11_gram57 : Tree 12 := .close 17 0x80a7a09797a587a5a095a98585937062506153418790759060945491439180919031
private theorem box27516_11_gram57_checked : box27516_11_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box27516_11_gram57_run (by decide +kernel)

def box27516_11_gram55 : Tree 12 := .split 42 0x639565b35341635065b3546150616350618465b386b1869150616350b895b39596b465b3706263507640b49560949681506185415341659463946094965486b163b154916051549086b985b9b895b19585935091 1 9 (110690392624151) box27516_11_gram56 box27516_11_gram57
private theorem box27516_11_gram55_checked : box27516_11_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram55_run box27516_11_gram55_left_eq box27516_11_gram55_right_eq box27516_11_gram56_checked box27516_11_gram57_checked

def box27516_11_gram51 : Tree 12 := .split 8 0x6094403170948193a08396b143919031 5 9 (-45290108461255) box27516_11_gram52 box27516_11_gram55
private theorem box27516_11_gram51_checked : box27516_11_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram51_run box27516_11_gram51_left_eq box27516_11_gram51_right_eq box27516_11_gram52_checked box27516_11_gram55_checked

def box27516_11_gram49 : Tree 12 := .split 0 0x0 1 9 (91906655816543) box27516_11_gram50 box27516_11_gram51
private theorem box27516_11_gram49_checked : box27516_11_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram49_run box27516_11_gram49_left_eq box27516_11_gram49_right_eq box27516_11_gram50_checked box27516_11_gram51_checked

def box27516_11_gram21 : Tree 12 := .split 0 0x0 5 9 (-65084246517412) box27516_11_gram22 box27516_11_gram49
theorem box27516_11_gram21_checked : box27516_11_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_11_gram21_run box27516_11_gram21_left_eq box27516_11_gram21_right_eq box27516_11_gram22_checked box27516_11_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
