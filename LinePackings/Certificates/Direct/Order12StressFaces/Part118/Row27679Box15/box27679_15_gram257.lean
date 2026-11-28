module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram249_right.bind (run row27679Orientation.signs 12 0x862182732173a871327086b9a1976197a187974170417031))).map Grid.toRows)
private def box27679_15_gram257_run0 : Option (Grid 12) := box27679_15_gram257_run0Rows.map Grid.ofRows
private theorem box27679_15_gram257_run0_eq : (box27679_15_gram249_right.bind (run row27679Orientation.signs 12 0x862182732173a871327086b9a1976197a187974170417031)) = box27679_15_gram257_run0 := by decide +kernel

private theorem box27679_15_gram257_run : box27679_15_gram249_right.bind (run row27679Orientation.signs 12 0x862182732173a871327086b9a1976197a187974170417031) = box27679_15_gram257_run0 :=
  box27679_15_gram257_run0_eq

private def box27679_15_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram257_run0 0 0 3 4 (138104049310486) false).map Grid.toRows)
private def box27679_15_gram257_left : Option (Grid 12) := box27679_15_gram257_leftRows.map Grid.ofRows
private theorem box27679_15_gram257_left_eq : splitChild? row27679Orientation.signs box27679_15_gram257_run0 0 0 3 4 (138104049310486) false = box27679_15_gram257_left := by decide +kernel

private def box27679_15_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram257_run0 0 0 3 4 (138104049310486) true).map Grid.toRows)
private def box27679_15_gram257_right : Option (Grid 12) := box27679_15_gram257_rightRows.map Grid.ofRows
private theorem box27679_15_gram257_right_eq : splitChild? row27679Orientation.signs box27679_15_gram257_run0 0 0 3 4 (138104049310486) true = box27679_15_gram257_right := by decide +kernel

private def box27679_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram257_left.bind (run row27679Orientation.signs 32 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873a6738273a073b0a276325341b490a2873287b296a395a095b084b0a2b281b67195715471826161a575a3b193a873a673827321737632b781847153419270327086b963b9b398a197a187a087b296a395b1848193a97398738073b6819571847154719271974170318621a3878273817321739843914390438043327173414031))).map Grid.toRows)
private def box27679_15_gram258_run0 : Option (Grid 12) := box27679_15_gram258_run0Rows.map Grid.ofRows
private theorem box27679_15_gram258_run0_eq : (box27679_15_gram257_left.bind (run row27679Orientation.signs 32 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873a6738273a073b0a276325341b490a2873287b296a395a095b084b0a2b281b67195715471826161a575a3b193a873a673827321737632b781847153419270327086b963b9b398a197a187a087b296a395b1848193a97398738073b6819571847154719271974170318621a3878273817321739843914390438043327173414031)) = box27679_15_gram258_run0 := by decide +kernel

private def box27679_15_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram258_run0.bind (run row27679Orientation.signs 32 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873a6738273a073b0a276325341b490a2873287b296a395a095b084b0a2b281b67195715471826161a575a3b193a873a673827321737632b7818471534192703270))).map Grid.toRows)
private def box27679_15_gram258_run32 : Option (Grid 12) := box27679_15_gram258_run32Rows.map Grid.ofRows
private theorem box27679_15_gram258_run32_eq : (box27679_15_gram258_run0.bind (run row27679Orientation.signs 32 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873a6738273a073b0a276325341b490a2873287b296a395a095b084b0a2b281b67195715471826161a575a3b193a873a673827321737632b7818471534192703270)) = box27679_15_gram258_run32 := by decide +kernel

private def box27679_15_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram258_run32.bind (run row27679Orientation.signs 15 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873))).map Grid.toRows)
private def box27679_15_gram258_run64 : Option (Grid 12) := box27679_15_gram258_run64Rows.map Grid.ofRows
private theorem box27679_15_gram258_run64_eq : (box27679_15_gram258_run32.bind (run row27679Orientation.signs 15 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873)) = box27679_15_gram258_run64 := by decide +kernel

private theorem box27679_15_gram258_run : box27679_15_gram257_left.bind (run row27679Orientation.signs 79 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873a6738273a073b0a276325341b490a2873287b296a395a095b084b0a2b281b67195715471826161a575a3b193a873a673827321737632b781847153419270327086b963b9b398a197a187a087b296a395b1848193a97398738073b6819571847154719271974170318621a3878273817321739843914390438043327173414031) = box27679_15_gram258_run64 :=
  run_from_eq row27679Orientation.signs 32 47 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873a6738273a073b0a276325341b490a2873287b296a395a095b084b0a2b281b67195715471826161a575a3b193a873a673827321737632b781847153419270327086b963b9b398a197a187a087b296a395b1848193a97398738073b6819571847154719271974170318621a3878273817321739843914390438043327173414031 box27679_15_gram258_run0_eq (run_from_eq row27679Orientation.signs 32 15 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873a6738273a073b0a276325341b490a2873287b296a395a095b084b0a2b281b67195715471826161a575a3b193a873a673827321737632b7818471534192703270 box27679_15_gram258_run32_eq (box27679_15_gram258_run64_eq))

private def box27679_15_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram258_run64 0 0 1 7 (-81382142948177) false).map Grid.toRows)
private def box27679_15_gram258_left : Option (Grid 12) := box27679_15_gram258_leftRows.map Grid.ofRows
private theorem box27679_15_gram258_left_eq : splitChild? row27679Orientation.signs box27679_15_gram258_run64 0 0 1 7 (-81382142948177) false = box27679_15_gram258_left := by decide +kernel

private def box27679_15_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram258_run64 0 0 1 7 (-81382142948177) true).map Grid.toRows)
private def box27679_15_gram258_right : Option (Grid 12) := box27679_15_gram258_rightRows.map Grid.ofRows
private theorem box27679_15_gram258_right_eq : splitChild? row27679Orientation.signs box27679_15_gram258_run64 0 0 1 7 (-81382142948177) true = box27679_15_gram258_right := by decide +kernel

private def box27679_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram258_left.bind (run row27679Orientation.signs 30 0x708680737063637260727062763276817031327086b963b960b9b398328761a5b08481939873a6738073b0a260727632b6718471974173417031b490))).map Grid.toRows)
private def box27679_15_gram259_run0 : Option (Grid 12) := box27679_15_gram259_run0Rows.map Grid.ofRows
private theorem box27679_15_gram259_run0_eq : (box27679_15_gram258_left.bind (run row27679Orientation.signs 30 0x708680737063637260727062763276817031327086b963b960b9b398328761a5b08481939873a6738073b0a260727632b6718471974173417031b490)) = box27679_15_gram259_run0 := by decide +kernel

private theorem box27679_15_gram259_run : box27679_15_gram258_left.bind (run row27679Orientation.signs 30 0x708680737063637260727062763276817031327086b963b960b9b398328761a5b08481939873a6738073b0a260727632b6718471974173417031b490) = box27679_15_gram259_run0 :=
  box27679_15_gram259_run0_eq

def box27679_15_gram259 : Tree 12 := .close 30 0x708680737063637260727062763276817031327086b963b960b9b398328761a5b08481939873a6738073b0a260727632b6718471974173417031b490
private theorem box27679_15_gram259_checked : box27679_15_gram259.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram258_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram259_run (by decide +kernel)

private def box27679_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram258_right.bind (run row27679Orientation.signs 17 0x10636372607276817031327086b963b960b9b39861a581939873a673974173417031))).map Grid.toRows)
private def box27679_15_gram260_run0 : Option (Grid 12) := box27679_15_gram260_run0Rows.map Grid.ofRows
private theorem box27679_15_gram260_run0_eq : (box27679_15_gram258_right.bind (run row27679Orientation.signs 17 0x10636372607276817031327086b963b960b9b39861a581939873a673974173417031)) = box27679_15_gram260_run0 := by decide +kernel

private theorem box27679_15_gram260_run : box27679_15_gram258_right.bind (run row27679Orientation.signs 17 0x10636372607276817031327086b963b960b9b39861a581939873a673974173417031) = box27679_15_gram260_run0 :=
  box27679_15_gram260_run0_eq

def box27679_15_gram260 : Tree 12 := .close 17 0x10636372607276817031327086b963b960b9b39861a581939873a673974173417031
private theorem box27679_15_gram260_checked : box27679_15_gram260.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram258_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram260_run (by decide +kernel)

def box27679_15_gram258 : Tree 12 := .split 79 0xa2873287b2969276a395a0957681b67195718261a9b061a5b08475a3a873a6738273a073b0a276325341b490a2873287b296a395a095b084b0a2b281b67195715471826161a575a3b193a873a673827321737632b781847153419270327086b963b9b398a197a187a087b296a395b1848193a97398738073b6819571847154719271974170318621a3878273817321739843914390438043327173414031 1 7 (-81382142948177) box27679_15_gram259 box27679_15_gram260
private theorem box27679_15_gram258_checked : box27679_15_gram258.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram257_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram258_run box27679_15_gram258_left_eq box27679_15_gram258_right_eq box27679_15_gram259_checked box27679_15_gram260_checked

private def box27679_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram257_right.bind (run row27679Orientation.signs 32 0xa395b084b0a2b28195718261327086b963b9b398a1976197a187a087b29675a38193a9739873b781b681847192719741703186b9b1986197a387987382738173217380739843914390438043763273414031))).map Grid.toRows)
private def box27679_15_gram261_run0 : Option (Grid 12) := box27679_15_gram261_run0Rows.map Grid.ofRows
private theorem box27679_15_gram261_run0_eq : (box27679_15_gram257_right.bind (run row27679Orientation.signs 32 0xa395b084b0a2b28195718261327086b963b9b398a1976197a187a087b29675a38193a9739873b781b681847192719741703186b9b1986197a387987382738173217380739843914390438043763273414031)) = box27679_15_gram261_run0 := by decide +kernel

private def box27679_15_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram261_run0.bind (run row27679Orientation.signs 9 0xa395b084b0a2b28195718261327086b963b9))).map Grid.toRows)
private def box27679_15_gram261_run32 : Option (Grid 12) := box27679_15_gram261_run32Rows.map Grid.ofRows
private theorem box27679_15_gram261_run32_eq : (box27679_15_gram261_run0.bind (run row27679Orientation.signs 9 0xa395b084b0a2b28195718261327086b963b9)) = box27679_15_gram261_run32 := by decide +kernel

private theorem box27679_15_gram261_run : box27679_15_gram257_right.bind (run row27679Orientation.signs 41 0xa395b084b0a2b28195718261327086b963b9b398a1976197a187a087b29675a38193a9739873b781b681847192719741703186b9b1986197a387987382738173217380739843914390438043763273414031) = box27679_15_gram261_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa395b084b0a2b28195718261327086b963b9b398a1976197a187a087b29675a38193a9739873b781b681847192719741703186b9b1986197a387987382738173217380739843914390438043763273414031 box27679_15_gram261_run0_eq (box27679_15_gram261_run32_eq)

private def box27679_15_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram261_run32 0 0 1 7 (-81382142948177) false).map Grid.toRows)
private def box27679_15_gram261_left : Option (Grid 12) := box27679_15_gram261_leftRows.map Grid.ofRows
private theorem box27679_15_gram261_left_eq : splitChild? row27679Orientation.signs box27679_15_gram261_run32 0 0 1 7 (-81382142948177) false = box27679_15_gram261_left := by decide +kernel

private def box27679_15_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram261_run32 0 0 1 7 (-81382142948177) true).map Grid.toRows)
private def box27679_15_gram261_right : Option (Grid 12) := box27679_15_gram261_rightRows.map Grid.ofRows
private theorem box27679_15_gram261_right_eq : splitChild? row27679Orientation.signs box27679_15_gram261_run32 0 0 1 7 (-81382142948177) true = box27679_15_gram261_right := by decide +kernel

private def box27679_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram261_left.bind (run row27679Orientation.signs 24 0x90b8b096b064b683608386738073607276327681703186b963b9b398649761a581939873a6737632b671327197417341))).map Grid.toRows)
private def box27679_15_gram262_run0 : Option (Grid 12) := box27679_15_gram262_run0Rows.map Grid.ofRows
private theorem box27679_15_gram262_run0_eq : (box27679_15_gram261_left.bind (run row27679Orientation.signs 24 0x90b8b096b064b683608386738073607276327681703186b963b9b398649761a581939873a6737632b671327197417341)) = box27679_15_gram262_run0 := by decide +kernel

private theorem box27679_15_gram262_run : box27679_15_gram261_left.bind (run row27679Orientation.signs 24 0x90b8b096b064b683608386738073607276327681703186b963b9b398649761a581939873a6737632b671327197417341) = box27679_15_gram262_run0 :=
  box27679_15_gram262_run0_eq

def box27679_15_gram262 : Tree 12 := .close 24 0x90b8b096b064b683608386738073607276327681703186b963b9b398649761a581939873a6737632b671327197417341
private theorem box27679_15_gram262_checked : box27679_15_gram262.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram261_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram262_run (by decide +kernel)

private def box27679_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram261_right.bind (run row27679Orientation.signs 32 0xb096b084b68360838673807363728072607276327681847182617031b490327086b963b9b39861a5b08481939873a673217380737632b67184713271974173417031b490))).map Grid.toRows)
private def box27679_15_gram263_run0 : Option (Grid 12) := box27679_15_gram263_run0Rows.map Grid.ofRows
private theorem box27679_15_gram263_run0_eq : (box27679_15_gram261_right.bind (run row27679Orientation.signs 32 0xb096b084b68360838673807363728072607276327681847182617031b490327086b963b9b39861a5b08481939873a673217380737632b67184713271974173417031b490)) = box27679_15_gram263_run0 := by decide +kernel

private def box27679_15_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram263_run0.bind (run row27679Orientation.signs 2 0xb096b084))).map Grid.toRows)
private def box27679_15_gram263_run32 : Option (Grid 12) := box27679_15_gram263_run32Rows.map Grid.ofRows
private theorem box27679_15_gram263_run32_eq : (box27679_15_gram263_run0.bind (run row27679Orientation.signs 2 0xb096b084)) = box27679_15_gram263_run32 := by decide +kernel

private theorem box27679_15_gram263_run : box27679_15_gram261_right.bind (run row27679Orientation.signs 34 0xb096b084b68360838673807363728072607276327681847182617031b490327086b963b9b39861a5b08481939873a673217380737632b67184713271974173417031b490) = box27679_15_gram263_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0xb096b084b68360838673807363728072607276327681847182617031b490327086b963b9b39861a5b08481939873a673217380737632b67184713271974173417031b490 box27679_15_gram263_run0_eq (box27679_15_gram263_run32_eq)

def box27679_15_gram263 : Tree 12 := .close 34 0xb096b084b68360838673807363728072607276327681847182617031b490327086b963b9b39861a5b08481939873a673217380737632b67184713271974173417031b490
private theorem box27679_15_gram263_checked : box27679_15_gram263.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram261_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram263_run (by decide +kernel)

def box27679_15_gram261 : Tree 12 := .split 41 0xa395b084b0a2b28195718261327086b963b9b398a1976197a187a087b29675a38193a9739873b781b681847192719741703186b9b1986197a387987382738173217380739843914390438043763273414031 1 7 (-81382142948177) box27679_15_gram262 box27679_15_gram263
private theorem box27679_15_gram261_checked : box27679_15_gram261.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram257_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram261_run box27679_15_gram261_left_eq box27679_15_gram261_right_eq box27679_15_gram262_checked box27679_15_gram263_checked

def box27679_15_gram257 : Tree 12 := .split 12 0x862182732173a871327086b9a1976197a187974170417031 3 4 (138104049310486) box27679_15_gram258 box27679_15_gram261
theorem box27679_15_gram257_checked : box27679_15_gram257.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram249_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram257_run box27679_15_gram257_left_eq box27679_15_gram257_right_eq box27679_15_gram258_checked box27679_15_gram261_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
