module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box12.Bounds

/-! # Gram checks for row 30204 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30204_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_12_gram0_right.bind (run row30204Orientation.signs 13 0x80a2823080a2823082ba32a7a063a3726072a364536432647643))).map Grid.toRows)
private def box30204_12_gram20_run0 : Option (Grid 12) := box30204_12_gram20_run0Rows.map Grid.ofRows
private theorem box30204_12_gram20_run0_eq : (box30204_12_gram0_right.bind (run row30204Orientation.signs 13 0x80a2823080a2823082ba32a7a063a3726072a364536432647643)) = box30204_12_gram20_run0 := by decide +kernel

private theorem box30204_12_gram20_run : box30204_12_gram0_right.bind (run row30204Orientation.signs 13 0x80a2823080a2823082ba32a7a063a3726072a364536432647643) = box30204_12_gram20_run0 :=
  box30204_12_gram20_run0_eq

private def box30204_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_12_gram20_run0 0 0 3 4 (106498211962903) false).map Grid.toRows)
private def box30204_12_gram20_left : Option (Grid 12) := box30204_12_gram20_leftRows.map Grid.ofRows
private theorem box30204_12_gram20_left_eq : splitChild? row30204Orientation.signs box30204_12_gram20_run0 0 0 3 4 (106498211962903) false = box30204_12_gram20_left := by decide +kernel

private def box30204_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_12_gram20_run0 0 0 3 4 (106498211962903) true).map Grid.toRows)
private def box30204_12_gram20_right : Option (Grid 12) := box30204_12_gram20_rightRows.map Grid.ofRows
private theorem box30204_12_gram20_right_eq : splitChild? row30204Orientation.signs box30204_12_gram20_run0 0 0 3 4 (106498211962903) true = box30204_12_gram20_right := by decide +kernel

private def box30204_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_12_gram20_left.bind (run row30204Orientation.signs 12 0x3120429692a382a3215332a7a36482643264426386438230))).map Grid.toRows)
private def box30204_12_gram21_run0 : Option (Grid 12) := box30204_12_gram21_run0Rows.map Grid.ofRows
private theorem box30204_12_gram21_run0_eq : (box30204_12_gram20_left.bind (run row30204Orientation.signs 12 0x3120429692a382a3215332a7a36482643264426386438230)) = box30204_12_gram21_run0 := by decide +kernel

private theorem box30204_12_gram21_run : box30204_12_gram20_left.bind (run row30204Orientation.signs 12 0x3120429692a382a3215332a7a36482643264426386438230) = box30204_12_gram21_run0 :=
  box30204_12_gram21_run0_eq

private def box30204_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_12_gram21_run0 0 0 3 4 (93548934891243) false).map Grid.toRows)
private def box30204_12_gram21_left : Option (Grid 12) := box30204_12_gram21_leftRows.map Grid.ofRows
private theorem box30204_12_gram21_left_eq : splitChild? row30204Orientation.signs box30204_12_gram21_run0 0 0 3 4 (93548934891243) false = box30204_12_gram21_left := by decide +kernel

private def box30204_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_12_gram21_run0 0 0 3 4 (93548934891243) true).map Grid.toRows)
private def box30204_12_gram21_right : Option (Grid 12) := box30204_12_gram21_rightRows.map Grid.ofRows
private theorem box30204_12_gram21_right_eq : splitChild? row30204Orientation.signs box30204_12_gram21_run0 0 0 3 4 (93548934891243) true = box30204_12_gram21_right := by decide +kernel

private def box30204_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_12_gram21_left.bind (run row30204Orientation.signs 32 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164614331204286619591a43264a16495b3a19361432143312082bab3a8b2a842866195ba94b69495b382a3546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a3643264864361432143))).map Grid.toRows)
private def box30204_12_gram22_run0 : Option (Grid 12) := box30204_12_gram22_run0Rows.map Grid.ofRows
private theorem box30204_12_gram22_run0_eq : (box30204_12_gram21_left.bind (run row30204Orientation.signs 32 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164614331204286619591a43264a16495b3a19361432143312082bab3a8b2a842866195ba94b69495b382a3546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a3643264864361432143)) = box30204_12_gram22_run0 := by decide +kernel

private def box30204_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_12_gram22_run0.bind (run row30204Orientation.signs 32 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164614331204286619591a43264a16495b3a19361432143))).map Grid.toRows)
private def box30204_12_gram22_run32 : Option (Grid 12) := box30204_12_gram22_run32Rows.map Grid.ofRows
private theorem box30204_12_gram22_run32_eq : (box30204_12_gram22_run0.bind (run row30204Orientation.signs 32 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164614331204286619591a43264a16495b3a19361432143)) = box30204_12_gram22_run32 := by decide +kernel

private def box30204_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_12_gram22_run32.bind (run row30204Orientation.signs 25 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a4))).map Grid.toRows)
private def box30204_12_gram22_run64 : Option (Grid 12) := box30204_12_gram22_run64Rows.map Grid.ofRows
private theorem box30204_12_gram22_run64_eq : (box30204_12_gram22_run32.bind (run row30204Orientation.signs 25 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a4)) = box30204_12_gram22_run64 := by decide +kernel

private theorem box30204_12_gram22_run : box30204_12_gram21_left.bind (run row30204Orientation.signs 89 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164614331204286619591a43264a16495b3a19361432143312082bab3a8b2a842866195ba94b69495b382a3546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a3643264864361432143) = box30204_12_gram22_run64 :=
  run_from_eq row30204Orientation.signs 32 57 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164614331204286619591a43264a16495b3a19361432143312082bab3a8b2a842866195ba94b69495b382a3546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a3643264864361432143 box30204_12_gram22_run0_eq (run_from_eq row30204Orientation.signs 32 25 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164614331204286619591a43264a16495b3a19361432143 box30204_12_gram22_run32_eq (box30204_12_gram22_run64_eq))

def box30204_12_gram22 : Tree 12 := .close 89 0x213031b921b5b16591a4a164b1936143659131202186619591a49564a164816495b361436591b391546131202186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164614331204286619591a43264a16495b3a19361432143312082bab3a8b2a842866195ba94b69495b382a3546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a3643264864361432143
private theorem box30204_12_gram22_checked : box30204_12_gram22.checkToFrom row30204Orientation.signs (fun _ => false) box30204_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box30204_12_gram22_run (by decide +kernel)

private def box30204_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_12_gram21_right.bind (run row30204Orientation.signs 27 0x5431312053b954962195926565949564926495b35463426321536543b3a8ba9853a732a7a8949864a564a36493645364326454638643))).map Grid.toRows)
private def box30204_12_gram23_run0 : Option (Grid 12) := box30204_12_gram23_run0Rows.map Grid.ofRows
private theorem box30204_12_gram23_run0_eq : (box30204_12_gram21_right.bind (run row30204Orientation.signs 27 0x5431312053b954962195926565949564926495b35463426321536543b3a8ba9853a732a7a8949864a564a36493645364326454638643)) = box30204_12_gram23_run0 := by decide +kernel

private theorem box30204_12_gram23_run : box30204_12_gram21_right.bind (run row30204Orientation.signs 27 0x5431312053b954962195926565949564926495b35463426321536543b3a8ba9853a732a7a8949864a564a36493645364326454638643) = box30204_12_gram23_run0 :=
  box30204_12_gram23_run0_eq

def box30204_12_gram23 : Tree 12 := .close 27 0x5431312053b954962195926565949564926495b35463426321536543b3a8ba9853a732a7a8949864a564a36493645364326454638643
private theorem box30204_12_gram23_checked : box30204_12_gram23.checkToFrom row30204Orientation.signs (fun _ => false) box30204_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box30204_12_gram23_run (by decide +kernel)

def box30204_12_gram21 : Tree 12 := .split 12 0x3120429692a382a3215332a7a36482643264426386438230 3 4 (93548934891243) box30204_12_gram22 box30204_12_gram23
private theorem box30204_12_gram21_checked : box30204_12_gram21.checkToFrom row30204Orientation.signs (fun _ => false) box30204_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box30204_12_gram21_run box30204_12_gram21_left_eq box30204_12_gram21_right_eq box30204_12_gram22_checked box30204_12_gram23_checked

private def box30204_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_12_gram20_right.bind (run row30204Orientation.signs 2 0x70657643))).map Grid.toRows)
private def box30204_12_gram24_run0 : Option (Grid 12) := box30204_12_gram24_run0Rows.map Grid.ofRows
private theorem box30204_12_gram24_run0_eq : (box30204_12_gram20_right.bind (run row30204Orientation.signs 2 0x70657643)) = box30204_12_gram24_run0 := by decide +kernel

private theorem box30204_12_gram24_run : box30204_12_gram20_right.bind (run row30204Orientation.signs 2 0x70657643) = box30204_12_gram24_run0 :=
  box30204_12_gram24_run0_eq

def box30204_12_gram24 : Tree 12 := .close 2 0x70657643
private theorem box30204_12_gram24_checked : box30204_12_gram24.checkToFrom row30204Orientation.signs (fun _ => false) box30204_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box30204_12_gram24_run (by decide +kernel)

def box30204_12_gram20 : Tree 12 := .split 13 0x80a2823080a2823082ba32a7a063a3726072a364536432647643 3 4 (106498211962903) box30204_12_gram21 box30204_12_gram24
theorem box30204_12_gram20_checked : box30204_12_gram20.checkToFrom row30204Orientation.signs (fun _ => false) box30204_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30204_12_gram20_run box30204_12_gram20_left_eq box30204_12_gram20_right_eq box30204_12_gram21_checked box30204_12_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
