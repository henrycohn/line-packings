module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box13.Bounds

/-! # Gram checks for row 30204 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30204_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_gram0_right.bind (run row30204Orientation.signs 21 0x80a2823032a7a36480a2823082ba32a74365a0636543a3726072a3643264764343656543436553646543))).map Grid.toRows)
private def box30204_13_gram28_run0 : Option (Grid 12) := box30204_13_gram28_run0Rows.map Grid.ofRows
private theorem box30204_13_gram28_run0_eq : (box30204_13_gram0_right.bind (run row30204Orientation.signs 21 0x80a2823032a7a36480a2823082ba32a74365a0636543a3726072a3643264764343656543436553646543)) = box30204_13_gram28_run0 := by decide +kernel

private theorem box30204_13_gram28_run : box30204_13_gram0_right.bind (run row30204Orientation.signs 21 0x80a2823032a7a36480a2823082ba32a74365a0636543a3726072a3643264764343656543436553646543) = box30204_13_gram28_run0 :=
  box30204_13_gram28_run0_eq

private def box30204_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram28_run0 0 0 3 4 (103549308514515) false).map Grid.toRows)
private def box30204_13_gram28_left : Option (Grid 12) := box30204_13_gram28_leftRows.map Grid.ofRows
private theorem box30204_13_gram28_left_eq : splitChild? row30204Orientation.signs box30204_13_gram28_run0 0 0 3 4 (103549308514515) false = box30204_13_gram28_left := by decide +kernel

private def box30204_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram28_run0 0 0 3 4 (103549308514515) true).map Grid.toRows)
private def box30204_13_gram28_right : Option (Grid 12) := box30204_13_gram28_rightRows.map Grid.ofRows
private theorem box30204_13_gram28_right_eq : splitChild? row30204Orientation.signs box30204_13_gram28_run0 0 0 3 4 (103549308514515) true = box30204_13_gram28_right := by decide +kernel

private def box30204_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_gram28_left.bind (run row30204Orientation.signs 13 0x3120429692a3215353a732a7a586a8949864a364326486438230))).map Grid.toRows)
private def box30204_13_gram29_run0 : Option (Grid 12) := box30204_13_gram29_run0Rows.map Grid.ofRows
private theorem box30204_13_gram29_run0_eq : (box30204_13_gram28_left.bind (run row30204Orientation.signs 13 0x3120429692a3215353a732a7a586a8949864a364326486438230)) = box30204_13_gram29_run0 := by decide +kernel

private theorem box30204_13_gram29_run : box30204_13_gram28_left.bind (run row30204Orientation.signs 13 0x3120429692a3215353a732a7a586a8949864a364326486438230) = box30204_13_gram29_run0 :=
  box30204_13_gram29_run0_eq

private def box30204_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram29_run0 0 0 3 4 (92005256416184) false).map Grid.toRows)
private def box30204_13_gram29_left : Option (Grid 12) := box30204_13_gram29_leftRows.map Grid.ofRows
private theorem box30204_13_gram29_left_eq : splitChild? row30204Orientation.signs box30204_13_gram29_run0 0 0 3 4 (92005256416184) false = box30204_13_gram29_left := by decide +kernel

private def box30204_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram29_run0 0 0 3 4 (92005256416184) true).map Grid.toRows)
private def box30204_13_gram29_right : Option (Grid 12) := box30204_13_gram29_rightRows.map Grid.ofRows
private theorem box30204_13_gram29_right_eq : splitChild? row30204Orientation.signs box30204_13_gram29_run0 0 0 3 4 (92005256416184) true = box30204_13_gram29_right := by decide +kernel

private def box30204_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_gram29_left.bind (run row30204Orientation.signs 32 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143b3915461312053a7a5862186619591a4a164816485436143546131202186619591a43264a1648164614331204286619591a43264a16495b361432143312082bab3a8b2a842866195ba94b69495b382a3a193546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a36482643264426386432143))).map Grid.toRows)
private def box30204_13_gram30_run0 : Option (Grid 12) := box30204_13_gram30_run0Rows.map Grid.ofRows
private theorem box30204_13_gram30_run0_eq : (box30204_13_gram29_left.bind (run row30204Orientation.signs 32 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143b3915461312053a7a5862186619591a4a164816485436143546131202186619591a43264a1648164614331204286619591a43264a16495b361432143312082bab3a8b2a842866195ba94b69495b382a3a193546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a36482643264426386432143)) = box30204_13_gram30_run0 := by decide +kernel

private def box30204_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_gram30_run0.bind (run row30204Orientation.signs 32 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143b3915461312053a7a5862186619591a4a164816485436143546131202186619591a43264a1648164614331204286619591a43264a16495b361432143312082ba))).map Grid.toRows)
private def box30204_13_gram30_run32 : Option (Grid 12) := box30204_13_gram30_run32Rows.map Grid.ofRows
private theorem box30204_13_gram30_run32_eq : (box30204_13_gram30_run0.bind (run row30204Orientation.signs 32 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143b3915461312053a7a5862186619591a4a164816485436143546131202186619591a43264a1648164614331204286619591a43264a16495b361432143312082ba)) = box30204_13_gram30_run32 := by decide +kernel

private def box30204_13_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_gram30_run32.bind (run row30204Orientation.signs 32 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143))).map Grid.toRows)
private def box30204_13_gram30_run64 : Option (Grid 12) := box30204_13_gram30_run64Rows.map Grid.ofRows
private theorem box30204_13_gram30_run64_eq : (box30204_13_gram30_run32.bind (run row30204Orientation.signs 32 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143)) = box30204_13_gram30_run64 := by decide +kernel

private def box30204_13_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_gram30_run64.bind (run row30204Orientation.signs 14 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143))).map Grid.toRows)
private def box30204_13_gram30_run96 : Option (Grid 12) := box30204_13_gram30_run96Rows.map Grid.ofRows
private theorem box30204_13_gram30_run96_eq : (box30204_13_gram30_run64.bind (run row30204Orientation.signs 14 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143)) = box30204_13_gram30_run96 := by decide +kernel

private theorem box30204_13_gram30_run : box30204_13_gram29_left.bind (run row30204Orientation.signs 110 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143b3915461312053a7a5862186619591a4a164816485436143546131202186619591a43264a1648164614331204286619591a43264a16495b361432143312082bab3a8b2a842866195ba94b69495b382a3a193546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a36482643264426386432143) = box30204_13_gram30_run96 :=
  run_from_eq row30204Orientation.signs 32 78 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143b3915461312053a7a5862186619591a4a164816485436143546131202186619591a43264a1648164614331204286619591a43264a16495b361432143312082bab3a8b2a842866195ba94b69495b382a3a193546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a36482643264426386432143 box30204_13_gram30_run0_eq (run_from_eq row30204Orientation.signs 32 46 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143b3915461312053a7a5862186619591a4a164816485436143546131202186619591a43264a1648164614331204286619591a43264a16495b361432143312082ba box30204_13_gram30_run32_eq (run_from_eq row30204Orientation.signs 32 14 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143 box30204_13_gram30_run64_eq (box30204_13_gram30_run96_eq)))

def box30204_13_gram30 : Tree 12 := .close 110 0x213031b932a6a29621b59265b16591a465949564a16495b3b1936143b391539154613120549621866195b16591a49564a164816495b365436143b3915461312053a75496a58621866195b16591a49564a164816495b3854365436143b3915461312053a7a5862186619591a4a164816485436143546131202186619591a43264a1648164614331204286619591a43264a16495b361432143312082bab3a8b2a842866195ba94b69495b382a3a193546365432143312082bab4a8b3a8b2a8ba98b49853a732a793a6a586a894b3949864a36482643264426386432143
private theorem box30204_13_gram30_checked : box30204_13_gram30.checkToFrom row30204Orientation.signs (fun _ => false) box30204_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box30204_13_gram30_run (by decide +kernel)

private def box30204_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_gram29_right.bind (run row30204Orientation.signs 21 0x53a6a596a39693b5b3956594956495b354636543b3a8ba9853a7a8949864a564a3649364536454638643))).map Grid.toRows)
private def box30204_13_gram31_run0 : Option (Grid 12) := box30204_13_gram31_run0Rows.map Grid.ofRows
private theorem box30204_13_gram31_run0_eq : (box30204_13_gram29_right.bind (run row30204Orientation.signs 21 0x53a6a596a39693b5b3956594956495b354636543b3a8ba9853a7a8949864a564a3649364536454638643)) = box30204_13_gram31_run0 := by decide +kernel

private theorem box30204_13_gram31_run : box30204_13_gram29_right.bind (run row30204Orientation.signs 21 0x53a6a596a39693b5b3956594956495b354636543b3a8ba9853a7a8949864a564a3649364536454638643) = box30204_13_gram31_run0 :=
  box30204_13_gram31_run0_eq

def box30204_13_gram31 : Tree 12 := .close 21 0x53a6a596a39693b5b3956594956495b354636543b3a8ba9853a7a8949864a564a3649364536454638643
private theorem box30204_13_gram31_checked : box30204_13_gram31.checkToFrom row30204Orientation.signs (fun _ => false) box30204_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box30204_13_gram31_run (by decide +kernel)

def box30204_13_gram29 : Tree 12 := .split 13 0x3120429692a3215353a732a7a586a8949864a364326486438230 3 4 (92005256416184) box30204_13_gram30 box30204_13_gram31
private theorem box30204_13_gram29_checked : box30204_13_gram29.checkToFrom row30204Orientation.signs (fun _ => false) box30204_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box30204_13_gram29_run box30204_13_gram29_left_eq box30204_13_gram29_right_eq box30204_13_gram30_checked box30204_13_gram31_checked

private def box30204_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_gram28_right.bind (run row30204Orientation.signs 2 0x70657643))).map Grid.toRows)
private def box30204_13_gram32_run0 : Option (Grid 12) := box30204_13_gram32_run0Rows.map Grid.ofRows
private theorem box30204_13_gram32_run0_eq : (box30204_13_gram28_right.bind (run row30204Orientation.signs 2 0x70657643)) = box30204_13_gram32_run0 := by decide +kernel

private theorem box30204_13_gram32_run : box30204_13_gram28_right.bind (run row30204Orientation.signs 2 0x70657643) = box30204_13_gram32_run0 :=
  box30204_13_gram32_run0_eq

def box30204_13_gram32 : Tree 12 := .close 2 0x70657643
private theorem box30204_13_gram32_checked : box30204_13_gram32.checkToFrom row30204Orientation.signs (fun _ => false) box30204_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box30204_13_gram32_run (by decide +kernel)

def box30204_13_gram28 : Tree 12 := .split 21 0x80a2823032a7a36480a2823082ba32a74365a0636543a3726072a3643264764343656543436553646543 3 4 (103549308514515) box30204_13_gram29 box30204_13_gram32
theorem box30204_13_gram28_checked : box30204_13_gram28.checkToFrom row30204Orientation.signs (fun _ => false) box30204_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30204_13_gram28_run box30204_13_gram28_left_eq box30204_13_gram28_right_eq box30204_13_gram29_checked box30204_13_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
