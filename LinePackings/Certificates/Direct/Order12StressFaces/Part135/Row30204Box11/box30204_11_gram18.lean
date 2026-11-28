module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box11.Bounds

/-! # Gram checks for row 30204 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30204_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_11_gram0_right.bind (run row30204Orientation.signs 3 0xa37253643264))).map Grid.toRows)
private def box30204_11_gram18_run0 : Option (Grid 12) := box30204_11_gram18_run0Rows.map Grid.ofRows
private theorem box30204_11_gram18_run0_eq : (box30204_11_gram0_right.bind (run row30204Orientation.signs 3 0xa37253643264)) = box30204_11_gram18_run0 := by decide +kernel

private theorem box30204_11_gram18_run : box30204_11_gram0_right.bind (run row30204Orientation.signs 3 0xa37253643264) = box30204_11_gram18_run0 :=
  box30204_11_gram18_run0_eq

private def box30204_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_11_gram18_run0 0 0 3 4 (107809157692088) false).map Grid.toRows)
private def box30204_11_gram18_left : Option (Grid 12) := box30204_11_gram18_leftRows.map Grid.ofRows
private theorem box30204_11_gram18_left_eq : splitChild? row30204Orientation.signs box30204_11_gram18_run0 0 0 3 4 (107809157692088) false = box30204_11_gram18_left := by decide +kernel

private def box30204_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_11_gram18_run0 0 0 3 4 (107809157692088) true).map Grid.toRows)
private def box30204_11_gram18_right : Option (Grid 12) := box30204_11_gram18_rightRows.map Grid.ofRows
private theorem box30204_11_gram18_right_eq : splitChild? row30204Orientation.signs box30204_11_gram18_run0 0 0 3 4 (107809157692088) true = box30204_11_gram18_right := by decide +kernel

private def box30204_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_11_gram18_left.bind (run row30204Orientation.signs 22 0x312082bab2a882a3823080a28230ba944263a0632153607282bab4a8b49832a7a8949864a364326486437643))).map Grid.toRows)
private def box30204_11_gram19_run0 : Option (Grid 12) := box30204_11_gram19_run0Rows.map Grid.ofRows
private theorem box30204_11_gram19_run0_eq : (box30204_11_gram18_left.bind (run row30204Orientation.signs 22 0x312082bab2a882a3823080a28230ba944263a0632153607282bab4a8b49832a7a8949864a364326486437643)) = box30204_11_gram19_run0 := by decide +kernel

private theorem box30204_11_gram19_run : box30204_11_gram18_left.bind (run row30204Orientation.signs 22 0x312082bab2a882a3823080a28230ba944263a0632153607282bab4a8b49832a7a8949864a364326486437643) = box30204_11_gram19_run0 :=
  box30204_11_gram19_run0_eq

private def box30204_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_11_gram19_run0 0 0 3 4 (94272324990816) false).map Grid.toRows)
private def box30204_11_gram19_left : Option (Grid 12) := box30204_11_gram19_leftRows.map Grid.ofRows
private theorem box30204_11_gram19_left_eq : splitChild? row30204Orientation.signs box30204_11_gram19_run0 0 0 3 4 (94272324990816) false = box30204_11_gram19_left := by decide +kernel

private def box30204_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_11_gram19_run0 0 0 3 4 (94272324990816) true).map Grid.toRows)
private def box30204_11_gram19_right : Option (Grid 12) := box30204_11_gram19_rightRows.map Grid.ofRows
private theorem box30204_11_gram19_right_eq : splitChild? row30204Orientation.signs box30204_11_gram19_run0 0 0 3 4 (94272324990816) true = box30204_11_gram19_right := by decide +kernel

private def box30204_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_11_gram19_left.bind (run row30204Orientation.signs 32 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164a1936143312042866195326495b361432143312082bab3a8b2a897a64286ba94b694326476a382a3546365432143312082bab4a8b2a8ba98b49853a732a793a6a5864286a894b3949864a364326486432143))).map Grid.toRows)
private def box30204_11_gram20_run0 : Option (Grid 12) := box30204_11_gram20_run0Rows.map Grid.ofRows
private theorem box30204_11_gram20_run0_eq : (box30204_11_gram19_left.bind (run row30204Orientation.signs 32 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164a1936143312042866195326495b361432143312082bab3a8b2a897a64286ba94b694326476a382a3546365432143312082bab4a8b2a8ba98b49853a732a793a6a5864286a894b3949864a364326486432143)) = box30204_11_gram20_run0 := by decide +kernel

private def box30204_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_11_gram20_run0.bind (run row30204Orientation.signs 32 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164a1936143312042866195326495b361432143))).map Grid.toRows)
private def box30204_11_gram20_run32 : Option (Grid 12) := box30204_11_gram20_run32Rows.map Grid.ofRows
private theorem box30204_11_gram20_run32_eq : (box30204_11_gram20_run0.bind (run row30204Orientation.signs 32 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164a1936143312042866195326495b361432143)) = box30204_11_gram20_run32 := by decide +kernel

private def box30204_11_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_11_gram20_run32.bind (run row30204Orientation.signs 31 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186))).map Grid.toRows)
private def box30204_11_gram20_run64 : Option (Grid 12) := box30204_11_gram20_run64Rows.map Grid.ofRows
private theorem box30204_11_gram20_run64_eq : (box30204_11_gram20_run32.bind (run row30204Orientation.signs 31 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186)) = box30204_11_gram20_run64 := by decide +kernel

private theorem box30204_11_gram20_run : box30204_11_gram19_left.bind (run row30204Orientation.signs 95 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164a1936143312042866195326495b361432143312082bab3a8b2a897a64286ba94b694326476a382a3546365432143312082bab4a8b2a8ba98b49853a732a793a6a5864286a894b3949864a364326486432143) = box30204_11_gram20_run64 :=
  run_from_eq row30204Orientation.signs 32 63 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164a1936143312042866195326495b361432143312082bab3a8b2a897a64286ba94b694326476a382a3546365432143312082bab4a8b2a8ba98b49853a732a793a6a5864286a894b3949864a364326486432143 box30204_11_gram20_run0_eq (run_from_eq row30204Orientation.signs 32 31 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164a1936143312042866195326495b361432143 box30204_11_gram20_run32_eq (box30204_11_gram20_run64_eq))

def box30204_11_gram20 : Tree 12 := .close 95 0x91b591656594956495b3b19361436591b3915391546131205397549621866195b16591a49564a164816495b361436591b39153915461312081b953972186619591a49564a164816495b36143b391546131202186619591a4a1648164614331202186619591a43264a1648164a1936143312042866195326495b361432143312082bab3a8b2a897a64286ba94b694326476a382a3546365432143312082bab4a8b2a8ba98b49853a732a793a6a5864286a894b3949864a364326486432143
private theorem box30204_11_gram20_checked : box30204_11_gram20.checkToFrom row30204Orientation.signs (fun _ => false) box30204_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box30204_11_gram20_run (by decide +kernel)

private def box30204_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_11_gram19_right.bind (run row30204Orientation.signs 30 0x53415431312032a65496a2962186619531959265956495b392a3654381436143312082bab3a8ba9853a7a8949864a564a36493645364326454638643))).map Grid.toRows)
private def box30204_11_gram21_run0 : Option (Grid 12) := box30204_11_gram21_run0Rows.map Grid.ofRows
private theorem box30204_11_gram21_run0_eq : (box30204_11_gram19_right.bind (run row30204Orientation.signs 30 0x53415431312032a65496a2962186619531959265956495b392a3654381436143312082bab3a8ba9853a7a8949864a564a36493645364326454638643)) = box30204_11_gram21_run0 := by decide +kernel

private theorem box30204_11_gram21_run : box30204_11_gram19_right.bind (run row30204Orientation.signs 30 0x53415431312032a65496a2962186619531959265956495b392a3654381436143312082bab3a8ba9853a7a8949864a564a36493645364326454638643) = box30204_11_gram21_run0 :=
  box30204_11_gram21_run0_eq

def box30204_11_gram21 : Tree 12 := .close 30 0x53415431312032a65496a2962186619531959265956495b392a3654381436143312082bab3a8ba9853a7a8949864a564a36493645364326454638643
private theorem box30204_11_gram21_checked : box30204_11_gram21.checkToFrom row30204Orientation.signs (fun _ => false) box30204_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box30204_11_gram21_run (by decide +kernel)

def box30204_11_gram19 : Tree 12 := .split 22 0x312082bab2a882a3823080a28230ba944263a0632153607282bab4a8b49832a7a8949864a364326486437643 3 4 (94272324990816) box30204_11_gram20 box30204_11_gram21
private theorem box30204_11_gram19_checked : box30204_11_gram19.checkToFrom row30204Orientation.signs (fun _ => false) box30204_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box30204_11_gram19_run box30204_11_gram19_left_eq box30204_11_gram19_right_eq box30204_11_gram20_checked box30204_11_gram21_checked

private def box30204_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_11_gram18_right.bind (run row30204Orientation.signs 2 0x70657643))).map Grid.toRows)
private def box30204_11_gram22_run0 : Option (Grid 12) := box30204_11_gram22_run0Rows.map Grid.ofRows
private theorem box30204_11_gram22_run0_eq : (box30204_11_gram18_right.bind (run row30204Orientation.signs 2 0x70657643)) = box30204_11_gram22_run0 := by decide +kernel

private theorem box30204_11_gram22_run : box30204_11_gram18_right.bind (run row30204Orientation.signs 2 0x70657643) = box30204_11_gram22_run0 :=
  box30204_11_gram22_run0_eq

def box30204_11_gram22 : Tree 12 := .close 2 0x70657643
private theorem box30204_11_gram22_checked : box30204_11_gram22.checkToFrom row30204Orientation.signs (fun _ => false) box30204_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box30204_11_gram22_run (by decide +kernel)

def box30204_11_gram18 : Tree 12 := .split 3 0xa37253643264 3 4 (107809157692088) box30204_11_gram19 box30204_11_gram22
theorem box30204_11_gram18_checked : box30204_11_gram18.checkToFrom row30204Orientation.signs (fun _ => false) box30204_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30204_11_gram18_run box30204_11_gram18_left_eq box30204_11_gram18_right_eq box30204_11_gram19_checked box30204_11_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
