module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_22_gram946_run : box12112_22_gram562_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram562_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram562_right

private def box12112_22_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram562_right 0 0 2 8 (-116766183236669) false).map Grid.toRows)
private def box12112_22_gram946_left : Option (Grid 12) := box12112_22_gram946_leftRows.map Grid.ofRows
private theorem box12112_22_gram946_left_eq : splitChild? row12112Orientation.signs box12112_22_gram562_right 0 0 2 8 (-116766183236669) false = box12112_22_gram946_left := by decide +kernel

private def box12112_22_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram562_right 0 0 2 8 (-116766183236669) true).map Grid.toRows)
private def box12112_22_gram946_right : Option (Grid 12) := box12112_22_gram946_rightRows.map Grid.ofRows
private theorem box12112_22_gram946_right_eq : splitChild? row12112Orientation.signs box12112_22_gram562_right 0 0 2 8 (-116766183236669) true = box12112_22_gram946_right := by decide +kernel

private theorem box12112_22_gram947_run : box12112_22_gram946_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram946_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram946_left

private def box12112_22_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram946_left 0 0 2 3 (77790740132943) false).map Grid.toRows)
private def box12112_22_gram947_left : Option (Grid 12) := box12112_22_gram947_leftRows.map Grid.ofRows
private theorem box12112_22_gram947_left_eq : splitChild? row12112Orientation.signs box12112_22_gram946_left 0 0 2 3 (77790740132943) false = box12112_22_gram947_left := by decide +kernel

private def box12112_22_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram946_left 0 0 2 3 (77790740132943) true).map Grid.toRows)
private def box12112_22_gram947_right : Option (Grid 12) := box12112_22_gram947_rightRows.map Grid.ofRows
private theorem box12112_22_gram947_right_eq : splitChild? row12112Orientation.signs box12112_22_gram946_left 0 0 2 3 (77790740132943) true = box12112_22_gram947_right := by decide +kernel

private theorem box12112_22_gram948_run : box12112_22_gram947_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram947_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram947_left

private def box12112_22_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram947_left 0 0 3 6 (160633008587680) false).map Grid.toRows)
private def box12112_22_gram948_left : Option (Grid 12) := box12112_22_gram948_leftRows.map Grid.ofRows
private theorem box12112_22_gram948_left_eq : splitChild? row12112Orientation.signs box12112_22_gram947_left 0 0 3 6 (160633008587680) false = box12112_22_gram948_left := by decide +kernel

private def box12112_22_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram947_left 0 0 3 6 (160633008587680) true).map Grid.toRows)
private def box12112_22_gram948_right : Option (Grid 12) := box12112_22_gram948_rightRows.map Grid.ofRows
private theorem box12112_22_gram948_right_eq : splitChild? row12112Orientation.signs box12112_22_gram947_left 0 0 3 6 (160633008587680) true = box12112_22_gram948_right := by decide +kernel

private def box12112_22_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram948_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263))).map Grid.toRows)
private def box12112_22_gram949_run0 : Option (Grid 12) := box12112_22_gram949_run0Rows.map Grid.ofRows
private theorem box12112_22_gram949_run0_eq : (box12112_22_gram948_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263)) = box12112_22_gram949_run0 := by decide +kernel

private def box12112_22_gram949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram949_run0.bind (run row12112Orientation.signs 17 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_22_gram949_run32 : Option (Grid 12) := box12112_22_gram949_run32Rows.map Grid.ofRows
private theorem box12112_22_gram949_run32_eq : (box12112_22_gram949_run0.bind (run row12112Orientation.signs 17 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873)) = box12112_22_gram949_run32 := by decide +kernel

private theorem box12112_22_gram949_run : box12112_22_gram948_left.bind (run row12112Orientation.signs 49 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263) = box12112_22_gram949_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263 box12112_22_gram949_run0_eq (box12112_22_gram949_run32_eq)

private def box12112_22_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram949_run32 0 0 2 8 (-162401289652455) false).map Grid.toRows)
private def box12112_22_gram949_left : Option (Grid 12) := box12112_22_gram949_leftRows.map Grid.ofRows
private theorem box12112_22_gram949_left_eq : splitChild? row12112Orientation.signs box12112_22_gram949_run32 0 0 2 8 (-162401289652455) false = box12112_22_gram949_left := by decide +kernel

private def box12112_22_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram949_run32 0 0 2 8 (-162401289652455) true).map Grid.toRows)
private def box12112_22_gram949_right : Option (Grid 12) := box12112_22_gram949_rightRows.map Grid.ofRows
private theorem box12112_22_gram949_right_eq : splitChild? row12112Orientation.signs box12112_22_gram949_run32 0 0 2 8 (-162401289652455) true = box12112_22_gram949_right := by decide +kernel

private def box12112_22_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram949_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280))).map Grid.toRows)
private def box12112_22_gram950_run0 : Option (Grid 12) := box12112_22_gram950_run0Rows.map Grid.ofRows
private theorem box12112_22_gram950_run0_eq : (box12112_22_gram949_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280)) = box12112_22_gram950_run0 := by decide +kernel

private theorem box12112_22_gram950_run : box12112_22_gram949_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280) = box12112_22_gram950_run0 :=
  box12112_22_gram950_run0_eq

def box12112_22_gram950 : Tree 12 := .close 6 0x803232b6b387b873b3623280
private theorem box12112_22_gram950_checked : box12112_22_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram949_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram950_run (by decide +kernel)

private def box12112_22_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram949_right.bind (run row12112Orientation.signs 7 0x32b6b263b38732b6b8736582b362))).map Grid.toRows)
private def box12112_22_gram951_run0 : Option (Grid 12) := box12112_22_gram951_run0Rows.map Grid.ofRows
private theorem box12112_22_gram951_run0_eq : (box12112_22_gram949_right.bind (run row12112Orientation.signs 7 0x32b6b263b38732b6b8736582b362)) = box12112_22_gram951_run0 := by decide +kernel

private theorem box12112_22_gram951_run : box12112_22_gram949_right.bind (run row12112Orientation.signs 7 0x32b6b263b38732b6b8736582b362) = box12112_22_gram951_run0 :=
  box12112_22_gram951_run0_eq

private def box12112_22_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram951_run0 0 0 3 6 (136931314847400) false).map Grid.toRows)
private def box12112_22_gram951_left : Option (Grid 12) := box12112_22_gram951_leftRows.map Grid.ofRows
private theorem box12112_22_gram951_left_eq : splitChild? row12112Orientation.signs box12112_22_gram951_run0 0 0 3 6 (136931314847400) false = box12112_22_gram951_left := by decide +kernel

private def box12112_22_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram951_run0 0 0 3 6 (136931314847400) true).map Grid.toRows)
private def box12112_22_gram951_right : Option (Grid 12) := box12112_22_gram951_rightRows.map Grid.ofRows
private theorem box12112_22_gram951_right_eq : splitChild? row12112Orientation.signs box12112_22_gram951_run0 0 0 3 6 (136931314847400) true = box12112_22_gram951_right := by decide +kernel

private def box12112_22_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram951_left.bind (run row12112Orientation.signs 32 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b36251868673b2638163b36276326532613221305120b38732b67285b8737563b2637263b0635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b3877683b873b263b3626130))).map Grid.toRows)
private def box12112_22_gram952_run0 : Option (Grid 12) := box12112_22_gram952_run0Rows.map Grid.ofRows
private theorem box12112_22_gram952_run0_eq : (box12112_22_gram951_left.bind (run row12112Orientation.signs 32 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b36251868673b2638163b36276326532613221305120b38732b67285b8737563b2637263b0635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b3877683b873b263b3626130)) = box12112_22_gram952_run0 := by decide +kernel

private def box12112_22_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram952_run0.bind (run row12112Orientation.signs 30 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b36251868673b2638163b3627632))).map Grid.toRows)
private def box12112_22_gram952_run32 : Option (Grid 12) := box12112_22_gram952_run32Rows.map Grid.ofRows
private theorem box12112_22_gram952_run32_eq : (box12112_22_gram952_run0.bind (run row12112Orientation.signs 30 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b36251868673b2638163b3627632)) = box12112_22_gram952_run32 := by decide +kernel

private theorem box12112_22_gram952_run : box12112_22_gram951_left.bind (run row12112Orientation.signs 62 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b36251868673b2638163b36276326532613221305120b38732b67285b8737563b2637263b0635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b3877683b873b263b3626130) = box12112_22_gram952_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b36251868673b2638163b36276326532613221305120b38732b67285b8737563b2637263b0635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b3877683b873b263b3626130 box12112_22_gram952_run0_eq (box12112_22_gram952_run32_eq)

private def box12112_22_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram952_run32 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram952_left : Option (Grid 12) := box12112_22_gram952_leftRows.map Grid.ofRows
private theorem box12112_22_gram952_left_eq : splitChild? row12112Orientation.signs box12112_22_gram952_run32 0 0 2 8 (-139583736444562) false = box12112_22_gram952_left := by decide +kernel

private def box12112_22_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram952_run32 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram952_right : Option (Grid 12) := box12112_22_gram952_rightRows.map Grid.ofRows
private theorem box12112_22_gram952_right_eq : splitChild? row12112Orientation.signs box12112_22_gram952_run32 0 0 2 8 (-139583736444562) true = box12112_22_gram952_right := by decide +kernel

private def box12112_22_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram952_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b53240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b8737563b263b3729172b3628152b532653281325132b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603253b832b69286728576b3b8737563b263b362b5326532))).map Grid.toRows)
private def box12112_22_gram953_run0 : Option (Grid 12) := box12112_22_gram953_run0Rows.map Grid.ofRows
private theorem box12112_22_gram953_run0_eq : (box12112_22_gram952_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b53240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b8737563b263b3729172b3628152b532653281325132b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603253b832b69286728576b3b8737563b263b362b5326532)) = box12112_22_gram953_run0 := by decide +kernel

private def box12112_22_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram953_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b53240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b8737563b263b3729172b3628152b532))).map Grid.toRows)
private def box12112_22_gram953_run32 : Option (Grid 12) := box12112_22_gram953_run32Rows.map Grid.ofRows
private theorem box12112_22_gram953_run32_eq : (box12112_22_gram953_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b53240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b8737563b263b3729172b3628152b532)) = box12112_22_gram953_run32 := by decide +kernel

private def box12112_22_gram953_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram953_run32.bind (run row12112Orientation.signs 27 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b5324031))).map Grid.toRows)
private def box12112_22_gram953_run64 : Option (Grid 12) := box12112_22_gram953_run64Rows.map Grid.ofRows
private theorem box12112_22_gram953_run64_eq : (box12112_22_gram953_run32.bind (run row12112Orientation.signs 27 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b5324031)) = box12112_22_gram953_run64 := by decide +kernel

private theorem box12112_22_gram953_run : box12112_22_gram952_left.bind (run row12112Orientation.signs 91 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b53240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b8737563b263b3729172b3628152b532653281325132b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603253b832b69286728576b3b8737563b263b362b5326532) = box12112_22_gram953_run64 :=
  run_from_eq row12112Orientation.signs 32 59 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b53240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b8737563b263b3729172b3628152b532653281325132b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603253b832b69286728576b3b8737563b263b362b5326532 box12112_22_gram953_run0_eq (run_from_eq row12112Orientation.signs 32 27 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b53240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b8737563b263b3729172b3628152b532 box12112_22_gram953_run32_eq (box12112_22_gram953_run64_eq))

def box12112_22_gram953 : Tree 12 := .close 91 0xb1a4a194b1729172a152b432b132513243212130421053b8a2b832b6a8b542a5728572b3b5837183b873b263b372b3628152b53240317521213053b8a2b832b6a8b5728572b3b583b873b263b372b362b532513243917521213053b893b632b6728572b37183b8737563b263b3729172b3628152b532653281325132b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603253b832b69286728576b3b8737563b263b362b5326532
private theorem box12112_22_gram953_checked : box12112_22_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram952_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram953_run (by decide +kernel)

private def box12112_22_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram952_right.bind (run row12112Orientation.signs 8 0x32b6b273b36232b6b263b372728572b3))).map Grid.toRows)
private def box12112_22_gram954_run0 : Option (Grid 12) := box12112_22_gram954_run0Rows.map Grid.ofRows
private theorem box12112_22_gram954_run0_eq : (box12112_22_gram952_right.bind (run row12112Orientation.signs 8 0x32b6b273b36232b6b263b372728572b3)) = box12112_22_gram954_run0 := by decide +kernel

private theorem box12112_22_gram954_run : box12112_22_gram952_right.bind (run row12112Orientation.signs 8 0x32b6b273b36232b6b263b372728572b3) = box12112_22_gram954_run0 :=
  box12112_22_gram954_run0_eq

def box12112_22_gram954 : Tree 12 := .close 8 0x32b6b273b36232b6b263b372728572b3
private theorem box12112_22_gram954_checked : box12112_22_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram952_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram954_run (by decide +kernel)

def box12112_22_gram952 : Tree 12 := .split 62 0xb38732b676b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b36251868673b2638163b36276326532613221305120b38732b67285b8737563b2637263b0635063b36265326032b38732b6b873b263b362b38732b6b873b263b362b3877683b873b263b3626130 2 8 (-139583736444562) box12112_22_gram953 box12112_22_gram954
private theorem box12112_22_gram952_checked : box12112_22_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram951_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram952_run box12112_22_gram952_left_eq box12112_22_gram952_right_eq box12112_22_gram953_checked box12112_22_gram954_checked

private def box12112_22_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram951_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_22_gram955_run0 : Option (Grid 12) := box12112_22_gram955_run0Rows.map Grid.ofRows
private theorem box12112_22_gram955_run0_eq : (box12112_22_gram951_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_22_gram955_run0 := by decide +kernel

private theorem box12112_22_gram955_run : box12112_22_gram951_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_22_gram955_run0 :=
  box12112_22_gram955_run0_eq

def box12112_22_gram955 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_22_gram955_checked : box12112_22_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram951_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram955_run (by decide +kernel)

def box12112_22_gram951 : Tree 12 := .split 7 0x32b6b263b38732b6b8736582b362 3 6 (136931314847400) box12112_22_gram952 box12112_22_gram955
private theorem box12112_22_gram951_checked : box12112_22_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram949_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram951_run box12112_22_gram951_left_eq box12112_22_gram951_right_eq box12112_22_gram952_checked box12112_22_gram955_checked

def box12112_22_gram949 : Tree 12 := .split 49 0xb387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b263 2 8 (-162401289652455) box12112_22_gram950 box12112_22_gram951
private theorem box12112_22_gram949_checked : box12112_22_gram949.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram948_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram949_run box12112_22_gram949_left_eq box12112_22_gram949_right_eq box12112_22_gram950_checked box12112_22_gram951_checked

private def box12112_22_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram948_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_22_gram956_run0 : Option (Grid 12) := box12112_22_gram956_run0Rows.map Grid.ofRows
private theorem box12112_22_gram956_run0_eq : (box12112_22_gram948_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_22_gram956_run0 := by decide +kernel

private theorem box12112_22_gram956_run : box12112_22_gram948_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_22_gram956_run0 :=
  box12112_22_gram956_run0_eq

def box12112_22_gram956 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_22_gram956_checked : box12112_22_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram948_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram956_run (by decide +kernel)

def box12112_22_gram948 : Tree 12 := .split 0 0x0 3 6 (160633008587680) box12112_22_gram949 box12112_22_gram956
private theorem box12112_22_gram948_checked : box12112_22_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram947_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram948_run box12112_22_gram948_left_eq box12112_22_gram948_right_eq box12112_22_gram949_checked box12112_22_gram956_checked

private def box12112_22_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram947_right.bind (run row12112Orientation.signs 14 0x82313210728365828632813221303210213061203210425382312130))).map Grid.toRows)
private def box12112_22_gram957_run0 : Option (Grid 12) := box12112_22_gram957_run0Rows.map Grid.ofRows
private theorem box12112_22_gram957_run0_eq : (box12112_22_gram947_right.bind (run row12112Orientation.signs 14 0x82313210728365828632813221303210213061203210425382312130)) = box12112_22_gram957_run0 := by decide +kernel

private theorem box12112_22_gram957_run : box12112_22_gram947_right.bind (run row12112Orientation.signs 14 0x82313210728365828632813221303210213061203210425382312130) = box12112_22_gram957_run0 :=
  box12112_22_gram957_run0_eq

private def box12112_22_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram957_run0 0 0 3 6 (160633008587680) false).map Grid.toRows)
private def box12112_22_gram957_left : Option (Grid 12) := box12112_22_gram957_leftRows.map Grid.ofRows
private theorem box12112_22_gram957_left_eq : splitChild? row12112Orientation.signs box12112_22_gram957_run0 0 0 3 6 (160633008587680) false = box12112_22_gram957_left := by decide +kernel

private def box12112_22_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram957_run0 0 0 3 6 (160633008587680) true).map Grid.toRows)
private def box12112_22_gram957_right : Option (Grid 12) := box12112_22_gram957_rightRows.map Grid.ofRows
private theorem box12112_22_gram957_right_eq : splitChild? row12112Orientation.signs box12112_22_gram957_run0 0 0 3 6 (160633008587680) true = box12112_22_gram957_right := by decide +kernel

private def box12112_22_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram957_left.bind (run row12112Orientation.signs 2 0xb2639271))).map Grid.toRows)
private def box12112_22_gram958_run0 : Option (Grid 12) := box12112_22_gram958_run0Rows.map Grid.ofRows
private theorem box12112_22_gram958_run0_eq : (box12112_22_gram957_left.bind (run row12112Orientation.signs 2 0xb2639271)) = box12112_22_gram958_run0 := by decide +kernel

private theorem box12112_22_gram958_run : box12112_22_gram957_left.bind (run row12112Orientation.signs 2 0xb2639271) = box12112_22_gram958_run0 :=
  box12112_22_gram958_run0_eq

private def box12112_22_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram958_run0 0 0 3 6 (136931314847400) false).map Grid.toRows)
private def box12112_22_gram958_left : Option (Grid 12) := box12112_22_gram958_leftRows.map Grid.ofRows
private theorem box12112_22_gram958_left_eq : splitChild? row12112Orientation.signs box12112_22_gram958_run0 0 0 3 6 (136931314847400) false = box12112_22_gram958_left := by decide +kernel

private def box12112_22_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram958_run0 0 0 3 6 (136931314847400) true).map Grid.toRows)
private def box12112_22_gram958_right : Option (Grid 12) := box12112_22_gram958_rightRows.map Grid.ofRows
private theorem box12112_22_gram958_right_eq : splitChild? row12112Orientation.signs box12112_22_gram958_run0 0 0 3 6 (136931314847400) true = box12112_22_gram958_right := by decide +kernel

private def box12112_22_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram958_left.bind (run row12112Orientation.signs 12 0x8673762172857563b1207683b06391625162653261326032))).map Grid.toRows)
private def box12112_22_gram959_run0 : Option (Grid 12) := box12112_22_gram959_run0Rows.map Grid.ofRows
private theorem box12112_22_gram959_run0_eq : (box12112_22_gram958_left.bind (run row12112Orientation.signs 12 0x8673762172857563b1207683b06391625162653261326032)) = box12112_22_gram959_run0 := by decide +kernel

private theorem box12112_22_gram959_run : box12112_22_gram958_left.bind (run row12112Orientation.signs 12 0x8673762172857563b1207683b06391625162653261326032) = box12112_22_gram959_run0 :=
  box12112_22_gram959_run0_eq

private def box12112_22_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram959_run0 0 0 2 8 (-134062548101483) false).map Grid.toRows)
private def box12112_22_gram959_left : Option (Grid 12) := box12112_22_gram959_leftRows.map Grid.ofRows
private theorem box12112_22_gram959_left_eq : splitChild? row12112Orientation.signs box12112_22_gram959_run0 0 0 2 8 (-134062548101483) false = box12112_22_gram959_left := by decide +kernel

private def box12112_22_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram959_run0 0 0 2 8 (-134062548101483) true).map Grid.toRows)
private def box12112_22_gram959_right : Option (Grid 12) := box12112_22_gram959_rightRows.map Grid.ofRows
private theorem box12112_22_gram959_right_eq : splitChild? row12112Orientation.signs box12112_22_gram959_run0 0 0 2 8 (-134062548101483) true = box12112_22_gram959_right := by decide +kernel

private def box12112_22_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram959_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram960_run0 : Option (Grid 12) := box12112_22_gram960_run0Rows.map Grid.ofRows
private theorem box12112_22_gram960_run0_eq : (box12112_22_gram959_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram960_run0 := by decide +kernel

private theorem box12112_22_gram960_run : box12112_22_gram959_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram960_run0 :=
  box12112_22_gram960_run0_eq

def box12112_22_gram960 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram960_checked : box12112_22_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram959_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram960_run (by decide +kernel)

private def box12112_22_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram959_right.bind (run row12112Orientation.signs 20 0xb263b3624031b3877285b873b263b36243917521936251329271b38751867285b873b2636582b362))).map Grid.toRows)
private def box12112_22_gram961_run0 : Option (Grid 12) := box12112_22_gram961_run0Rows.map Grid.ofRows
private theorem box12112_22_gram961_run0_eq : (box12112_22_gram959_right.bind (run row12112Orientation.signs 20 0xb263b3624031b3877285b873b263b36243917521936251329271b38751867285b873b2636582b362)) = box12112_22_gram961_run0 := by decide +kernel

private theorem box12112_22_gram961_run : box12112_22_gram959_right.bind (run row12112Orientation.signs 20 0xb263b3624031b3877285b873b263b36243917521936251329271b38751867285b873b2636582b362) = box12112_22_gram961_run0 :=
  box12112_22_gram961_run0_eq

private def box12112_22_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram961_run0 0 0 2 3 (92042503969645) false).map Grid.toRows)
private def box12112_22_gram961_left : Option (Grid 12) := box12112_22_gram961_leftRows.map Grid.ofRows
private theorem box12112_22_gram961_left_eq : splitChild? row12112Orientation.signs box12112_22_gram961_run0 0 0 2 3 (92042503969645) false = box12112_22_gram961_left := by decide +kernel

private def box12112_22_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram961_run0 0 0 2 3 (92042503969645) true).map Grid.toRows)
private def box12112_22_gram961_right : Option (Grid 12) := box12112_22_gram961_rightRows.map Grid.ofRows
private theorem box12112_22_gram961_right_eq : splitChild? row12112Orientation.signs box12112_22_gram961_run0 0 0 2 3 (92042503969645) true = box12112_22_gram961_right := by decide +kernel

private def box12112_22_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram961_left.bind (run row12112Orientation.signs 32 0xb241b4214296b172b132645154ba72b3b263b582b372b362b43243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b3629162613251322130))).map Grid.toRows)
private def box12112_22_gram962_run0 : Option (Grid 12) := box12112_22_gram962_run0Rows.map Grid.ofRows
private theorem box12112_22_gram962_run0_eq : (box12112_22_gram961_left.bind (run row12112Orientation.signs 32 0xb241b4214296b172b132645154ba72b3b263b582b372b362b43243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b3629162613251322130)) = box12112_22_gram962_run0 := by decide +kernel

private def box12112_22_gram962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram962_run0.bind (run row12112Orientation.signs 5 0xb241b4214296b172b132))).map Grid.toRows)
private def box12112_22_gram962_run32 : Option (Grid 12) := box12112_22_gram962_run32Rows.map Grid.ofRows
private theorem box12112_22_gram962_run32_eq : (box12112_22_gram962_run0.bind (run row12112Orientation.signs 5 0xb241b4214296b172b132)) = box12112_22_gram962_run32 := by decide +kernel

private theorem box12112_22_gram962_run : box12112_22_gram961_left.bind (run row12112Orientation.signs 37 0xb241b4214296b172b132645154ba72b3b263b582b372b362b43243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b3629162613251322130) = box12112_22_gram962_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb241b4214296b172b132645154ba72b3b263b582b372b362b43243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b3629162613251322130 box12112_22_gram962_run0_eq (box12112_22_gram962_run32_eq)

def box12112_22_gram962 : Tree 12 := .close 37 0xb241b4214296b172b132645154ba72b3b263b582b372b362b43243214230421072b3b873b263b372b36240314321b263b372b3624391652142107283b263b372b3629162613251322130
private theorem box12112_22_gram962_checked : box12112_22_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram961_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram962_run (by decide +kernel)

private def box12112_22_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram961_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram963_run0 : Option (Grid 12) := box12112_22_gram963_run0Rows.map Grid.ofRows
private theorem box12112_22_gram963_run0_eq : (box12112_22_gram961_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram963_run0 := by decide +kernel

private theorem box12112_22_gram963_run : box12112_22_gram961_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram963_run0 :=
  box12112_22_gram963_run0_eq

def box12112_22_gram963 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram963_checked : box12112_22_gram963.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram961_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram963_run (by decide +kernel)

def box12112_22_gram961 : Tree 12 := .split 20 0xb263b3624031b3877285b873b263b36243917521936251329271b38751867285b873b2636582b362 2 3 (92042503969645) box12112_22_gram962 box12112_22_gram963
private theorem box12112_22_gram961_checked : box12112_22_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram959_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram961_run box12112_22_gram961_left_eq box12112_22_gram961_right_eq box12112_22_gram962_checked box12112_22_gram963_checked

def box12112_22_gram959 : Tree 12 := .split 12 0x8673762172857563b1207683b06391625162653261326032 2 8 (-134062548101483) box12112_22_gram960 box12112_22_gram961
private theorem box12112_22_gram959_checked : box12112_22_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram958_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram959_run box12112_22_gram959_left_eq box12112_22_gram959_right_eq box12112_22_gram960_checked box12112_22_gram961_checked

private def box12112_22_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram958_right.bind (run row12112Orientation.signs 30 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b2637621b387b386728575937683b8738673b362936265326132))).map Grid.toRows)
private def box12112_22_gram964_run0 : Option (Grid 12) := box12112_22_gram964_run0Rows.map Grid.ofRows
private theorem box12112_22_gram964_run0_eq : (box12112_22_gram958_right.bind (run row12112Orientation.signs 30 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b2637621b387b386728575937683b8738673b362936265326132)) = box12112_22_gram964_run0 := by decide +kernel

private theorem box12112_22_gram964_run : box12112_22_gram958_right.bind (run row12112Orientation.signs 30 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b2637621b387b386728575937683b8738673b362936265326132) = box12112_22_gram964_run0 :=
  box12112_22_gram964_run0_eq

def box12112_22_gram964 : Tree 12 := .close 30 0x803232b6b387b873b362b387b286b8738673b3627621b387b2867285b87386737563b2637621b387b386728575937683b8738673b362936265326132
private theorem box12112_22_gram964_checked : box12112_22_gram964.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram958_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram964_run (by decide +kernel)

def box12112_22_gram958 : Tree 12 := .split 2 0xb2639271 3 6 (136931314847400) box12112_22_gram959 box12112_22_gram964
private theorem box12112_22_gram958_checked : box12112_22_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram957_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram958_run box12112_22_gram958_left_eq box12112_22_gram958_right_eq box12112_22_gram959_checked box12112_22_gram964_checked

private def box12112_22_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram957_right.bind (run row12112Orientation.signs 1 0x6283))).map Grid.toRows)
private def box12112_22_gram965_run0 : Option (Grid 12) := box12112_22_gram965_run0Rows.map Grid.ofRows
private theorem box12112_22_gram965_run0_eq : (box12112_22_gram957_right.bind (run row12112Orientation.signs 1 0x6283)) = box12112_22_gram965_run0 := by decide +kernel

private theorem box12112_22_gram965_run : box12112_22_gram957_right.bind (run row12112Orientation.signs 1 0x6283) = box12112_22_gram965_run0 :=
  box12112_22_gram965_run0_eq

def box12112_22_gram965 : Tree 12 := .close 1 0x6283
private theorem box12112_22_gram965_checked : box12112_22_gram965.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram957_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram965_run (by decide +kernel)

def box12112_22_gram957 : Tree 12 := .split 14 0x82313210728365828632813221303210213061203210425382312130 3 6 (160633008587680) box12112_22_gram958 box12112_22_gram965
private theorem box12112_22_gram957_checked : box12112_22_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram947_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram957_run box12112_22_gram957_left_eq box12112_22_gram957_right_eq box12112_22_gram958_checked box12112_22_gram965_checked

def box12112_22_gram947 : Tree 12 := .split 0 0x0 2 3 (77790740132943) box12112_22_gram948 box12112_22_gram957
private theorem box12112_22_gram947_checked : box12112_22_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram946_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram947_run box12112_22_gram947_left_eq box12112_22_gram947_right_eq box12112_22_gram948_checked box12112_22_gram957_checked

private theorem box12112_22_gram966_run : box12112_22_gram946_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram946_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram946_right

private def box12112_22_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram946_right 0 0 2 3 (89728930153821) false).map Grid.toRows)
private def box12112_22_gram966_left : Option (Grid 12) := box12112_22_gram966_leftRows.map Grid.ofRows
private theorem box12112_22_gram966_left_eq : splitChild? row12112Orientation.signs box12112_22_gram946_right 0 0 2 3 (89728930153821) false = box12112_22_gram966_left := by decide +kernel

private def box12112_22_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram946_right 0 0 2 3 (89728930153821) true).map Grid.toRows)
private def box12112_22_gram966_right : Option (Grid 12) := box12112_22_gram966_rightRows.map Grid.ofRows
private theorem box12112_22_gram966_right_eq : splitChild? row12112Orientation.signs box12112_22_gram946_right 0 0 2 3 (89728930153821) true = box12112_22_gram966_right := by decide +kernel

private def box12112_22_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram966_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_22_gram967_run0 : Option (Grid 12) := box12112_22_gram967_run0Rows.map Grid.ofRows
private theorem box12112_22_gram967_run0_eq : (box12112_22_gram966_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_22_gram967_run0 := by decide +kernel

private theorem box12112_22_gram967_run : box12112_22_gram966_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_22_gram967_run0 :=
  box12112_22_gram967_run0_eq

private def box12112_22_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram967_run0 0 0 3 6 (160633008587680) false).map Grid.toRows)
private def box12112_22_gram967_left : Option (Grid 12) := box12112_22_gram967_leftRows.map Grid.ofRows
private theorem box12112_22_gram967_left_eq : splitChild? row12112Orientation.signs box12112_22_gram967_run0 0 0 3 6 (160633008587680) false = box12112_22_gram967_left := by decide +kernel

private def box12112_22_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram967_run0 0 0 3 6 (160633008587680) true).map Grid.toRows)
private def box12112_22_gram967_right : Option (Grid 12) := box12112_22_gram967_rightRows.map Grid.ofRows
private theorem box12112_22_gram967_right_eq : splitChild? row12112Orientation.signs box12112_22_gram967_run0 0 0 3 6 (160633008587680) true = box12112_22_gram967_right := by decide +kernel

private def box12112_22_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram967_left.bind (run row12112Orientation.signs 28 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b2636130))).map Grid.toRows)
private def box12112_22_gram968_run0 : Option (Grid 12) := box12112_22_gram968_run0Rows.map Grid.ofRows
private theorem box12112_22_gram968_run0_eq : (box12112_22_gram967_left.bind (run row12112Orientation.signs 28 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b2636130)) = box12112_22_gram968_run0 := by decide +kernel

private theorem box12112_22_gram968_run : box12112_22_gram967_left.bind (run row12112Orientation.signs 28 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b2636130) = box12112_22_gram968_run0 :=
  box12112_22_gram968_run0_eq

private def box12112_22_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram968_run0 0 0 2 8 (-71131076820884) false).map Grid.toRows)
private def box12112_22_gram968_left : Option (Grid 12) := box12112_22_gram968_leftRows.map Grid.ofRows
private theorem box12112_22_gram968_left_eq : splitChild? row12112Orientation.signs box12112_22_gram968_run0 0 0 2 8 (-71131076820884) false = box12112_22_gram968_left := by decide +kernel

private def box12112_22_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram968_run0 0 0 2 8 (-71131076820884) true).map Grid.toRows)
private def box12112_22_gram968_right : Option (Grid 12) := box12112_22_gram968_rightRows.map Grid.ofRows
private theorem box12112_22_gram968_right_eq : splitChild? row12112Orientation.signs box12112_22_gram968_run0 0 0 2 8 (-71131076820884) true = box12112_22_gram968_right := by decide +kernel

private def box12112_22_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram968_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_22_gram969_run0 : Option (Grid 12) := box12112_22_gram969_run0Rows.map Grid.ofRows
private theorem box12112_22_gram969_run0_eq : (box12112_22_gram968_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_22_gram969_run0 := by decide +kernel

private theorem box12112_22_gram969_run : box12112_22_gram968_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_22_gram969_run0 :=
  box12112_22_gram969_run0_eq

private def box12112_22_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram969_run0 0 0 2 3 (57612450279459) false).map Grid.toRows)
private def box12112_22_gram969_left : Option (Grid 12) := box12112_22_gram969_leftRows.map Grid.ofRows
private theorem box12112_22_gram969_left_eq : splitChild? row12112Orientation.signs box12112_22_gram969_run0 0 0 2 3 (57612450279459) false = box12112_22_gram969_left := by decide +kernel

private def box12112_22_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram969_run0 0 0 2 3 (57612450279459) true).map Grid.toRows)
private def box12112_22_gram969_right : Option (Grid 12) := box12112_22_gram969_rightRows.map Grid.ofRows
private theorem box12112_22_gram969_right_eq : splitChild? row12112Orientation.signs box12112_22_gram969_run0 0 0 2 3 (57612450279459) true = box12112_22_gram969_right := by decide +kernel

private def box12112_22_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram969_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362))).map Grid.toRows)
private def box12112_22_gram970_run0 : Option (Grid 12) := box12112_22_gram970_run0Rows.map Grid.ofRows
private theorem box12112_22_gram970_run0_eq : (box12112_22_gram969_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362)) = box12112_22_gram970_run0 := by decide +kernel

private theorem box12112_22_gram970_run : box12112_22_gram969_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362) = box12112_22_gram970_run0 :=
  box12112_22_gram970_run0_eq

def box12112_22_gram970 : Tree 12 := .close 8 0x32b6b283b873b362b387b873b263b362
private theorem box12112_22_gram970_checked : box12112_22_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram969_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram970_run (by decide +kernel)

private def box12112_22_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram969_right.bind (run row12112Orientation.signs 19 0xb387b873b173b263b362b387b873b263b362b387b873b263b3628162b263b062613260322130))).map Grid.toRows)
private def box12112_22_gram971_run0 : Option (Grid 12) := box12112_22_gram971_run0Rows.map Grid.ofRows
private theorem box12112_22_gram971_run0_eq : (box12112_22_gram969_right.bind (run row12112Orientation.signs 19 0xb387b873b173b263b362b387b873b263b362b387b873b263b3628162b263b062613260322130)) = box12112_22_gram971_run0 := by decide +kernel

private theorem box12112_22_gram971_run : box12112_22_gram969_right.bind (run row12112Orientation.signs 19 0xb387b873b173b263b362b387b873b263b362b387b873b263b3628162b263b062613260322130) = box12112_22_gram971_run0 :=
  box12112_22_gram971_run0_eq

private def box12112_22_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram971_run0 0 0 3 6 (136931314847400) false).map Grid.toRows)
private def box12112_22_gram971_left : Option (Grid 12) := box12112_22_gram971_leftRows.map Grid.ofRows
private theorem box12112_22_gram971_left_eq : splitChild? row12112Orientation.signs box12112_22_gram971_run0 0 0 3 6 (136931314847400) false = box12112_22_gram971_left := by decide +kernel

private def box12112_22_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram971_run0 0 0 3 6 (136931314847400) true).map Grid.toRows)
private def box12112_22_gram971_right : Option (Grid 12) := box12112_22_gram971_rightRows.map Grid.ofRows
private theorem box12112_22_gram971_right_eq : splitChild? row12112Orientation.signs box12112_22_gram971_run0 0 0 3 6 (136931314847400) true = box12112_22_gram971_right := by decide +kernel

private def box12112_22_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram971_left.bind (run row12112Orientation.signs 25 0xb873b26370636082b362b3875186b8738673b263b3627632b3877285b8737563b2637263b3627683b2635162653261326032))).map Grid.toRows)
private def box12112_22_gram972_run0 : Option (Grid 12) := box12112_22_gram972_run0Rows.map Grid.ofRows
private theorem box12112_22_gram972_run0_eq : (box12112_22_gram971_left.bind (run row12112Orientation.signs 25 0xb873b26370636082b362b3875186b8738673b263b3627632b3877285b8737563b2637263b3627683b2635162653261326032)) = box12112_22_gram972_run0 := by decide +kernel

private theorem box12112_22_gram972_run : box12112_22_gram971_left.bind (run row12112Orientation.signs 25 0xb873b26370636082b362b3875186b8738673b263b3627632b3877285b8737563b2637263b3627683b2635162653261326032) = box12112_22_gram972_run0 :=
  box12112_22_gram972_run0_eq

private def box12112_22_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram972_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram972_left : Option (Grid 12) := box12112_22_gram972_leftRows.map Grid.ofRows
private theorem box12112_22_gram972_left_eq : splitChild? row12112Orientation.signs box12112_22_gram972_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram972_left := by decide +kernel

private def box12112_22_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram972_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram972_right : Option (Grid 12) := box12112_22_gram972_rightRows.map Grid.ofRows
private theorem box12112_22_gram972_right_eq : splitChild? row12112Orientation.signs box12112_22_gram972_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram972_right := by decide +kernel

private def box12112_22_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram972_left.bind (run row12112Orientation.signs 11 0xb873b263b063b372b3629071b263b372906292717285))).map Grid.toRows)
private def box12112_22_gram973_run0 : Option (Grid 12) := box12112_22_gram973_run0Rows.map Grid.ofRows
private theorem box12112_22_gram973_run0_eq : (box12112_22_gram972_left.bind (run row12112Orientation.signs 11 0xb873b263b063b372b3629071b263b372906292717285)) = box12112_22_gram973_run0 := by decide +kernel

private theorem box12112_22_gram973_run : box12112_22_gram972_left.bind (run row12112Orientation.signs 11 0xb873b263b063b372b3629071b263b372906292717285) = box12112_22_gram973_run0 :=
  box12112_22_gram973_run0_eq

private def box12112_22_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram973_run0 0 0 2 3 (73670690216640) false).map Grid.toRows)
private def box12112_22_gram973_left : Option (Grid 12) := box12112_22_gram973_leftRows.map Grid.ofRows
private theorem box12112_22_gram973_left_eq : splitChild? row12112Orientation.signs box12112_22_gram973_run0 0 0 2 3 (73670690216640) false = box12112_22_gram973_left := by decide +kernel

private def box12112_22_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram973_run0 0 0 2 3 (73670690216640) true).map Grid.toRows)
private def box12112_22_gram973_right : Option (Grid 12) := box12112_22_gram973_rightRows.map Grid.ofRows
private theorem box12112_22_gram973_right_eq : splitChild? row12112Orientation.signs box12112_22_gram973_run0 0 0 2 3 (73670690216640) true = box12112_22_gram973_right := by decide +kernel

private def box12112_22_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram973_left.bind (run row12112Orientation.signs 5 0xb273b263b382b372b362))).map Grid.toRows)
private def box12112_22_gram974_run0 : Option (Grid 12) := box12112_22_gram974_run0Rows.map Grid.ofRows
private theorem box12112_22_gram974_run0_eq : (box12112_22_gram973_left.bind (run row12112Orientation.signs 5 0xb273b263b382b372b362)) = box12112_22_gram974_run0 := by decide +kernel

private theorem box12112_22_gram974_run : box12112_22_gram973_left.bind (run row12112Orientation.signs 5 0xb273b263b382b372b362) = box12112_22_gram974_run0 :=
  box12112_22_gram974_run0_eq

def box12112_22_gram974 : Tree 12 := .close 5 0xb273b263b382b372b362
private theorem box12112_22_gram974_checked : box12112_22_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram973_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram974_run (by decide +kernel)

private def box12112_22_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram973_right.bind (run row12112Orientation.signs 32 0xb1949174748374b28452b43242b14351425174ba54ba51baa7b8b1a4a19472b3b873b582b372b172b362a152b4324321b9804210a2b8a8b572b3b873b563b263b582b372b362403143214210b263b372b36243914251652193b672857563b26372635182b372b36291628162653261325132b9802130))).map Grid.toRows)
private def box12112_22_gram975_run0 : Option (Grid 12) := box12112_22_gram975_run0Rows.map Grid.ofRows
private theorem box12112_22_gram975_run0_eq : (box12112_22_gram973_right.bind (run row12112Orientation.signs 32 0xb1949174748374b28452b43242b14351425174ba54ba51baa7b8b1a4a19472b3b873b582b372b172b362a152b4324321b9804210a2b8a8b572b3b873b563b263b582b372b362403143214210b263b372b36243914251652193b672857563b26372635182b372b36291628162653261325132b9802130)) = box12112_22_gram975_run0 := by decide +kernel

private def box12112_22_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram975_run0.bind (run row12112Orientation.signs 27 0xb1949174748374b28452b43242b14351425174ba54ba51baa7b8b1a4a19472b3b873b582b372b172b362a152b4324321b9804210a2b8))).map Grid.toRows)
private def box12112_22_gram975_run32 : Option (Grid 12) := box12112_22_gram975_run32Rows.map Grid.ofRows
private theorem box12112_22_gram975_run32_eq : (box12112_22_gram975_run0.bind (run row12112Orientation.signs 27 0xb1949174748374b28452b43242b14351425174ba54ba51baa7b8b1a4a19472b3b873b582b372b172b362a152b4324321b9804210a2b8)) = box12112_22_gram975_run32 := by decide +kernel

private theorem box12112_22_gram975_run : box12112_22_gram973_right.bind (run row12112Orientation.signs 59 0xb1949174748374b28452b43242b14351425174ba54ba51baa7b8b1a4a19472b3b873b582b372b172b362a152b4324321b9804210a2b8a8b572b3b873b563b263b582b372b362403143214210b263b372b36243914251652193b672857563b26372635182b372b36291628162653261325132b9802130) = box12112_22_gram975_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb1949174748374b28452b43242b14351425174ba54ba51baa7b8b1a4a19472b3b873b582b372b172b362a152b4324321b9804210a2b8a8b572b3b873b563b263b582b372b362403143214210b263b372b36243914251652193b672857563b26372635182b372b36291628162653261325132b9802130 box12112_22_gram975_run0_eq (box12112_22_gram975_run32_eq)

def box12112_22_gram975 : Tree 12 := .close 59 0xb1949174748374b28452b43242b14351425174ba54ba51baa7b8b1a4a19472b3b873b582b372b172b362a152b4324321b9804210a2b8a8b572b3b873b563b263b582b372b362403143214210b263b372b36243914251652193b672857563b26372635182b372b36291628162653261325132b9802130
private theorem box12112_22_gram975_checked : box12112_22_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram973_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram975_run (by decide +kernel)

def box12112_22_gram973 : Tree 12 := .split 11 0xb873b263b063b372b3629071b263b372906292717285 2 3 (73670690216640) box12112_22_gram974 box12112_22_gram975
private theorem box12112_22_gram973_checked : box12112_22_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram972_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram973_run box12112_22_gram973_left_eq box12112_22_gram973_right_eq box12112_22_gram974_checked box12112_22_gram975_checked

private def box12112_22_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram972_right.bind (run row12112Orientation.signs 4 0xb273b263b3827280))).map Grid.toRows)
private def box12112_22_gram976_run0 : Option (Grid 12) := box12112_22_gram976_run0Rows.map Grid.ofRows
private theorem box12112_22_gram976_run0_eq : (box12112_22_gram972_right.bind (run row12112Orientation.signs 4 0xb273b263b3827280)) = box12112_22_gram976_run0 := by decide +kernel

private theorem box12112_22_gram976_run : box12112_22_gram972_right.bind (run row12112Orientation.signs 4 0xb273b263b3827280) = box12112_22_gram976_run0 :=
  box12112_22_gram976_run0_eq

def box12112_22_gram976 : Tree 12 := .close 4 0xb273b263b3827280
private theorem box12112_22_gram976_checked : box12112_22_gram976.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram972_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram976_run (by decide +kernel)

def box12112_22_gram972 : Tree 12 := .split 25 0xb873b26370636082b362b3875186b8738673b263b3627632b3877285b8737563b2637263b3627683b2635162653261326032 2 8 (-93948630028777) box12112_22_gram973 box12112_22_gram976
private theorem box12112_22_gram972_checked : box12112_22_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram971_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram972_run box12112_22_gram972_left_eq box12112_22_gram972_right_eq box12112_22_gram973_checked box12112_22_gram976_checked

private def box12112_22_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram971_right.bind (run row12112Orientation.signs 29 0x32b6b273b362b38732b6b2867285b87386737563b3628231762181302130b38732b6b28672857683b873756372638653b3628062653261326032))).map Grid.toRows)
private def box12112_22_gram977_run0 : Option (Grid 12) := box12112_22_gram977_run0Rows.map Grid.ofRows
private theorem box12112_22_gram977_run0_eq : (box12112_22_gram971_right.bind (run row12112Orientation.signs 29 0x32b6b273b362b38732b6b2867285b87386737563b3628231762181302130b38732b6b28672857683b873756372638653b3628062653261326032)) = box12112_22_gram977_run0 := by decide +kernel

private theorem box12112_22_gram977_run : box12112_22_gram971_right.bind (run row12112Orientation.signs 29 0x32b6b273b362b38732b6b2867285b87386737563b3628231762181302130b38732b6b28672857683b873756372638653b3628062653261326032) = box12112_22_gram977_run0 :=
  box12112_22_gram977_run0_eq

def box12112_22_gram977 : Tree 12 := .close 29 0x32b6b273b362b38732b6b2867285b87386737563b3628231762181302130b38732b6b28672857683b873756372638653b3628062653261326032
private theorem box12112_22_gram977_checked : box12112_22_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram971_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram977_run (by decide +kernel)

def box12112_22_gram971 : Tree 12 := .split 19 0xb387b873b173b263b362b387b873b263b362b387b873b263b3628162b263b062613260322130 3 6 (136931314847400) box12112_22_gram972 box12112_22_gram977
private theorem box12112_22_gram971_checked : box12112_22_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram969_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram971_run box12112_22_gram971_left_eq box12112_22_gram971_right_eq box12112_22_gram972_checked box12112_22_gram977_checked

def box12112_22_gram969 : Tree 12 := .split 1 0x6582 2 3 (57612450279459) box12112_22_gram970 box12112_22_gram971
private theorem box12112_22_gram969_checked : box12112_22_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram968_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram969_run box12112_22_gram969_left_eq box12112_22_gram969_right_eq box12112_22_gram970_checked box12112_22_gram971_checked

private def box12112_22_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram968_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620))).map Grid.toRows)
private def box12112_22_gram978_run0 : Option (Grid 12) := box12112_22_gram978_run0Rows.map Grid.ofRows
private theorem box12112_22_gram978_run0_eq : (box12112_22_gram968_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620)) = box12112_22_gram978_run0 := by decide +kernel

private theorem box12112_22_gram978_run : box12112_22_gram968_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620) = box12112_22_gram978_run0 :=
  box12112_22_gram978_run0_eq

def box12112_22_gram978 : Tree 12 := .close 4 0x32b6b283b8638620
private theorem box12112_22_gram978_checked : box12112_22_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram968_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram978_run (by decide +kernel)

def box12112_22_gram968 : Tree 12 := .split 28 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3878673b863b2636130 2 8 (-71131076820884) box12112_22_gram969 box12112_22_gram978
private theorem box12112_22_gram968_checked : box12112_22_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram967_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram968_run box12112_22_gram968_left_eq box12112_22_gram968_right_eq box12112_22_gram969_checked box12112_22_gram978_checked

private def box12112_22_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram967_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_22_gram979_run0 : Option (Grid 12) := box12112_22_gram979_run0Rows.map Grid.ofRows
private theorem box12112_22_gram979_run0_eq : (box12112_22_gram967_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_22_gram979_run0 := by decide +kernel

private theorem box12112_22_gram979_run : box12112_22_gram967_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_22_gram979_run0 :=
  box12112_22_gram979_run0_eq

def box12112_22_gram979 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_22_gram979_checked : box12112_22_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram967_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram979_run (by decide +kernel)

def box12112_22_gram967 : Tree 12 := .split 1 0x6032 3 6 (160633008587680) box12112_22_gram968 box12112_22_gram979
private theorem box12112_22_gram967_checked : box12112_22_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram966_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram967_run box12112_22_gram967_left_eq box12112_22_gram967_right_eq box12112_22_gram968_checked box12112_22_gram979_checked

private def box12112_22_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram966_right.bind (run row12112Orientation.signs 23 0x21303210728382312130321081626132213032102130321086737632213061203210728321303210425372302130))).map Grid.toRows)
private def box12112_22_gram980_run0 : Option (Grid 12) := box12112_22_gram980_run0Rows.map Grid.ofRows
private theorem box12112_22_gram980_run0_eq : (box12112_22_gram966_right.bind (run row12112Orientation.signs 23 0x21303210728382312130321081626132213032102130321086737632213061203210728321303210425372302130)) = box12112_22_gram980_run0 := by decide +kernel

private theorem box12112_22_gram980_run : box12112_22_gram966_right.bind (run row12112Orientation.signs 23 0x21303210728382312130321081626132213032102130321086737632213061203210728321303210425372302130) = box12112_22_gram980_run0 :=
  box12112_22_gram980_run0_eq

private def box12112_22_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram980_run0 0 0 3 6 (160633008587680) false).map Grid.toRows)
private def box12112_22_gram980_left : Option (Grid 12) := box12112_22_gram980_leftRows.map Grid.ofRows
private theorem box12112_22_gram980_left_eq : splitChild? row12112Orientation.signs box12112_22_gram980_run0 0 0 3 6 (160633008587680) false = box12112_22_gram980_left := by decide +kernel

private def box12112_22_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram980_run0 0 0 3 6 (160633008587680) true).map Grid.toRows)
private def box12112_22_gram980_right : Option (Grid 12) := box12112_22_gram980_rightRows.map Grid.ofRows
private theorem box12112_22_gram980_right_eq : splitChild? row12112Orientation.signs box12112_22_gram980_run0 0 0 3 6 (160633008587680) true = box12112_22_gram980_right := by decide +kernel

private def box12112_22_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram980_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432403143214230b26384536432403143214230b3874251403143214230513240314321423042105186b873b3625162653240314321b1204210b263b0636582439182317231b387a1947183b8738673b3629362916281629271823176218673b26372639162816261326032927182317621))).map Grid.toRows)
private def box12112_22_gram981_run0 : Option (Grid 12) := box12112_22_gram981_run0Rows.map Grid.ofRows
private theorem box12112_22_gram981_run0_eq : (box12112_22_gram980_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432403143214230b26384536432403143214230b3874251403143214230513240314321423042105186b873b3625162653240314321b1204210b263b0636582439182317231b387a1947183b8738673b3629362916281629271823176218673b26372639162816261326032927182317621)) = box12112_22_gram981_run0 := by decide +kernel

private def box12112_22_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram981_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432403143214230b26384536432403143214230b3874251403143214230513240314321423042105186b873b36251626532))).map Grid.toRows)
private def box12112_22_gram981_run32 : Option (Grid 12) := box12112_22_gram981_run32Rows.map Grid.ofRows
private theorem box12112_22_gram981_run32_eq : (box12112_22_gram981_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432403143214230b26384536432403143214230b3874251403143214230513240314321423042105186b873b36251626532)) = box12112_22_gram981_run32 := by decide +kernel

private def box12112_22_gram981_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram981_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296))).map Grid.toRows)
private def box12112_22_gram981_run64 : Option (Grid 12) := box12112_22_gram981_run64Rows.map Grid.ofRows
private theorem box12112_22_gram981_run64_eq : (box12112_22_gram981_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296)) = box12112_22_gram981_run64 := by decide +kernel

private def box12112_22_gram981_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram981_run64.bind (run row12112Orientation.signs 15 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b3874296))).map Grid.toRows)
private def box12112_22_gram981_run96 : Option (Grid 12) := box12112_22_gram981_run96Rows.map Grid.ofRows
private theorem box12112_22_gram981_run96_eq : (box12112_22_gram981_run64.bind (run row12112Orientation.signs 15 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b3874296)) = box12112_22_gram981_run96 := by decide +kernel

private theorem box12112_22_gram981_run : box12112_22_gram980_left.bind (run row12112Orientation.signs 111 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432403143214230b26384536432403143214230b3874251403143214230513240314321423042105186b873b3625162653240314321b1204210b263b0636582439182317231b387a1947183b8738673b3629362916281629271823176218673b26372639162816261326032927182317621) = box12112_22_gram981_run96 :=
  run_from_eq row12112Orientation.signs 32 79 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432403143214230b26384536432403143214230b3874251403143214230513240314321423042105186b873b3625162653240314321b1204210b263b0636582439182317231b387a1947183b8738673b3629362916281629271823176218673b26372639162816261326032927182317621 box12112_22_gram981_run0_eq (run_from_eq row12112Orientation.signs 32 47 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432403143214230b26384536432403143214230b3874251403143214230513240314321423042105186b873b36251626532 box12112_22_gram981_run32_eq (run_from_eq row12112Orientation.signs 32 15 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296 box12112_22_gram981_run64_eq (box12112_22_gram981_run96_eq)))

private def box12112_22_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram981_run96 0 0 2 8 (-87647485854376) false).map Grid.toRows)
private def box12112_22_gram981_left : Option (Grid 12) := box12112_22_gram981_leftRows.map Grid.ofRows
private theorem box12112_22_gram981_left_eq : splitChild? row12112Orientation.signs box12112_22_gram981_run96 0 0 2 8 (-87647485854376) false = box12112_22_gram981_left := by decide +kernel

private def box12112_22_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram981_run96 0 0 2 8 (-87647485854376) true).map Grid.toRows)
private def box12112_22_gram981_right : Option (Grid 12) := box12112_22_gram981_rightRows.map Grid.ofRows
private theorem box12112_22_gram981_right_eq : splitChild? row12112Orientation.signs box12112_22_gram981_run96 0 0 2 8 (-87647485854376) true = box12112_22_gram981_right := by decide +kernel

private def box12112_22_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram981_left.bind (run row12112Orientation.signs 32 0x51b45174b58354835183b873b47384738173754374b271b2b172b362b14272b1b271b261b42174214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4a194b873b172b3629162a1426432b2614031b42143214230b3874296b1a4b87364826182b172b362a142b2614031b42143214230))).map Grid.toRows)
private def box12112_22_gram982_run0 : Option (Grid 12) := box12112_22_gram982_run0Rows.map Grid.ofRows
private theorem box12112_22_gram982_run0_eq : (box12112_22_gram981_left.bind (run row12112Orientation.signs 32 0x51b45174b58354835183b873b47384738173754374b271b2b172b362b14272b1b271b261b42174214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4a194b873b172b3629162a1426432b2614031b42143214230b3874296b1a4b87364826182b172b362a142b2614031b42143214230)) = box12112_22_gram982_run0 := by decide +kernel

private def box12112_22_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram982_run0.bind (run row12112Orientation.signs 32 0x51b45174b58354835183b873b47384738173754374b271b2b172b362b14272b1b271b261b42174214321423054bab38742967483b873b172b342b142b2614031b521b421))).map Grid.toRows)
private def box12112_22_gram982_run32 : Option (Grid 12) := box12112_22_gram982_run32Rows.map Grid.ofRows
private theorem box12112_22_gram982_run32_eq : (box12112_22_gram982_run0.bind (run row12112Orientation.signs 32 0x51b45174b58354835183b873b47384738173754374b271b2b172b362b14272b1b271b261b42174214321423054bab38742967483b873b172b342b142b2614031b521b421)) = box12112_22_gram982_run32 := by decide +kernel

private def box12112_22_gram982_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram982_run32.bind (run row12112Orientation.signs 2 0x51b45174))).map Grid.toRows)
private def box12112_22_gram982_run64 : Option (Grid 12) := box12112_22_gram982_run64Rows.map Grid.ofRows
private theorem box12112_22_gram982_run64_eq : (box12112_22_gram982_run32.bind (run row12112Orientation.signs 2 0x51b45174)) = box12112_22_gram982_run64 := by decide +kernel

private theorem box12112_22_gram982_run : box12112_22_gram981_left.bind (run row12112Orientation.signs 66 0x51b45174b58354835183b873b47384738173754374b271b2b172b362b14272b1b271b261b42174214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4a194b873b172b3629162a1426432b2614031b42143214230b3874296b1a4b87364826182b172b362a142b2614031b42143214230) = box12112_22_gram982_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x51b45174b58354835183b873b47384738173754374b271b2b172b362b14272b1b271b261b42174214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4a194b873b172b3629162a1426432b2614031b42143214230b3874296b1a4b87364826182b172b362a142b2614031b42143214230 box12112_22_gram982_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x51b45174b58354835183b873b47384738173754374b271b2b172b362b14272b1b271b261b42174214321423054bab38742967483b873b172b342b142b2614031b521b421 box12112_22_gram982_run32_eq (box12112_22_gram982_run64_eq))

def box12112_22_gram982 : Tree 12 := .close 66 0x51b45174b58354835183b873b47384738173754374b271b2b172b362b14272b1b271b261b42174214321423054bab38742967483b873b172b342b142b2614031b521b421642143214230b3874296b1a4a194b873b172b3629162a1426432b2614031b42143214230b3874296b1a4b87364826182b172b362a142b2614031b42143214230
private theorem box12112_22_gram982_checked : box12112_22_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram981_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram982_run (by decide +kernel)

private def box12112_22_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram981_right.bind (run row12112Orientation.signs 2 0x81628132))).map Grid.toRows)
private def box12112_22_gram983_run0 : Option (Grid 12) := box12112_22_gram983_run0Rows.map Grid.ofRows
private theorem box12112_22_gram983_run0_eq : (box12112_22_gram981_right.bind (run row12112Orientation.signs 2 0x81628132)) = box12112_22_gram983_run0 := by decide +kernel

private theorem box12112_22_gram983_run : box12112_22_gram981_right.bind (run row12112Orientation.signs 2 0x81628132) = box12112_22_gram983_run0 :=
  box12112_22_gram983_run0_eq

def box12112_22_gram983 : Tree 12 := .close 2 0x81628132
private theorem box12112_22_gram983_checked : box12112_22_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram981_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram983_run (by decide +kernel)

def box12112_22_gram981 : Tree 12 := .split 111 0xb3874296b1a4b8738453b172b362a14264324031b42143214230b38742966432b2614031432142304296b1a4b8736482b172a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b432403143214230b26384536432403143214230b3874251403143214230513240314321423042105186b873b3625162653240314321b1204210b263b0636582439182317231b387a1947183b8738673b3629362916281629271823176218673b26372639162816261326032927182317621 2 8 (-87647485854376) box12112_22_gram982 box12112_22_gram983
private theorem box12112_22_gram981_checked : box12112_22_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram980_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram981_run box12112_22_gram981_left_eq box12112_22_gram981_right_eq box12112_22_gram982_checked box12112_22_gram983_checked

private def box12112_22_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram980_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_22_gram984_run0 : Option (Grid 12) := box12112_22_gram984_run0Rows.map Grid.ofRows
private theorem box12112_22_gram984_run0_eq : (box12112_22_gram980_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_22_gram984_run0 := by decide +kernel

private theorem box12112_22_gram984_run : box12112_22_gram980_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_22_gram984_run0 :=
  box12112_22_gram984_run0_eq

def box12112_22_gram984 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_22_gram984_checked : box12112_22_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram980_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram984_run (by decide +kernel)

def box12112_22_gram980 : Tree 12 := .split 23 0x21303210728382312130321081626132213032102130321086737632213061203210728321303210425372302130 3 6 (160633008587680) box12112_22_gram981 box12112_22_gram984
private theorem box12112_22_gram980_checked : box12112_22_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram966_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram980_run box12112_22_gram980_left_eq box12112_22_gram980_right_eq box12112_22_gram981_checked box12112_22_gram984_checked

def box12112_22_gram966 : Tree 12 := .split 0 0x0 2 3 (89728930153821) box12112_22_gram967 box12112_22_gram980
private theorem box12112_22_gram966_checked : box12112_22_gram966.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram946_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram966_run box12112_22_gram966_left_eq box12112_22_gram966_right_eq box12112_22_gram967_checked box12112_22_gram980_checked

def box12112_22_gram946 : Tree 12 := .split 0 0x0 2 8 (-116766183236669) box12112_22_gram947 box12112_22_gram966
theorem box12112_22_gram946_checked : box12112_22_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram562_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram946_run box12112_22_gram946_left_eq box12112_22_gram946_right_eq box12112_22_gram947_checked box12112_22_gram966_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
