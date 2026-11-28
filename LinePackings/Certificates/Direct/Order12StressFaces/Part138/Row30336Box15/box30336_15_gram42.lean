module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.Bounds

/-! # Gram checks for row 30336 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram4_right.bind (run row30336Orientation.signs 5 0x76a8a694a987a6876487))).map Grid.toRows)
private def box30336_15_gram42_run0 : Option (Grid 12) := box30336_15_gram42_run0Rows.map Grid.ofRows
private theorem box30336_15_gram42_run0_eq : (box30336_15_gram4_right.bind (run row30336Orientation.signs 5 0x76a8a694a987a6876487)) = box30336_15_gram42_run0 := by decide +kernel

private theorem box30336_15_gram42_run : box30336_15_gram4_right.bind (run row30336Orientation.signs 5 0x76a8a694a987a6876487) = box30336_15_gram42_run0 :=
  box30336_15_gram42_run0_eq

private def box30336_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram42_run0 0 0 4 7 (-72610256770087) false).map Grid.toRows)
private def box30336_15_gram42_left : Option (Grid 12) := box30336_15_gram42_leftRows.map Grid.ofRows
private theorem box30336_15_gram42_left_eq : splitChild? row30336Orientation.signs box30336_15_gram42_run0 0 0 4 7 (-72610256770087) false = box30336_15_gram42_left := by decide +kernel

private def box30336_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram42_run0 0 0 4 7 (-72610256770087) true).map Grid.toRows)
private def box30336_15_gram42_right : Option (Grid 12) := box30336_15_gram42_rightRows.map Grid.ofRows
private theorem box30336_15_gram42_right_eq : splitChild? row30336Orientation.signs box30336_15_gram42_run0 0 0 4 7 (-72610256770087) true = box30336_15_gram42_right := by decide +kernel

private def box30336_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram42_left.bind (run row30336Orientation.signs 32 0x8732321031b72176b1a571a4617472833120321032a8a3b731b7ba87ba867486a876217671a4b6a376a872a8ba87b38787a682a672a6a876a694a19461946174a964a197648771b471a4))).map Grid.toRows)
private def box30336_15_gram43_run0 : Option (Grid 12) := box30336_15_gram43_run0Rows.map Grid.ofRows
private theorem box30336_15_gram43_run0_eq : (box30336_15_gram42_left.bind (run row30336Orientation.signs 32 0x8732321031b72176b1a571a4617472833120321032a8a3b731b7ba87ba867486a876217671a4b6a376a872a8ba87b38787a682a672a6a876a694a19461946174a964a197648771b471a4)) = box30336_15_gram43_run0 := by decide +kernel

private def box30336_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram43_run0.bind (run row30336Orientation.signs 5 0x8732321031b72176b1a5))).map Grid.toRows)
private def box30336_15_gram43_run32 : Option (Grid 12) := box30336_15_gram43_run32Rows.map Grid.ofRows
private theorem box30336_15_gram43_run32_eq : (box30336_15_gram43_run0.bind (run row30336Orientation.signs 5 0x8732321031b72176b1a5)) = box30336_15_gram43_run32 := by decide +kernel

private theorem box30336_15_gram43_run : box30336_15_gram42_left.bind (run row30336Orientation.signs 37 0x8732321031b72176b1a571a4617472833120321032a8a3b731b7ba87ba867486a876217671a4b6a376a872a8ba87b38787a682a672a6a876a694a19461946174a964a197648771b471a4) = box30336_15_gram43_run32 :=
  run_from_eq row30336Orientation.signs 32 5 0x8732321031b72176b1a571a4617472833120321032a8a3b731b7ba87ba867486a876217671a4b6a376a872a8ba87b38787a682a672a6a876a694a19461946174a964a197648771b471a4 box30336_15_gram43_run0_eq (box30336_15_gram43_run32_eq)

def box30336_15_gram43 : Tree 12 := .close 37 0x8732321031b72176b1a571a4617472833120321032a8a3b731b7ba87ba867486a876217671a4b6a376a872a8ba87b38787a682a672a6a876a694a19461946174a964a197648771b471a4
private theorem box30336_15_gram43_checked : box30336_15_gram43.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box30336_15_gram43_run (by decide +kernel)

private def box30336_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram42_right.bind (run row30336Orientation.signs 3 0xa97474a9a974))).map Grid.toRows)
private def box30336_15_gram44_run0 : Option (Grid 12) := box30336_15_gram44_run0Rows.map Grid.ofRows
private theorem box30336_15_gram44_run0_eq : (box30336_15_gram42_right.bind (run row30336Orientation.signs 3 0xa97474a9a974)) = box30336_15_gram44_run0 := by decide +kernel

private theorem box30336_15_gram44_run : box30336_15_gram42_right.bind (run row30336Orientation.signs 3 0xa97474a9a974) = box30336_15_gram44_run0 :=
  box30336_15_gram44_run0_eq

def box30336_15_gram44 : Tree 12 := .close 3 0xa97474a9a974
private theorem box30336_15_gram44_checked : box30336_15_gram44.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box30336_15_gram44_run (by decide +kernel)

def box30336_15_gram42 : Tree 12 := .split 5 0x76a8a694a987a6876487 4 7 (-72610256770087) box30336_15_gram43 box30336_15_gram44
theorem box30336_15_gram42_checked : box30336_15_gram42.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram42_run box30336_15_gram42_left_eq box30336_15_gram42_right_eq box30336_15_gram43_checked box30336_15_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
