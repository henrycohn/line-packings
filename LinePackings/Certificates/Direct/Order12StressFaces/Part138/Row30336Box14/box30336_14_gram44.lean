module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box14.Bounds

/-! # Gram checks for row 30336 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram6_right.bind (run row30336Orientation.signs 8 0xa19898a776a887a6a694a987a6876487))).map Grid.toRows)
private def box30336_14_gram44_run0 : Option (Grid 12) := box30336_14_gram44_run0Rows.map Grid.ofRows
private theorem box30336_14_gram44_run0_eq : (box30336_14_gram6_right.bind (run row30336Orientation.signs 8 0xa19898a776a887a6a694a987a6876487)) = box30336_14_gram44_run0 := by decide +kernel

private theorem box30336_14_gram44_run : box30336_14_gram6_right.bind (run row30336Orientation.signs 8 0xa19898a776a887a6a694a987a6876487) = box30336_14_gram44_run0 :=
  box30336_14_gram44_run0_eq

private def box30336_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram44_run0 0 0 4 7 (-72029283308754) false).map Grid.toRows)
private def box30336_14_gram44_left : Option (Grid 12) := box30336_14_gram44_leftRows.map Grid.ofRows
private theorem box30336_14_gram44_left_eq : splitChild? row30336Orientation.signs box30336_14_gram44_run0 0 0 4 7 (-72029283308754) false = box30336_14_gram44_left := by decide +kernel

private def box30336_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram44_run0 0 0 4 7 (-72029283308754) true).map Grid.toRows)
private def box30336_14_gram44_right : Option (Grid 12) := box30336_14_gram44_rightRows.map Grid.ofRows
private theorem box30336_14_gram44_right_eq : splitChild? row30336Orientation.signs box30336_14_gram44_run0 0 0 4 7 (-72029283308754) true = box30336_14_gram44_right := by decide +kernel

private def box30336_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram44_left.bind (run row30336Orientation.signs 32 0xa276a2b5b28372838273321031b72176b1a571a4617472833120321076a832a831b7ba877486a876a376217671a4ba937263321076a863a831b782a672a67486a876a37693762176618476a863a872a8b38787a672a6a87671a4a694a194819461946174a9649864a197648771b471a4))).map Grid.toRows)
private def box30336_14_gram45_run0 : Option (Grid 12) := box30336_14_gram45_run0Rows.map Grid.ofRows
private theorem box30336_14_gram45_run0_eq : (box30336_14_gram44_left.bind (run row30336Orientation.signs 32 0xa276a2b5b28372838273321031b72176b1a571a4617472833120321076a832a831b7ba877486a876a376217671a4ba937263321076a863a831b782a672a67486a876a37693762176618476a863a872a8b38787a672a6a87671a4a694a194819461946174a9649864a197648771b471a4)) = box30336_14_gram45_run0 := by decide +kernel

private def box30336_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram45_run0.bind (run row30336Orientation.signs 24 0xa276a2b5b28372838273321031b72176b1a571a4617472833120321076a832a831b7ba877486a876a376217671a4ba93))).map Grid.toRows)
private def box30336_14_gram45_run32 : Option (Grid 12) := box30336_14_gram45_run32Rows.map Grid.ofRows
private theorem box30336_14_gram45_run32_eq : (box30336_14_gram45_run0.bind (run row30336Orientation.signs 24 0xa276a2b5b28372838273321031b72176b1a571a4617472833120321076a832a831b7ba877486a876a376217671a4ba93)) = box30336_14_gram45_run32 := by decide +kernel

private theorem box30336_14_gram45_run : box30336_14_gram44_left.bind (run row30336Orientation.signs 56 0xa276a2b5b28372838273321031b72176b1a571a4617472833120321076a832a831b7ba877486a876a376217671a4ba937263321076a863a831b782a672a67486a876a37693762176618476a863a872a8b38787a672a6a87671a4a694a194819461946174a9649864a197648771b471a4) = box30336_14_gram45_run32 :=
  run_from_eq row30336Orientation.signs 32 24 0xa276a2b5b28372838273321031b72176b1a571a4617472833120321076a832a831b7ba877486a876a376217671a4ba937263321076a863a831b782a672a67486a876a37693762176618476a863a872a8b38787a672a6a87671a4a694a194819461946174a9649864a197648771b471a4 box30336_14_gram45_run0_eq (box30336_14_gram45_run32_eq)

def box30336_14_gram45 : Tree 12 := .close 56 0xa276a2b5b28372838273321031b72176b1a571a4617472833120321076a832a831b7ba877486a876a376217671a4ba937263321076a863a831b782a672a67486a876a37693762176618476a863a872a8b38787a672a6a87671a4a694a194819461946174a9649864a197648771b471a4
private theorem box30336_14_gram45_checked : box30336_14_gram45.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram45_run (by decide +kernel)

private def box30336_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram44_right.bind (run row30336Orientation.signs 3 0xa97474a9a974))).map Grid.toRows)
private def box30336_14_gram46_run0 : Option (Grid 12) := box30336_14_gram46_run0Rows.map Grid.ofRows
private theorem box30336_14_gram46_run0_eq : (box30336_14_gram44_right.bind (run row30336Orientation.signs 3 0xa97474a9a974)) = box30336_14_gram46_run0 := by decide +kernel

private theorem box30336_14_gram46_run : box30336_14_gram44_right.bind (run row30336Orientation.signs 3 0xa97474a9a974) = box30336_14_gram46_run0 :=
  box30336_14_gram46_run0_eq

def box30336_14_gram46 : Tree 12 := .close 3 0xa97474a9a974
private theorem box30336_14_gram46_checked : box30336_14_gram46.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram46_run (by decide +kernel)

def box30336_14_gram44 : Tree 12 := .split 8 0xa19898a776a887a6a694a987a6876487 4 7 (-72029283308754) box30336_14_gram45 box30336_14_gram46
theorem box30336_14_gram44_checked : box30336_14_gram44.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram44_run box30336_14_gram44_left_eq box30336_14_gram44_right_eq box30336_14_gram45_checked box30336_14_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
