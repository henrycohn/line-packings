module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11412_6_start : Option (Grid 12) := box11412_6_startRows.map Grid.ofRows
private theorem box11412_6_start_eq : (some (angleStart row11412Pattern row11412Cuts (206004498580110, 206373934487043))) = box11412_6_start := by decide +kernel

private def box11412_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_start.bind (run row11412Orientation.signs 12 0x85a770326032327687537653645240316130b4a953766573))).map Grid.toRows)
private def box11412_6_gram0_run0 : Option (Grid 12) := box11412_6_gram0_run0Rows.map Grid.ofRows
private theorem box11412_6_gram0_run0_eq : (box11412_6_start.bind (run row11412Orientation.signs 12 0x85a770326032327687537653645240316130b4a953766573)) = box11412_6_gram0_run0 := by decide +kernel

private theorem box11412_6_gram0_run : box11412_6_start.bind (run row11412Orientation.signs 12 0x85a770326032327687537653645240316130b4a953766573) = box11412_6_gram0_run0 :=
  box11412_6_gram0_run0_eq

private def box11412_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram0_run0 0 0 6 10 (115447380884958) false).map Grid.toRows)
private def box11412_6_gram0_left : Option (Grid 12) := box11412_6_gram0_leftRows.map Grid.ofRows
private theorem box11412_6_gram0_left_eq : splitChild? row11412Orientation.signs box11412_6_gram0_run0 0 0 6 10 (115447380884958) false = box11412_6_gram0_left := by decide +kernel

private def box11412_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram0_run0 0 0 6 10 (115447380884958) true).map Grid.toRows)
private def box11412_6_gram0_right : Option (Grid 12) := box11412_6_gram0_rightRows.map Grid.ofRows
private theorem box11412_6_gram0_right_eq : splitChild? row11412Orientation.signs box11412_6_gram0_run0 0 0 6 10 (115447380884958) true = box11412_6_gram0_right := by decide +kernel

private def box11412_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram0_left.bind (run row11412Orientation.signs 25 0x708387a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a564b996a885a787a5a365))).map Grid.toRows)
private def box11412_6_gram1_run0 : Option (Grid 12) := box11412_6_gram1_run0Rows.map Grid.ofRows
private theorem box11412_6_gram1_run0_eq : (box11412_6_gram0_left.bind (run row11412Orientation.signs 25 0x708387a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a564b996a885a787a5a365)) = box11412_6_gram1_run0 := by decide +kernel

private theorem box11412_6_gram1_run : box11412_6_gram0_left.bind (run row11412Orientation.signs 25 0x708387a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a564b996a885a787a5a365) = box11412_6_gram1_run0 :=
  box11412_6_gram1_run0_eq

private def box11412_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram1_run0 0 0 6 10 (69984104083915) false).map Grid.toRows)
private def box11412_6_gram1_left : Option (Grid 12) := box11412_6_gram1_leftRows.map Grid.ofRows
private theorem box11412_6_gram1_left_eq : splitChild? row11412Orientation.signs box11412_6_gram1_run0 0 0 6 10 (69984104083915) false = box11412_6_gram1_left := by decide +kernel

private def box11412_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram1_run0 0 0 6 10 (69984104083915) true).map Grid.toRows)
private def box11412_6_gram1_right : Option (Grid 12) := box11412_6_gram1_rightRows.map Grid.ofRows
private theorem box11412_6_gram1_right_eq : splitChild? row11412Orientation.signs box11412_6_gram1_run0 0 0 6 10 (69984104083915) true = box11412_6_gram1_right := by decide +kernel

private def box11412_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram1_left.bind (run row11412Orientation.signs 18 0x60a4a07370636072703260324031431064ba64a996a864a843a640a6327676a5a365a073))).map Grid.toRows)
private def box11412_6_gram2_run0 : Option (Grid 12) := box11412_6_gram2_run0Rows.map Grid.ofRows
private theorem box11412_6_gram2_run0_eq : (box11412_6_gram1_left.bind (run row11412Orientation.signs 18 0x60a4a07370636072703260324031431064ba64a996a864a843a640a6327676a5a365a073)) = box11412_6_gram2_run0 := by decide +kernel

private theorem box11412_6_gram2_run : box11412_6_gram1_left.bind (run row11412Orientation.signs 18 0x60a4a07370636072703260324031431064ba64a996a864a843a640a6327676a5a365a073) = box11412_6_gram2_run0 :=
  box11412_6_gram2_run0_eq

def box11412_6_gram2 : Tree 12 := .close 18 0x60a4a07370636072703260324031431064ba64a996a864a843a640a6327676a5a365a073
private theorem box11412_6_gram2_checked : box11412_6_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_6_gram2_run (by decide +kernel)

private theorem box11412_6_gram3_run : box11412_6_gram1_right.bind (run row11412Orientation.signs 0 0x0) = box11412_6_gram1_right :=
  run_from_zero row11412Orientation.signs 0 box11412_6_gram1_right

private def box11412_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram1_right 0 0 6 7 (59179239691227) false).map Grid.toRows)
private def box11412_6_gram3_left : Option (Grid 12) := box11412_6_gram3_leftRows.map Grid.ofRows
private theorem box11412_6_gram3_left_eq : splitChild? row11412Orientation.signs box11412_6_gram1_right 0 0 6 7 (59179239691227) false = box11412_6_gram3_left := by decide +kernel

private def box11412_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram1_right 0 0 6 7 (59179239691227) true).map Grid.toRows)
private def box11412_6_gram3_right : Option (Grid 12) := box11412_6_gram3_rightRows.map Grid.ofRows
private theorem box11412_6_gram3_right_eq : splitChild? row11412Orientation.signs box11412_6_gram1_right 0 0 6 7 (59179239691227) true = box11412_6_gram3_right := by decide +kernel

private def box11412_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376))).map Grid.toRows)
private def box11412_6_gram4_run0 : Option (Grid 12) := box11412_6_gram4_run0Rows.map Grid.ofRows
private theorem box11412_6_gram4_run0_eq : (box11412_6_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376)) = box11412_6_gram4_run0 := by decide +kernel

private theorem box11412_6_gram4_run : box11412_6_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376) = box11412_6_gram4_run0 :=
  box11412_6_gram4_run0_eq

def box11412_6_gram4 : Tree 12 := .close 2 0x53a6a376
private theorem box11412_6_gram4_checked : box11412_6_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11412_6_gram4_run (by decide +kernel)

private def box11412_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram3_right.bind (run row11412Orientation.signs 14 0x30414021213043ba42bab376b2763276a275a365a273726376536372))).map Grid.toRows)
private def box11412_6_gram5_run0 : Option (Grid 12) := box11412_6_gram5_run0Rows.map Grid.ofRows
private theorem box11412_6_gram5_run0_eq : (box11412_6_gram3_right.bind (run row11412Orientation.signs 14 0x30414021213043ba42bab376b2763276a275a365a273726376536372)) = box11412_6_gram5_run0 := by decide +kernel

private theorem box11412_6_gram5_run : box11412_6_gram3_right.bind (run row11412Orientation.signs 14 0x30414021213043ba42bab376b2763276a275a365a273726376536372) = box11412_6_gram5_run0 :=
  box11412_6_gram5_run0_eq

def box11412_6_gram5 : Tree 12 := .close 14 0x30414021213043ba42bab376b2763276a275a365a273726376536372
private theorem box11412_6_gram5_checked : box11412_6_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box11412_6_gram5_run (by decide +kernel)

def box11412_6_gram3 : Tree 12 := .split 0 0x0 6 7 (59179239691227) box11412_6_gram4 box11412_6_gram5
private theorem box11412_6_gram3_checked : box11412_6_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11412_6_gram3_run box11412_6_gram3_left_eq box11412_6_gram3_right_eq box11412_6_gram4_checked box11412_6_gram5_checked

def box11412_6_gram1 : Tree 12 := .split 25 0x708387a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a564b996a885a787a5a365 6 10 (69984104083915) box11412_6_gram2 box11412_6_gram3
private theorem box11412_6_gram1_checked : box11412_6_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_6_gram1_run box11412_6_gram1_left_eq box11412_6_gram1_right_eq box11412_6_gram2_checked box11412_6_gram3_checked

private def box11412_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram0_right.bind (run row11412Orientation.signs 1 0x96ba))).map Grid.toRows)
private def box11412_6_gram6_run0 : Option (Grid 12) := box11412_6_gram6_run0Rows.map Grid.ofRows
private theorem box11412_6_gram6_run0_eq : (box11412_6_gram0_right.bind (run row11412Orientation.signs 1 0x96ba)) = box11412_6_gram6_run0 := by decide +kernel

private theorem box11412_6_gram6_run : box11412_6_gram0_right.bind (run row11412Orientation.signs 1 0x96ba) = box11412_6_gram6_run0 :=
  box11412_6_gram6_run0_eq

private def box11412_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram6_run0 0 0 6 10 (160910657686000) false).map Grid.toRows)
private def box11412_6_gram6_left : Option (Grid 12) := box11412_6_gram6_leftRows.map Grid.ofRows
private theorem box11412_6_gram6_left_eq : splitChild? row11412Orientation.signs box11412_6_gram6_run0 0 0 6 10 (160910657686000) false = box11412_6_gram6_left := by decide +kernel

private def box11412_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram6_run0 0 0 6 10 (160910657686000) true).map Grid.toRows)
private def box11412_6_gram6_right : Option (Grid 12) := box11412_6_gram6_rightRows.map Grid.ofRows
private theorem box11412_6_gram6_right_eq : splitChild? row11412Orientation.signs box11412_6_gram6_run0 0 0 6 10 (160910657686000) true = box11412_6_gram6_right := by decide +kernel

private def box11412_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram6_left.bind (run row11412Orientation.signs 4 0x765363a8a375a365))).map Grid.toRows)
private def box11412_6_gram7_run0 : Option (Grid 12) := box11412_6_gram7_run0Rows.map Grid.ofRows
private theorem box11412_6_gram7_run0_eq : (box11412_6_gram6_left.bind (run row11412Orientation.signs 4 0x765363a8a375a365)) = box11412_6_gram7_run0 := by decide +kernel

private theorem box11412_6_gram7_run : box11412_6_gram6_left.bind (run row11412Orientation.signs 4 0x765363a8a375a365) = box11412_6_gram7_run0 :=
  box11412_6_gram7_run0_eq

private def box11412_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram7_run0 0 0 6 7 (57588500386844) false).map Grid.toRows)
private def box11412_6_gram7_left : Option (Grid 12) := box11412_6_gram7_leftRows.map Grid.ofRows
private theorem box11412_6_gram7_left_eq : splitChild? row11412Orientation.signs box11412_6_gram7_run0 0 0 6 7 (57588500386844) false = box11412_6_gram7_left := by decide +kernel

private def box11412_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram7_run0 0 0 6 7 (57588500386844) true).map Grid.toRows)
private def box11412_6_gram7_right : Option (Grid 12) := box11412_6_gram7_rightRows.map Grid.ofRows
private theorem box11412_6_gram7_right_eq : splitChild? row11412Orientation.signs box11412_6_gram7_run0 0 0 6 7 (57588500386844) true = box11412_6_gram7_right := by decide +kernel

private def box11412_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram7_left.bind (run row11412Orientation.signs 2 0x60323276))).map Grid.toRows)
private def box11412_6_gram8_run0 : Option (Grid 12) := box11412_6_gram8_run0Rows.map Grid.ofRows
private theorem box11412_6_gram8_run0_eq : (box11412_6_gram7_left.bind (run row11412Orientation.signs 2 0x60323276)) = box11412_6_gram8_run0 := by decide +kernel

private theorem box11412_6_gram8_run : box11412_6_gram7_left.bind (run row11412Orientation.signs 2 0x60323276) = box11412_6_gram8_run0 :=
  box11412_6_gram8_run0_eq

private def box11412_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram8_run0 0 0 6 10 (138179019285479) false).map Grid.toRows)
private def box11412_6_gram8_left : Option (Grid 12) := box11412_6_gram8_leftRows.map Grid.ofRows
private theorem box11412_6_gram8_left_eq : splitChild? row11412Orientation.signs box11412_6_gram8_run0 0 0 6 10 (138179019285479) false = box11412_6_gram8_left := by decide +kernel

private def box11412_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram8_run0 0 0 6 10 (138179019285479) true).map Grid.toRows)
private def box11412_6_gram8_right : Option (Grid 12) := box11412_6_gram8_rightRows.map Grid.ofRows
private theorem box11412_6_gram8_right_eq : splitChild? row11412Orientation.signs box11412_6_gram8_run0 0 0 6 10 (138179019285479) true = box11412_6_gram8_right := by decide +kernel

private def box11412_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram8_left.bind (run row11412Orientation.signs 32 0x3291937192719731972193212130321092ba92b672a5a26591a421b3a183b173a1638163b372a271b2316130213063a860a8b376b276327676a5a365b1a4b15465a3a1835183a083b173a073b563a1638163613063a885a6b3765376a365657365a7))).map Grid.toRows)
private def box11412_6_gram9_run0 : Option (Grid 12) := box11412_6_gram9_run0Rows.map Grid.ofRows
private theorem box11412_6_gram9_run0_eq : (box11412_6_gram8_left.bind (run row11412Orientation.signs 32 0x3291937192719731972193212130321092ba92b672a5a26591a421b3a183b173a1638163b372a271b2316130213063a860a8b376b276327676a5a365b1a4b15465a3a1835183a083b173a073b563a1638163613063a885a6b3765376a365657365a7)) = box11412_6_gram9_run0 := by decide +kernel

private def box11412_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram9_run0.bind (run row11412Orientation.signs 17 0x3291937192719731972193212130321092ba92b672a5a26591a421b3a183b173a163))).map Grid.toRows)
private def box11412_6_gram9_run32 : Option (Grid 12) := box11412_6_gram9_run32Rows.map Grid.ofRows
private theorem box11412_6_gram9_run32_eq : (box11412_6_gram9_run0.bind (run row11412Orientation.signs 17 0x3291937192719731972193212130321092ba92b672a5a26591a421b3a183b173a163)) = box11412_6_gram9_run32 := by decide +kernel

private theorem box11412_6_gram9_run : box11412_6_gram8_left.bind (run row11412Orientation.signs 49 0x3291937192719731972193212130321092ba92b672a5a26591a421b3a183b173a1638163b372a271b2316130213063a860a8b376b276327676a5a365b1a4b15465a3a1835183a083b173a073b563a1638163613063a885a6b3765376a365657365a7) = box11412_6_gram9_run32 :=
  run_from_eq row11412Orientation.signs 32 17 0x3291937192719731972193212130321092ba92b672a5a26591a421b3a183b173a1638163b372a271b2316130213063a860a8b376b276327676a5a365b1a4b15465a3a1835183a083b173a073b563a1638163613063a885a6b3765376a365657365a7 box11412_6_gram9_run0_eq (box11412_6_gram9_run32_eq)

def box11412_6_gram9 : Tree 12 := .close 49 0x3291937192719731972193212130321092ba92b672a5a26591a421b3a183b173a1638163b372a271b2316130213063a860a8b376b276327676a5a365b1a4b15465a3a1835183a083b173a073b563a1638163613063a885a6b3765376a365657365a7
private theorem box11412_6_gram9_checked : box11412_6_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box11412_6_gram9_run (by decide +kernel)

private def box11412_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram8_right.bind (run row11412Orientation.signs 9 0x87a5b063a062613085a66083657396ba63a8))).map Grid.toRows)
private def box11412_6_gram10_run0 : Option (Grid 12) := box11412_6_gram10_run0Rows.map Grid.ofRows
private theorem box11412_6_gram10_run0_eq : (box11412_6_gram8_right.bind (run row11412Orientation.signs 9 0x87a5b063a062613085a66083657396ba63a8)) = box11412_6_gram10_run0 := by decide +kernel

private theorem box11412_6_gram10_run : box11412_6_gram8_right.bind (run row11412Orientation.signs 9 0x87a5b063a062613085a66083657396ba63a8) = box11412_6_gram10_run0 :=
  box11412_6_gram10_run0_eq

private def box11412_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram10_run0 0 0 6 7 (38826304236411) false).map Grid.toRows)
private def box11412_6_gram10_left : Option (Grid 12) := box11412_6_gram10_leftRows.map Grid.ofRows
private theorem box11412_6_gram10_left_eq : splitChild? row11412Orientation.signs box11412_6_gram10_run0 0 0 6 7 (38826304236411) false = box11412_6_gram10_left := by decide +kernel

private def box11412_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram10_run0 0 0 6 7 (38826304236411) true).map Grid.toRows)
private def box11412_6_gram10_right : Option (Grid 12) := box11412_6_gram10_rightRows.map Grid.ofRows
private theorem box11412_6_gram10_right_eq : splitChild? row11412Orientation.signs box11412_6_gram10_run0 0 0 6 7 (38826304236411) true = box11412_6_gram10_right := by decide +kernel

private def box11412_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram10_left.bind (run row11412Orientation.signs 32 0x615461b36532b1326132513264b132b1b4a1ba71b3212130321064b951a7a1b4b1a421b3a183a1638163b132613232b1b4a1b231b321b1a4a183a1638163b4a16170b154a18351837083a1638163b1326170b130517687a5b0a4b573a073b06370636032213085a7b576b376b27632768763))).map Grid.toRows)
private def box11412_6_gram11_run0 : Option (Grid 12) := box11412_6_gram11_run0Rows.map Grid.ofRows
private theorem box11412_6_gram11_run0_eq : (box11412_6_gram10_left.bind (run row11412Orientation.signs 32 0x615461b36532b1326132513264b132b1b4a1ba71b3212130321064b951a7a1b4b1a421b3a183a1638163b132613232b1b4a1b231b321b1a4a183a1638163b4a16170b154a18351837083a1638163b1326170b130517687a5b0a4b573a073b06370636032213085a7b576b376b27632768763)) = box11412_6_gram11_run0 := by decide +kernel

private def box11412_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram11_run0.bind (run row11412Orientation.signs 25 0x615461b36532b1326132513264b132b1b4a1ba71b3212130321064b951a7a1b4b1a421b3a183a1638163b132613232b1b4a1))).map Grid.toRows)
private def box11412_6_gram11_run32 : Option (Grid 12) := box11412_6_gram11_run32Rows.map Grid.ofRows
private theorem box11412_6_gram11_run32_eq : (box11412_6_gram11_run0.bind (run row11412Orientation.signs 25 0x615461b36532b1326132513264b132b1b4a1ba71b3212130321064b951a7a1b4b1a421b3a183a1638163b132613232b1b4a1)) = box11412_6_gram11_run32 := by decide +kernel

private theorem box11412_6_gram11_run : box11412_6_gram10_left.bind (run row11412Orientation.signs 57 0x615461b36532b1326132513264b132b1b4a1ba71b3212130321064b951a7a1b4b1a421b3a183a1638163b132613232b1b4a1b231b321b1a4a183a1638163b4a16170b154a18351837083a1638163b1326170b130517687a5b0a4b573a073b06370636032213085a7b576b376b27632768763) = box11412_6_gram11_run32 :=
  run_from_eq row11412Orientation.signs 32 25 0x615461b36532b1326132513264b132b1b4a1ba71b3212130321064b951a7a1b4b1a421b3a183a1638163b132613232b1b4a1b231b321b1a4a183a1638163b4a16170b154a18351837083a1638163b1326170b130517687a5b0a4b573a073b06370636032213085a7b576b376b27632768763 box11412_6_gram11_run0_eq (box11412_6_gram11_run32_eq)

def box11412_6_gram11 : Tree 12 := .close 57 0x615461b36532b1326132513264b132b1b4a1ba71b3212130321064b951a7a1b4b1a421b3a183a1638163b132613232b1b4a1b231b321b1a4a183a1638163b4a16170b154a18351837083a1638163b1326170b130517687a5b0a4b573a073b06370636032213085a7b576b376b27632768763
private theorem box11412_6_gram11_checked : box11412_6_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box11412_6_gram11_run (by decide +kernel)

private def box11412_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram10_right.bind (run row11412Orientation.signs 19 0xb1a4b154a1835183b563816351636532b1326132b1302130b3765376b2763276b0a4a0737063))).map Grid.toRows)
private def box11412_6_gram12_run0 : Option (Grid 12) := box11412_6_gram12_run0Rows.map Grid.ofRows
private theorem box11412_6_gram12_run0_eq : (box11412_6_gram10_right.bind (run row11412Orientation.signs 19 0xb1a4b154a1835183b563816351636532b1326132b1302130b3765376b2763276b0a4a0737063)) = box11412_6_gram12_run0 := by decide +kernel

private theorem box11412_6_gram12_run : box11412_6_gram10_right.bind (run row11412Orientation.signs 19 0xb1a4b154a1835183b563816351636532b1326132b1302130b3765376b2763276b0a4a0737063) = box11412_6_gram12_run0 :=
  box11412_6_gram12_run0_eq

def box11412_6_gram12 : Tree 12 := .close 19 0xb1a4b154a1835183b563816351636532b1326132b1302130b3765376b2763276b0a4a0737063
private theorem box11412_6_gram12_checked : box11412_6_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box11412_6_gram12_run (by decide +kernel)

def box11412_6_gram10 : Tree 12 := .split 9 0x87a5b063a062613085a66083657396ba63a8 6 7 (38826304236411) box11412_6_gram11 box11412_6_gram12
private theorem box11412_6_gram10_checked : box11412_6_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box11412_6_gram10_run box11412_6_gram10_left_eq box11412_6_gram10_right_eq box11412_6_gram11_checked box11412_6_gram12_checked

def box11412_6_gram8 : Tree 12 := .split 2 0x60323276 6 10 (138179019285479) box11412_6_gram9 box11412_6_gram10
private theorem box11412_6_gram8_checked : box11412_6_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box11412_6_gram8_run box11412_6_gram8_left_eq box11412_6_gram8_right_eq box11412_6_gram9_checked box11412_6_gram10_checked

private def box11412_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram7_right.bind (run row11412Orientation.signs 12 0x30414021213043ba42bab376b2763276a275a26565737263))).map Grid.toRows)
private def box11412_6_gram13_run0 : Option (Grid 12) := box11412_6_gram13_run0Rows.map Grid.ofRows
private theorem box11412_6_gram13_run0_eq : (box11412_6_gram7_right.bind (run row11412Orientation.signs 12 0x30414021213043ba42bab376b2763276a275a26565737263)) = box11412_6_gram13_run0 := by decide +kernel

private theorem box11412_6_gram13_run : box11412_6_gram7_right.bind (run row11412Orientation.signs 12 0x30414021213043ba42bab376b2763276a275a26565737263) = box11412_6_gram13_run0 :=
  box11412_6_gram13_run0_eq

def box11412_6_gram13 : Tree 12 := .close 12 0x30414021213043ba42bab376b2763276a275a26565737263
private theorem box11412_6_gram13_checked : box11412_6_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11412_6_gram13_run (by decide +kernel)

def box11412_6_gram7 : Tree 12 := .split 4 0x765363a8a375a365 6 7 (57588500386844) box11412_6_gram8 box11412_6_gram13
private theorem box11412_6_gram7_checked : box11412_6_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box11412_6_gram7_run box11412_6_gram7_left_eq box11412_6_gram7_right_eq box11412_6_gram8_checked box11412_6_gram13_checked

private def box11412_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram6_right.bind (run row11412Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11412_6_gram14_run0 : Option (Grid 12) := box11412_6_gram14_run0Rows.map Grid.ofRows
private theorem box11412_6_gram14_run0_eq : (box11412_6_gram6_right.bind (run row11412Orientation.signs 1 0xa376)) = box11412_6_gram14_run0 := by decide +kernel

private theorem box11412_6_gram14_run : box11412_6_gram6_right.bind (run row11412Orientation.signs 1 0xa376) = box11412_6_gram14_run0 :=
  box11412_6_gram14_run0_eq

private def box11412_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram14_run0 0 0 6 7 (53662422800717) false).map Grid.toRows)
private def box11412_6_gram14_left : Option (Grid 12) := box11412_6_gram14_leftRows.map Grid.ofRows
private theorem box11412_6_gram14_left_eq : splitChild? row11412Orientation.signs box11412_6_gram14_run0 0 0 6 7 (53662422800717) false = box11412_6_gram14_left := by decide +kernel

private def box11412_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram14_run0 0 0 6 7 (53662422800717) true).map Grid.toRows)
private def box11412_6_gram14_right : Option (Grid 12) := box11412_6_gram14_rightRows.map Grid.ofRows
private theorem box11412_6_gram14_right_eq : splitChild? row11412Orientation.signs box11412_6_gram14_run0 0 0 6 7 (53662422800717) true = box11412_6_gram14_right := by decide +kernel

private def box11412_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram14_left.bind (run row11412Orientation.signs 8 0x87a585a787a5a375213085a7827687a5))).map Grid.toRows)
private def box11412_6_gram15_run0 : Option (Grid 12) := box11412_6_gram15_run0Rows.map Grid.ofRows
private theorem box11412_6_gram15_run0_eq : (box11412_6_gram14_left.bind (run row11412Orientation.signs 8 0x87a585a787a5a375213085a7827687a5)) = box11412_6_gram15_run0 := by decide +kernel

private theorem box11412_6_gram15_run : box11412_6_gram14_left.bind (run row11412Orientation.signs 8 0x87a585a787a5a375213085a7827687a5) = box11412_6_gram15_run0 :=
  box11412_6_gram15_run0_eq

private def box11412_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram15_run0 0 0 6 10 (183642296086521) false).map Grid.toRows)
private def box11412_6_gram15_left : Option (Grid 12) := box11412_6_gram15_leftRows.map Grid.ofRows
private theorem box11412_6_gram15_left_eq : splitChild? row11412Orientation.signs box11412_6_gram15_run0 0 0 6 10 (183642296086521) false = box11412_6_gram15_left := by decide +kernel

private def box11412_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram15_run0 0 0 6 10 (183642296086521) true).map Grid.toRows)
private def box11412_6_gram15_right : Option (Grid 12) := box11412_6_gram15_rightRows.map Grid.ofRows
private theorem box11412_6_gram15_right_eq : splitChild? row11412Orientation.signs box11412_6_gram15_run0 0 0 6 10 (183642296086521) true = box11412_6_gram15_right := by decide +kernel

private def box11412_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram15_left.bind (run row11412Orientation.signs 5 0xa183817263a882a6a286))).map Grid.toRows)
private def box11412_6_gram16_run0 : Option (Grid 12) := box11412_6_gram16_run0Rows.map Grid.ofRows
private theorem box11412_6_gram16_run0_eq : (box11412_6_gram15_left.bind (run row11412Orientation.signs 5 0xa183817263a882a6a286)) = box11412_6_gram16_run0 := by decide +kernel

private theorem box11412_6_gram16_run : box11412_6_gram15_left.bind (run row11412Orientation.signs 5 0xa183817263a882a6a286) = box11412_6_gram16_run0 :=
  box11412_6_gram16_run0_eq

private def box11412_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram16_run0 0 0 6 7 (36863265443347) false).map Grid.toRows)
private def box11412_6_gram16_left : Option (Grid 12) := box11412_6_gram16_leftRows.map Grid.ofRows
private theorem box11412_6_gram16_left_eq : splitChild? row11412Orientation.signs box11412_6_gram16_run0 0 0 6 7 (36863265443347) false = box11412_6_gram16_left := by decide +kernel

private def box11412_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_6_gram16_run0 0 0 6 7 (36863265443347) true).map Grid.toRows)
private def box11412_6_gram16_right : Option (Grid 12) := box11412_6_gram16_rightRows.map Grid.ofRows
private theorem box11412_6_gram16_right_eq : splitChild? row11412Orientation.signs box11412_6_gram16_run0 0 0 6 7 (36863265443347) true = box11412_6_gram16_right := by decide +kernel

private def box11412_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram16_left.bind (run row11412Orientation.signs 32 0x91549563916393b265326132513232b1b231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b573817261722130b4a951a7ba76b576b376b2763276a17651766172))).map Grid.toRows)
private def box11412_6_gram17_run0 : Option (Grid 12) := box11412_6_gram17_run0Rows.map Grid.ofRows
private theorem box11412_6_gram17_run0_eq : (box11412_6_gram16_left.bind (run row11412Orientation.signs 32 0x91549563916393b265326132513232b1b231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b573817261722130b4a951a7ba76b576b376b2763276a17651766172)) = box11412_6_gram17_run0 := by decide +kernel

private def box11412_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram17_run0.bind (run row11412Orientation.signs 5 0x91549563916393b26532))).map Grid.toRows)
private def box11412_6_gram17_run32 : Option (Grid 12) := box11412_6_gram17_run32Rows.map Grid.ofRows
private theorem box11412_6_gram17_run32_eq : (box11412_6_gram17_run0.bind (run row11412Orientation.signs 5 0x91549563916393b26532)) = box11412_6_gram17_run32 := by decide +kernel

private theorem box11412_6_gram17_run : box11412_6_gram16_left.bind (run row11412Orientation.signs 37 0x91549563916393b265326132513232b1b231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b573817261722130b4a951a7ba76b576b376b2763276a17651766172) = box11412_6_gram17_run32 :=
  run_from_eq row11412Orientation.signs 32 5 0x91549563916393b265326132513232b1b231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b573817261722130b4a951a7ba76b576b376b2763276a17651766172 box11412_6_gram17_run0_eq (box11412_6_gram17_run32_eq)

def box11412_6_gram17 : Tree 12 := .close 37 0x91549563916393b265326132513232b1b231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b573817261722130b4a951a7ba76b576b376b2763276a17651766172
private theorem box11412_6_gram17_checked : box11412_6_gram17.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box11412_6_gram17_run (by decide +kernel)

private def box11412_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram16_right.bind (run row11412Orientation.signs 20 0xb0a4a083a073b062703260324031432043ba42bab4a963a8ba76b376a376b276a276327670838762))).map Grid.toRows)
private def box11412_6_gram18_run0 : Option (Grid 12) := box11412_6_gram18_run0Rows.map Grid.ofRows
private theorem box11412_6_gram18_run0_eq : (box11412_6_gram16_right.bind (run row11412Orientation.signs 20 0xb0a4a083a073b062703260324031432043ba42bab4a963a8ba76b376a376b276a276327670838762)) = box11412_6_gram18_run0 := by decide +kernel

private theorem box11412_6_gram18_run : box11412_6_gram16_right.bind (run row11412Orientation.signs 20 0xb0a4a083a073b062703260324031432043ba42bab4a963a8ba76b376a376b276a276327670838762) = box11412_6_gram18_run0 :=
  box11412_6_gram18_run0_eq

def box11412_6_gram18 : Tree 12 := .close 20 0xb0a4a083a073b062703260324031432043ba42bab4a963a8ba76b376a376b276a276327670838762
private theorem box11412_6_gram18_checked : box11412_6_gram18.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box11412_6_gram18_run (by decide +kernel)

def box11412_6_gram16 : Tree 12 := .split 5 0xa183817263a882a6a286 6 7 (36863265443347) box11412_6_gram17 box11412_6_gram18
private theorem box11412_6_gram16_checked : box11412_6_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box11412_6_gram16_run box11412_6_gram16_left_eq box11412_6_gram16_right_eq box11412_6_gram17_checked box11412_6_gram18_checked

private def box11412_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram15_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_6_gram19_run0 : Option (Grid 12) := box11412_6_gram19_run0Rows.map Grid.ofRows
private theorem box11412_6_gram19_run0_eq : (box11412_6_gram15_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_6_gram19_run0 := by decide +kernel

private theorem box11412_6_gram19_run : box11412_6_gram15_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_6_gram19_run0 :=
  box11412_6_gram19_run0_eq

def box11412_6_gram19 : Tree 12 := .close 1 0xa076
private theorem box11412_6_gram19_checked : box11412_6_gram19.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box11412_6_gram19_run (by decide +kernel)

def box11412_6_gram15 : Tree 12 := .split 8 0x87a585a787a5a375213085a7827687a5 6 10 (183642296086521) box11412_6_gram16 box11412_6_gram19
private theorem box11412_6_gram15_checked : box11412_6_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box11412_6_gram15_run box11412_6_gram15_left_eq box11412_6_gram15_right_eq box11412_6_gram16_checked box11412_6_gram19_checked

private def box11412_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_6_gram14_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_6_gram20_run0 : Option (Grid 12) := box11412_6_gram20_run0Rows.map Grid.ofRows
private theorem box11412_6_gram20_run0_eq : (box11412_6_gram14_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_6_gram20_run0 := by decide +kernel

private theorem box11412_6_gram20_run : box11412_6_gram14_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_6_gram20_run0 :=
  box11412_6_gram20_run0_eq

def box11412_6_gram20 : Tree 12 := .close 1 0xa076
private theorem box11412_6_gram20_checked : box11412_6_gram20.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box11412_6_gram20_run (by decide +kernel)

def box11412_6_gram14 : Tree 12 := .split 1 0xa376 6 7 (53662422800717) box11412_6_gram15 box11412_6_gram20
private theorem box11412_6_gram14_checked : box11412_6_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box11412_6_gram14_run box11412_6_gram14_left_eq box11412_6_gram14_right_eq box11412_6_gram15_checked box11412_6_gram20_checked

def box11412_6_gram6 : Tree 12 := .split 1 0x96ba 6 10 (160910657686000) box11412_6_gram7 box11412_6_gram14
private theorem box11412_6_gram6_checked : box11412_6_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_6_gram6_run box11412_6_gram6_left_eq box11412_6_gram6_right_eq box11412_6_gram7_checked box11412_6_gram14_checked

def box11412_6_gram0 : Tree 12 := .split 12 0x85a770326032327687537653645240316130b4a953766573 6 10 (115447380884958) box11412_6_gram1 box11412_6_gram6
private theorem box11412_6_gram0_checked : box11412_6_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_6_start = true :=
  Tree.checkToFrom_split_eq box11412_6_gram0_run box11412_6_gram0_left_eq box11412_6_gram0_right_eq box11412_6_gram1_checked box11412_6_gram6_checked

def box11412_6 : CoherenceTree 12 := .box box11412_6_gram0

theorem box11412_6_checked : box11412_6.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11412_6_gram0)
    box11412_6_start_eq box11412_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
