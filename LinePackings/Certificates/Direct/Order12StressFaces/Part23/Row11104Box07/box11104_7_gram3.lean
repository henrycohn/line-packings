module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07.Bounds

/-! # Gram checks for row 11104 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_7_gram3_run : box11104_7_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_7_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_7_gram2_left

private def box11104_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram2_left 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11104_7_gram3_left : Option (Grid 12) := box11104_7_gram3_leftRows.map Grid.ofRows
private theorem box11104_7_gram3_left_eq : splitChild? row11104Orientation.signs box11104_7_gram2_left 0 0 3 4 (61666581357052) false = box11104_7_gram3_left := by decide +kernel

private def box11104_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram2_left 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11104_7_gram3_right : Option (Grid 12) := box11104_7_gram3_rightRows.map Grid.ofRows
private theorem box11104_7_gram3_right_eq : splitChild? row11104Orientation.signs box11104_7_gram2_left 0 0 3 4 (61666581357052) true = box11104_7_gram3_right := by decide +kernel

private theorem box11104_7_gram4_run : box11104_7_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_7_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_7_gram3_left

private def box11104_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram3_left 0 0 3 6 (44121446363749) false).map Grid.toRows)
private def box11104_7_gram4_left : Option (Grid 12) := box11104_7_gram4_leftRows.map Grid.ofRows
private theorem box11104_7_gram4_left_eq : splitChild? row11104Orientation.signs box11104_7_gram3_left 0 0 3 6 (44121446363749) false = box11104_7_gram4_left := by decide +kernel

private def box11104_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram3_left 0 0 3 6 (44121446363749) true).map Grid.toRows)
private def box11104_7_gram4_right : Option (Grid 12) := box11104_7_gram4_rightRows.map Grid.ofRows
private theorem box11104_7_gram4_right_eq : splitChild? row11104Orientation.signs box11104_7_gram3_left 0 0 3 6 (44121446363749) true = box11104_7_gram4_right := by decide +kernel

private def box11104_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram4_left.bind (run row11104Orientation.signs 27 0x21632130321021632130321021632130321021632130321021633210216321303210216332602140a3b7b39793647063406360326031))).map Grid.toRows)
private def box11104_7_gram5_run0 : Option (Grid 12) := box11104_7_gram5_run0Rows.map Grid.ofRows
private theorem box11104_7_gram5_run0_eq : (box11104_7_gram4_left.bind (run row11104Orientation.signs 27 0x21632130321021632130321021632130321021632130321021633210216321303210216332602140a3b7b39793647063406360326031)) = box11104_7_gram5_run0 := by decide +kernel

private theorem box11104_7_gram5_run : box11104_7_gram4_left.bind (run row11104Orientation.signs 27 0x21632130321021632130321021632130321021632130321021633210216321303210216332602140a3b7b39793647063406360326031) = box11104_7_gram5_run0 :=
  box11104_7_gram5_run0_eq

private def box11104_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram5_run0 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11104_7_gram5_left : Option (Grid 12) := box11104_7_gram5_leftRows.map Grid.ofRows
private theorem box11104_7_gram5_left_eq : splitChild? row11104Orientation.signs box11104_7_gram5_run0 0 0 3 4 (41406591414916) false = box11104_7_gram5_left := by decide +kernel

private def box11104_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram5_run0 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11104_7_gram5_right : Option (Grid 12) := box11104_7_gram5_rightRows.map Grid.ofRows
private theorem box11104_7_gram5_right_eq : splitChild? row11104Orientation.signs box11104_7_gram5_run0 0 0 3 4 (41406591414916) true = box11104_7_gram5_right := by decide +kernel

private def box11104_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram5_left.bind (run row11104Orientation.signs 32 0x5342324054ba53b8b597b3a5b5a475a4b584a764a364b48354634263a6539543653275617461a34184903240743054bab59775a4b584a154b483546342634063845395439043653275619031603174303210a3b7b39793649164548375637463546351632163406391436143214365329341634140313210))).map Grid.toRows)
private def box11104_7_gram6_run0 : Option (Grid 12) := box11104_7_gram6_run0Rows.map Grid.ofRows
private theorem box11104_7_gram6_run0_eq : (box11104_7_gram5_left.bind (run row11104Orientation.signs 32 0x5342324054ba53b8b597b3a5b5a475a4b584a764a364b48354634263a6539543653275617461a34184903240743054bab59775a4b584a154b483546342634063845395439043653275619031603174303210a3b7b39793649164548375637463546351632163406391436143214365329341634140313210)) = box11104_7_gram6_run0 := by decide +kernel

private def box11104_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram6_run0.bind (run row11104Orientation.signs 28 0x5342324054ba53b8b597b3a5b5a475a4b584a764a364b48354634263a6539543653275617461a34184903240743054bab59775a4b584a154))).map Grid.toRows)
private def box11104_7_gram6_run32 : Option (Grid 12) := box11104_7_gram6_run32Rows.map Grid.ofRows
private theorem box11104_7_gram6_run32_eq : (box11104_7_gram6_run0.bind (run row11104Orientation.signs 28 0x5342324054ba53b8b597b3a5b5a475a4b584a764a364b48354634263a6539543653275617461a34184903240743054bab59775a4b584a154)) = box11104_7_gram6_run32 := by decide +kernel

private theorem box11104_7_gram6_run : box11104_7_gram5_left.bind (run row11104Orientation.signs 60 0x5342324054ba53b8b597b3a5b5a475a4b584a764a364b48354634263a6539543653275617461a34184903240743054bab59775a4b584a154b483546342634063845395439043653275619031603174303210a3b7b39793649164548375637463546351632163406391436143214365329341634140313210) = box11104_7_gram6_run32 :=
  run_from_eq row11104Orientation.signs 32 28 0x5342324054ba53b8b597b3a5b5a475a4b584a764a364b48354634263a6539543653275617461a34184903240743054bab59775a4b584a154b483546342634063845395439043653275619031603174303210a3b7b39793649164548375637463546351632163406391436143214365329341634140313210 box11104_7_gram6_run0_eq (box11104_7_gram6_run32_eq)

def box11104_7_gram6 : Tree 12 := .close 60 0x5342324054ba53b8b597b3a5b5a475a4b584a764a364b48354634263a6539543653275617461a34184903240743054bab59775a4b584a154b483546342634063845395439043653275619031603174303210a3b7b39793649164548375637463546351632163406391436143214365329341634140313210
private theorem box11104_7_gram6_checked : box11104_7_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11104_7_gram6_run (by decide +kernel)

private def box11104_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram5_right.bind (run row11104Orientation.signs 20 0xa3b7b3a5b584a764a3645463a653653232407430a3b7b397a36493644263a6536532a34140313210))).map Grid.toRows)
private def box11104_7_gram7_run0 : Option (Grid 12) := box11104_7_gram7_run0Rows.map Grid.ofRows
private theorem box11104_7_gram7_run0_eq : (box11104_7_gram5_right.bind (run row11104Orientation.signs 20 0xa3b7b3a5b584a764a3645463a653653232407430a3b7b397a36493644263a6536532a34140313210)) = box11104_7_gram7_run0 := by decide +kernel

private theorem box11104_7_gram7_run : box11104_7_gram5_right.bind (run row11104Orientation.signs 20 0xa3b7b3a5b584a764a3645463a653653232407430a3b7b397a36493644263a6536532a34140313210) = box11104_7_gram7_run0 :=
  box11104_7_gram7_run0_eq

def box11104_7_gram7 : Tree 12 := .close 20 0xa3b7b3a5b584a764a3645463a653653232407430a3b7b397a36493644263a6536532a34140313210
private theorem box11104_7_gram7_checked : box11104_7_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram7_run (by decide +kernel)

def box11104_7_gram5 : Tree 12 := .split 27 0x21632130321021632130321021632130321021632130321021633210216321303210216332602140a3b7b39793647063406360326031 3 4 (41406591414916) box11104_7_gram6 box11104_7_gram7
private theorem box11104_7_gram5_checked : box11104_7_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram5_run box11104_7_gram5_left_eq box11104_7_gram5_right_eq box11104_7_gram6_checked box11104_7_gram7_checked

private theorem box11104_7_gram8_run : box11104_7_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_7_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_7_gram4_right

private def box11104_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram4_right 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11104_7_gram8_left : Option (Grid 12) := box11104_7_gram8_leftRows.map Grid.ofRows
private theorem box11104_7_gram8_left_eq : splitChild? row11104Orientation.signs box11104_7_gram4_right 0 0 3 4 (41406591414916) false = box11104_7_gram8_left := by decide +kernel

private def box11104_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram4_right 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11104_7_gram8_right : Option (Grid 12) := box11104_7_gram8_rightRows.map Grid.ofRows
private theorem box11104_7_gram8_right_eq : splitChild? row11104Orientation.signs box11104_7_gram4_right 0 0 3 4 (41406591414916) true = box11104_7_gram8_right := by decide +kernel

private def box11104_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram8_left.bind (run row11104Orientation.signs 11 0x756265323260726360313240548365436043a3414031))).map Grid.toRows)
private def box11104_7_gram9_run0 : Option (Grid 12) := box11104_7_gram9_run0Rows.map Grid.ofRows
private theorem box11104_7_gram9_run0_eq : (box11104_7_gram8_left.bind (run row11104Orientation.signs 11 0x756265323260726360313240548365436043a3414031)) = box11104_7_gram9_run0 := by decide +kernel

private theorem box11104_7_gram9_run : box11104_7_gram8_left.bind (run row11104Orientation.signs 11 0x756265323260726360313240548365436043a3414031) = box11104_7_gram9_run0 :=
  box11104_7_gram9_run0_eq

private def box11104_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram9_run0 0 0 3 6 (55608868809233) false).map Grid.toRows)
private def box11104_7_gram9_left : Option (Grid 12) := box11104_7_gram9_leftRows.map Grid.ofRows
private theorem box11104_7_gram9_left_eq : splitChild? row11104Orientation.signs box11104_7_gram9_run0 0 0 3 6 (55608868809233) false = box11104_7_gram9_left := by decide +kernel

private def box11104_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram9_run0 0 0 3 6 (55608868809233) true).map Grid.toRows)
private def box11104_7_gram9_right : Option (Grid 12) := box11104_7_gram9_rightRows.map Grid.ofRows
private theorem box11104_7_gram9_right_eq : splitChild? row11104Orientation.signs box11104_7_gram9_run0 0 0 3 6 (55608868809233) true = box11104_7_gram9_right := by decide +kernel

private def box11104_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram9_left.bind (run row11104Orientation.signs 28 0xa764a75454a37563a6537561a361a37675a4a674a1547463546365323240743042635163406360313240a394936442637063406361436031))).map Grid.toRows)
private def box11104_7_gram10_run0 : Option (Grid 12) := box11104_7_gram10_run0Rows.map Grid.ofRows
private theorem box11104_7_gram10_run0_eq : (box11104_7_gram9_left.bind (run row11104Orientation.signs 28 0xa764a75454a37563a6537561a361a37675a4a674a1547463546365323240743042635163406360313240a394936442637063406361436031)) = box11104_7_gram10_run0 := by decide +kernel

private theorem box11104_7_gram10_run : box11104_7_gram9_left.bind (run row11104Orientation.signs 28 0xa764a75454a37563a6537561a361a37675a4a674a1547463546365323240743042635163406360313240a394936442637063406361436031) = box11104_7_gram10_run0 :=
  box11104_7_gram10_run0_eq

def box11104_7_gram10 : Tree 12 := .close 28 0xa764a75454a37563a6537561a361a37675a4a674a1547463546365323240743042635163406360313240a394936442637063406361436031
private theorem box11104_7_gram10_checked : box11104_7_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box11104_7_gram10_run (by decide +kernel)

private def box11104_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram9_right.bind (run row11104Orientation.signs 23 0xa25454a3a243a36142a5a365a1645463a643a24365323260a376a674746342636031326074307063614360436031))).map Grid.toRows)
private def box11104_7_gram11_run0 : Option (Grid 12) := box11104_7_gram11_run0Rows.map Grid.ofRows
private theorem box11104_7_gram11_run0_eq : (box11104_7_gram9_right.bind (run row11104Orientation.signs 23 0xa25454a3a243a36142a5a365a1645463a643a24365323260a376a674746342636031326074307063614360436031)) = box11104_7_gram11_run0 := by decide +kernel

private theorem box11104_7_gram11_run : box11104_7_gram9_right.bind (run row11104Orientation.signs 23 0xa25454a3a243a36142a5a365a1645463a643a24365323260a376a674746342636031326074307063614360436031) = box11104_7_gram11_run0 :=
  box11104_7_gram11_run0_eq

def box11104_7_gram11 : Tree 12 := .close 23 0xa25454a3a243a36142a5a365a1645463a643a24365323260a376a674746342636031326074307063614360436031
private theorem box11104_7_gram11_checked : box11104_7_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram11_run (by decide +kernel)

def box11104_7_gram9 : Tree 12 := .split 11 0x756265323260726360313240548365436043a3414031 3 6 (55608868809233) box11104_7_gram10 box11104_7_gram11
private theorem box11104_7_gram9_checked : box11104_7_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram9_run box11104_7_gram9_left_eq box11104_7_gram9_right_eq box11104_7_gram10_checked box11104_7_gram11_checked

private def box11104_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram8_right.bind (run row11104Orientation.signs 23 0xa253a243a37642a5a674a274a764a3647463546372634263a653653232407430a3b7b397936470636043a3414031))).map Grid.toRows)
private def box11104_7_gram12_run0 : Option (Grid 12) := box11104_7_gram12_run0Rows.map Grid.ofRows
private theorem box11104_7_gram12_run0_eq : (box11104_7_gram8_right.bind (run row11104Orientation.signs 23 0xa253a243a37642a5a674a274a764a3647463546372634263a653653232407430a3b7b397936470636043a3414031)) = box11104_7_gram12_run0 := by decide +kernel

private theorem box11104_7_gram12_run : box11104_7_gram8_right.bind (run row11104Orientation.signs 23 0xa253a243a37642a5a674a274a764a3647463546372634263a653653232407430a3b7b397936470636043a3414031) = box11104_7_gram12_run0 :=
  box11104_7_gram12_run0_eq

def box11104_7_gram12 : Tree 12 := .close 23 0xa253a243a37642a5a674a274a764a3647463546372634263a653653232407430a3b7b397936470636043a3414031
private theorem box11104_7_gram12_checked : box11104_7_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram12_run (by decide +kernel)

def box11104_7_gram8 : Tree 12 := .split 0 0x0 3 4 (41406591414916) box11104_7_gram9 box11104_7_gram12
private theorem box11104_7_gram8_checked : box11104_7_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_7_gram8_run box11104_7_gram8_left_eq box11104_7_gram8_right_eq box11104_7_gram9_checked box11104_7_gram12_checked

def box11104_7_gram4 : Tree 12 := .split 0 0x0 3 6 (44121446363749) box11104_7_gram5 box11104_7_gram8
private theorem box11104_7_gram4_checked : box11104_7_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram4_run box11104_7_gram4_left_eq box11104_7_gram4_right_eq box11104_7_gram5_checked box11104_7_gram8_checked

private def box11104_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram3_right.bind (run row11104Orientation.signs 5 0x21303240a342a3414031))).map Grid.toRows)
private def box11104_7_gram13_run0 : Option (Grid 12) := box11104_7_gram13_run0Rows.map Grid.ofRows
private theorem box11104_7_gram13_run0_eq : (box11104_7_gram3_right.bind (run row11104Orientation.signs 5 0x21303240a342a3414031)) = box11104_7_gram13_run0 := by decide +kernel

private theorem box11104_7_gram13_run : box11104_7_gram3_right.bind (run row11104Orientation.signs 5 0x21303240a342a3414031) = box11104_7_gram13_run0 :=
  box11104_7_gram13_run0_eq

private def box11104_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram13_run0 0 0 3 6 (44121446363749) false).map Grid.toRows)
private def box11104_7_gram13_left : Option (Grid 12) := box11104_7_gram13_leftRows.map Grid.ofRows
private theorem box11104_7_gram13_left_eq : splitChild? row11104Orientation.signs box11104_7_gram13_run0 0 0 3 6 (44121446363749) false = box11104_7_gram13_left := by decide +kernel

private def box11104_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram13_run0 0 0 3 6 (44121446363749) true).map Grid.toRows)
private def box11104_7_gram13_right : Option (Grid 12) := box11104_7_gram13_rightRows.map Grid.ofRows
private theorem box11104_7_gram13_right_eq : splitChild? row11104Orientation.signs box11104_7_gram13_run0 0 0 3 6 (44121446363749) true = box11104_7_gram13_right := by decide +kernel

private def box11104_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram13_left.bind (run row11104Orientation.signs 28 0xa253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a3b7b397a265936475637063a65365326031))).map Grid.toRows)
private def box11104_7_gram14_run0 : Option (Grid 12) := box11104_7_gram14_run0Rows.map Grid.ofRows
private theorem box11104_7_gram14_run0_eq : (box11104_7_gram13_left.bind (run row11104Orientation.signs 28 0xa253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a3b7b397a265936475637063a65365326031)) = box11104_7_gram14_run0 := by decide +kernel

private theorem box11104_7_gram14_run : box11104_7_gram13_left.bind (run row11104Orientation.signs 28 0xa253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a3b7b397a265936475637063a65365326031) = box11104_7_gram14_run0 :=
  box11104_7_gram14_run0_eq

private def box11104_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram14_run0 0 0 3 4 (81926571299188) false).map Grid.toRows)
private def box11104_7_gram14_left : Option (Grid 12) := box11104_7_gram14_leftRows.map Grid.ofRows
private theorem box11104_7_gram14_left_eq : splitChild? row11104Orientation.signs box11104_7_gram14_run0 0 0 3 4 (81926571299188) false = box11104_7_gram14_left := by decide +kernel

private def box11104_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_7_gram14_run0 0 0 3 4 (81926571299188) true).map Grid.toRows)
private def box11104_7_gram14_right : Option (Grid 12) := box11104_7_gram14_rightRows.map Grid.ofRows
private theorem box11104_7_gram14_right_eq : splitChild? row11104Orientation.signs box11104_7_gram14_run0 0 0 3 4 (81926571299188) true = box11104_7_gram14_right := by decide +kernel

private def box11104_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram14_left.bind (run row11104Orientation.signs 25 0xa263a653a253a643a352a3426532a2403240a3b7a097a76442637063a653a25390436043a342a04265329041403132407430))).map Grid.toRows)
private def box11104_7_gram15_run0 : Option (Grid 12) := box11104_7_gram15_run0Rows.map Grid.ofRows
private theorem box11104_7_gram15_run0_eq : (box11104_7_gram14_left.bind (run row11104Orientation.signs 25 0xa263a653a253a643a352a3426532a2403240a3b7a097a76442637063a653a25390436043a342a04265329041403132407430)) = box11104_7_gram15_run0 := by decide +kernel

private theorem box11104_7_gram15_run : box11104_7_gram14_left.bind (run row11104Orientation.signs 25 0xa263a653a253a643a352a3426532a2403240a3b7a097a76442637063a653a25390436043a342a04265329041403132407430) = box11104_7_gram15_run0 :=
  box11104_7_gram15_run0_eq

def box11104_7_gram15 : Tree 12 := .close 25 0xa263a653a253a643a352a3426532a2403240a3b7a097a76442637063a653a25390436043a342a04265329041403132407430
private theorem box11104_7_gram15_checked : box11104_7_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box11104_7_gram15_run (by decide +kernel)

private def box11104_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram14_right.bind (run row11104Orientation.signs 32 0xb598b9a7b5a795a7b59797a675a4a964a764956454a35463a653a643a352a34265327561a340a24032407430a09751637063a253614390436043a342a0429041423140313240))).map Grid.toRows)
private def box11104_7_gram16_run0 : Option (Grid 12) := box11104_7_gram16_run0Rows.map Grid.ofRows
private theorem box11104_7_gram16_run0_eq : (box11104_7_gram14_right.bind (run row11104Orientation.signs 32 0xb598b9a7b5a795a7b59797a675a4a964a764956454a35463a653a643a352a34265327561a340a24032407430a09751637063a253614390436043a342a0429041423140313240)) = box11104_7_gram16_run0 := by decide +kernel

private def box11104_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram16_run0.bind (run row11104Orientation.signs 3 0xb598b9a7b5a7))).map Grid.toRows)
private def box11104_7_gram16_run32 : Option (Grid 12) := box11104_7_gram16_run32Rows.map Grid.ofRows
private theorem box11104_7_gram16_run32_eq : (box11104_7_gram16_run0.bind (run row11104Orientation.signs 3 0xb598b9a7b5a7)) = box11104_7_gram16_run32 := by decide +kernel

private theorem box11104_7_gram16_run : box11104_7_gram14_right.bind (run row11104Orientation.signs 35 0xb598b9a7b5a795a7b59797a675a4a964a764956454a35463a653a643a352a34265327561a340a24032407430a09751637063a253614390436043a342a0429041423140313240) = box11104_7_gram16_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0xb598b9a7b5a795a7b59797a675a4a964a764956454a35463a653a643a352a34265327561a340a24032407430a09751637063a253614390436043a342a0429041423140313240 box11104_7_gram16_run0_eq (box11104_7_gram16_run32_eq)

def box11104_7_gram16 : Tree 12 := .close 35 0xb598b9a7b5a795a7b59797a675a4a964a764956454a35463a653a643a352a34265327561a340a24032407430a09751637063a253614390436043a342a0429041423140313240
private theorem box11104_7_gram16_checked : box11104_7_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram16_run (by decide +kernel)

def box11104_7_gram14 : Tree 12 := .split 28 0xa253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a342a253a3b7b397a265936475637063a65365326031 3 4 (81926571299188) box11104_7_gram15 box11104_7_gram16
private theorem box11104_7_gram14_checked : box11104_7_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram14_run box11104_7_gram14_left_eq box11104_7_gram14_right_eq box11104_7_gram15_checked box11104_7_gram16_checked

private def box11104_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram13_right.bind (run row11104Orientation.signs 32 0xa372a342a7b9a964a653a253a643a243a372a342a732a376a653a253a342a732a376a653a253a342a732a376a653a253a342a376a653a253a342a376a653a253a342a253a342a253a2657263a6536532))).map Grid.toRows)
private def box11104_7_gram17_run0 : Option (Grid 12) := box11104_7_gram17_run0Rows.map Grid.ofRows
private theorem box11104_7_gram17_run0_eq : (box11104_7_gram13_right.bind (run row11104Orientation.signs 32 0xa372a342a7b9a964a653a253a643a243a372a342a732a376a653a253a342a732a376a653a253a342a732a376a653a253a342a376a653a253a342a376a653a253a342a253a342a253a2657263a6536532)) = box11104_7_gram17_run0 := by decide +kernel

private def box11104_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_7_gram17_run0.bind (run row11104Orientation.signs 8 0xa372a342a7b9a964a653a253a643a243))).map Grid.toRows)
private def box11104_7_gram17_run32 : Option (Grid 12) := box11104_7_gram17_run32Rows.map Grid.ofRows
private theorem box11104_7_gram17_run32_eq : (box11104_7_gram17_run0.bind (run row11104Orientation.signs 8 0xa372a342a7b9a964a653a253a643a243)) = box11104_7_gram17_run32 := by decide +kernel

private theorem box11104_7_gram17_run : box11104_7_gram13_right.bind (run row11104Orientation.signs 40 0xa372a342a7b9a964a653a253a643a243a372a342a732a376a653a253a342a732a376a653a253a342a732a376a653a253a342a376a653a253a342a376a653a253a342a253a342a253a2657263a6536532) = box11104_7_gram17_run32 :=
  run_from_eq row11104Orientation.signs 32 8 0xa372a342a7b9a964a653a253a643a243a372a342a732a376a653a253a342a732a376a653a253a342a732a376a653a253a342a376a653a253a342a376a653a253a342a253a342a253a2657263a6536532 box11104_7_gram17_run0_eq (box11104_7_gram17_run32_eq)

def box11104_7_gram17 : Tree 12 := .close 40 0xa372a342a7b9a964a653a253a643a243a372a342a732a376a653a253a342a732a376a653a253a342a732a376a653a253a342a376a653a253a342a376a653a253a342a253a342a253a2657263a6536532
private theorem box11104_7_gram17_checked : box11104_7_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box11104_7_gram17_run (by decide +kernel)

def box11104_7_gram13 : Tree 12 := .split 5 0x21303240a342a3414031 3 6 (44121446363749) box11104_7_gram14 box11104_7_gram17
private theorem box11104_7_gram13_checked : box11104_7_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_7_gram13_run box11104_7_gram13_left_eq box11104_7_gram13_right_eq box11104_7_gram14_checked box11104_7_gram17_checked

def box11104_7_gram3 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11104_7_gram4 box11104_7_gram13
theorem box11104_7_gram3_checked : box11104_7_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_7_gram3_run box11104_7_gram3_left_eq box11104_7_gram3_right_eq box11104_7_gram4_checked box11104_7_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
