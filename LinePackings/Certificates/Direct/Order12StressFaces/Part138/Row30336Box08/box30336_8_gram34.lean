module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.Bounds

/-! # Gram checks for row 30336 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram6_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487))).map Grid.toRows)
private def box30336_8_gram34_run0 : Option (Grid 12) := box30336_8_gram34_run0Rows.map Grid.ofRows
private theorem box30336_8_gram34_run0_eq : (box30336_8_gram6_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487)) = box30336_8_gram34_run0 := by decide +kernel

private theorem box30336_8_gram34_run : box30336_8_gram6_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487) = box30336_8_gram34_run0 :=
  box30336_8_gram34_run0_eq

private def box30336_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram34_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box30336_8_gram34_left : Option (Grid 12) := box30336_8_gram34_leftRows.map Grid.ofRows
private theorem box30336_8_gram34_left_eq : splitChild? row30336Orientation.signs box30336_8_gram34_run0 0 0 4 7 (-68451477373796) false = box30336_8_gram34_left := by decide +kernel

private def box30336_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram34_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box30336_8_gram34_right : Option (Grid 12) := box30336_8_gram34_rightRows.map Grid.ofRows
private theorem box30336_8_gram34_right_eq : splitChild? row30336Orientation.signs box30336_8_gram34_run0 0 0 4 7 (-68451477373796) true = box30336_8_gram34_right := by decide +kernel

private def box30336_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram34_left.bind (run row30336Orientation.signs 15 0x76a872a67286a87676a8a197b38787a682a671a4a694a197648771b4a974))).map Grid.toRows)
private def box30336_8_gram35_run0 : Option (Grid 12) := box30336_8_gram35_run0Rows.map Grid.ofRows
private theorem box30336_8_gram35_run0_eq : (box30336_8_gram34_left.bind (run row30336Orientation.signs 15 0x76a872a67286a87676a8a197b38787a682a671a4a694a197648771b4a974)) = box30336_8_gram35_run0 := by decide +kernel

private theorem box30336_8_gram35_run : box30336_8_gram34_left.bind (run row30336Orientation.signs 15 0x76a872a67286a87676a8a197b38787a682a671a4a694a197648771b4a974) = box30336_8_gram35_run0 :=
  box30336_8_gram35_run0_eq

private def box30336_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram35_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box30336_8_gram35_left : Option (Grid 12) := box30336_8_gram35_leftRows.map Grid.ofRows
private theorem box30336_8_gram35_left_eq : splitChild? row30336Orientation.signs box30336_8_gram35_run0 0 0 4 7 (-91561698861648) false = box30336_8_gram35_left := by decide +kernel

private def box30336_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram35_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box30336_8_gram35_right : Option (Grid 12) := box30336_8_gram35_rightRows.map Grid.ofRows
private theorem box30336_8_gram35_right_eq : splitChild? row30336Orientation.signs box30336_8_gram35_run0 0 0 4 7 (-91561698861648) true = box30336_8_gram35_right := by decide +kernel

private def box30336_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram35_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_8_gram36_run0 : Option (Grid 12) := box30336_8_gram36_run0Rows.map Grid.ofRows
private theorem box30336_8_gram36_run0_eq : (box30336_8_gram35_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_8_gram36_run0 := by decide +kernel

private theorem box30336_8_gram36_run : box30336_8_gram35_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_8_gram36_run0 :=
  box30336_8_gram36_run0_eq

def box30336_8_gram36 : Tree 12 := .close 1 0x8074
private theorem box30336_8_gram36_checked : box30336_8_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram36_run (by decide +kernel)

private def box30336_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram35_right.bind (run row30336Orientation.signs 32 0x72a82176827372a88273321072a82176827372a88273321072a821768273321072a821768273321072a821768273321072a82176827372a882733210217661848174617431b771a4))).map Grid.toRows)
private def box30336_8_gram37_run0 : Option (Grid 12) := box30336_8_gram37_run0Rows.map Grid.ofRows
private theorem box30336_8_gram37_run0_eq : (box30336_8_gram35_right.bind (run row30336Orientation.signs 32 0x72a82176827372a88273321072a82176827372a88273321072a821768273321072a821768273321072a821768273321072a82176827372a882733210217661848174617431b771a4)) = box30336_8_gram37_run0 := by decide +kernel

private def box30336_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram37_run0.bind (run row30336Orientation.signs 4 0x72a82176827372a8))).map Grid.toRows)
private def box30336_8_gram37_run32 : Option (Grid 12) := box30336_8_gram37_run32Rows.map Grid.ofRows
private theorem box30336_8_gram37_run32_eq : (box30336_8_gram37_run0.bind (run row30336Orientation.signs 4 0x72a82176827372a8)) = box30336_8_gram37_run32 := by decide +kernel

private theorem box30336_8_gram37_run : box30336_8_gram35_right.bind (run row30336Orientation.signs 36 0x72a82176827372a88273321072a82176827372a88273321072a821768273321072a821768273321072a821768273321072a82176827372a882733210217661848174617431b771a4) = box30336_8_gram37_run32 :=
  run_from_eq row30336Orientation.signs 32 4 0x72a82176827372a88273321072a82176827372a88273321072a821768273321072a821768273321072a821768273321072a82176827372a882733210217661848174617431b771a4 box30336_8_gram37_run0_eq (box30336_8_gram37_run32_eq)

private def box30336_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram37_run32 0 0 7 8 (134173314018318) false).map Grid.toRows)
private def box30336_8_gram37_left : Option (Grid 12) := box30336_8_gram37_leftRows.map Grid.ofRows
private theorem box30336_8_gram37_left_eq : splitChild? row30336Orientation.signs box30336_8_gram37_run32 0 0 7 8 (134173314018318) false = box30336_8_gram37_left := by decide +kernel

private def box30336_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram37_run32 0 0 7 8 (134173314018318) true).map Grid.toRows)
private def box30336_8_gram37_right : Option (Grid 12) := box30336_8_gram37_rightRows.map Grid.ofRows
private theorem box30336_8_gram37_right_eq : splitChild? row30336Orientation.signs box30336_8_gram37_run32 0 0 7 8 (134173314018318) true = box30336_8_gram37_right := by decide +kernel

private def box30336_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram37_left.bind (run row30336Orientation.signs 22 0x3120328721747283321072a8428782a672a64286a876217682732130321076a872a831b7b387217682733210))).map Grid.toRows)
private def box30336_8_gram38_run0 : Option (Grid 12) := box30336_8_gram38_run0Rows.map Grid.ofRows
private theorem box30336_8_gram38_run0_eq : (box30336_8_gram37_left.bind (run row30336Orientation.signs 22 0x3120328721747283321072a8428782a672a64286a876217682732130321076a872a831b7b387217682733210)) = box30336_8_gram38_run0 := by decide +kernel

private theorem box30336_8_gram38_run : box30336_8_gram37_left.bind (run row30336Orientation.signs 22 0x3120328721747283321072a8428782a672a64286a876217682732130321076a872a831b7b387217682733210) = box30336_8_gram38_run0 :=
  box30336_8_gram38_run0_eq

def box30336_8_gram38 : Tree 12 := .close 22 0x3120328721747283321072a8428782a672a64286a876217682732130321076a872a831b7b387217682733210
private theorem box30336_8_gram38_checked : box30336_8_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram38_run (by decide +kernel)

private def box30336_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram37_right.bind (run row30336Orientation.signs 1 0x7684))).map Grid.toRows)
private def box30336_8_gram39_run0 : Option (Grid 12) := box30336_8_gram39_run0Rows.map Grid.ofRows
private theorem box30336_8_gram39_run0_eq : (box30336_8_gram37_right.bind (run row30336Orientation.signs 1 0x7684)) = box30336_8_gram39_run0 := by decide +kernel

private theorem box30336_8_gram39_run : box30336_8_gram37_right.bind (run row30336Orientation.signs 1 0x7684) = box30336_8_gram39_run0 :=
  box30336_8_gram39_run0_eq

def box30336_8_gram39 : Tree 12 := .close 1 0x7684
private theorem box30336_8_gram39_checked : box30336_8_gram39.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram39_run (by decide +kernel)

def box30336_8_gram37 : Tree 12 := .split 36 0x72a82176827372a88273321072a82176827372a88273321072a821768273321072a821768273321072a821768273321072a82176827372a882733210217661848174617431b771a4 7 8 (134173314018318) box30336_8_gram38 box30336_8_gram39
private theorem box30336_8_gram37_checked : box30336_8_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box30336_8_gram37_run box30336_8_gram37_left_eq box30336_8_gram37_right_eq box30336_8_gram38_checked box30336_8_gram39_checked

def box30336_8_gram35 : Tree 12 := .split 15 0x76a872a67286a87676a8a197b38787a682a671a4a694a197648771b4a974 4 7 (-91561698861648) box30336_8_gram36 box30336_8_gram37
private theorem box30336_8_gram35_checked : box30336_8_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram35_run box30336_8_gram35_left_eq box30336_8_gram35_right_eq box30336_8_gram36_checked box30336_8_gram37_checked

private def box30336_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram34_right.bind (run row30336Orientation.signs 32 0x8732321072a831b7b38787a682a672a6217671b4a6947694617482732130321074a931b76487b38787a672a672862176b1a571b4a6947684ba74a974617474a9648782a67286a69476846184a97474a9a197648782a671b4a694a97474a964a9ba947194a974))).map Grid.toRows)
private def box30336_8_gram40_run0 : Option (Grid 12) := box30336_8_gram40_run0Rows.map Grid.ofRows
private theorem box30336_8_gram40_run0_eq : (box30336_8_gram34_right.bind (run row30336Orientation.signs 32 0x8732321072a831b7b38787a682a672a6217671b4a6947694617482732130321074a931b76487b38787a672a672862176b1a571b4a6947684ba74a974617474a9648782a67286a69476846184a97474a9a197648782a671b4a694a97474a964a9ba947194a974)) = box30336_8_gram40_run0 := by decide +kernel

private def box30336_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram40_run0.bind (run row30336Orientation.signs 19 0x8732321072a831b7b38787a682a672a6217671b4a6947694617482732130321074a931b76487))).map Grid.toRows)
private def box30336_8_gram40_run32 : Option (Grid 12) := box30336_8_gram40_run32Rows.map Grid.ofRows
private theorem box30336_8_gram40_run32_eq : (box30336_8_gram40_run0.bind (run row30336Orientation.signs 19 0x8732321072a831b7b38787a682a672a6217671b4a6947694617482732130321074a931b76487)) = box30336_8_gram40_run32 := by decide +kernel

private theorem box30336_8_gram40_run : box30336_8_gram34_right.bind (run row30336Orientation.signs 51 0x8732321072a831b7b38787a682a672a6217671b4a6947694617482732130321074a931b76487b38787a672a672862176b1a571b4a6947684ba74a974617474a9648782a67286a69476846184a97474a9a197648782a671b4a694a97474a964a9ba947194a974) = box30336_8_gram40_run32 :=
  run_from_eq row30336Orientation.signs 32 19 0x8732321072a831b7b38787a682a672a6217671b4a6947694617482732130321074a931b76487b38787a672a672862176b1a571b4a6947684ba74a974617474a9648782a67286a69476846184a97474a9a197648782a671b4a694a97474a964a9ba947194a974 box30336_8_gram40_run0_eq (box30336_8_gram40_run32_eq)

def box30336_8_gram40 : Tree 12 := .close 51 0x8732321072a831b7b38787a682a672a6217671b4a6947694617482732130321074a931b76487b38787a672a672862176b1a571b4a6947684ba74a974617474a9648782a67286a69476846184a97474a9a197648782a671b4a694a97474a964a9ba947194a974
private theorem box30336_8_gram40_checked : box30336_8_gram40.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram40_run (by decide +kernel)

def box30336_8_gram34 : Tree 12 := .split 4 0xa69472a8a6876487 4 7 (-68451477373796) box30336_8_gram35 box30336_8_gram40
theorem box30336_8_gram34_checked : box30336_8_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box30336_8_gram34_run box30336_8_gram34_left_eq box30336_8_gram34_right_eq box30336_8_gram35_checked box30336_8_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
