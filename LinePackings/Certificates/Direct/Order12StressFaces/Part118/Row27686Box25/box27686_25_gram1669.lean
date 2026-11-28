module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1668_left.bind (run row27686Orientation.signs 10 0xa9419541507375a1a47154713271973175317031))).map Grid.toRows)
private def box27686_25_gram1669_run0 : Option (Grid 12) := box27686_25_gram1669_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1669_run0_eq : (box27686_25_gram1668_left.bind (run row27686Orientation.signs 10 0xa9419541507375a1a47154713271973175317031)) = box27686_25_gram1669_run0 := by decide +kernel

private theorem box27686_25_gram1669_run : box27686_25_gram1668_left.bind (run row27686Orientation.signs 10 0xa9419541507375a1a47154713271973175317031) = box27686_25_gram1669_run0 :=
  box27686_25_gram1669_run0_eq

private def box27686_25_gram1669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1669_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
private def box27686_25_gram1669_left : Option (Grid 12) := box27686_25_gram1669_leftRows.map Grid.ofRows
private theorem box27686_25_gram1669_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1669_run0 0 0 1 10 (140544712837054) false = box27686_25_gram1669_left := by decide +kernel

private def box27686_25_gram1669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1669_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
private def box27686_25_gram1669_right : Option (Grid 12) := box27686_25_gram1669_rightRows.map Grid.ofRows
private theorem box27686_25_gram1669_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1669_run0 0 0 1 10 (140544712837054) true = box27686_25_gram1669_right := by decide +kernel

private def box27686_25_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1669_left.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_25_gram1670_run0 : Option (Grid 12) := box27686_25_gram1670_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1670_run0_eq : (box27686_25_gram1669_left.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_25_gram1670_run0 := by decide +kernel

private theorem box27686_25_gram1670_run : box27686_25_gram1669_left.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_25_gram1670_run0 :=
  box27686_25_gram1670_run0_eq

private def box27686_25_gram1670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1670_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram1670_left : Option (Grid 12) := box27686_25_gram1670_leftRows.map Grid.ofRows
private theorem box27686_25_gram1670_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1670_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1670_left := by decide +kernel

private def box27686_25_gram1670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1670_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram1670_right : Option (Grid 12) := box27686_25_gram1670_rightRows.map Grid.ofRows
private theorem box27686_25_gram1670_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1670_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1670_right := by decide +kernel

private theorem box27686_25_gram1671_run : box27686_25_gram1670_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1670_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1670_left

private def box27686_25_gram1671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1670_left 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1671_left : Option (Grid 12) := box27686_25_gram1671_leftRows.map Grid.ofRows
private theorem box27686_25_gram1671_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1670_left 0 0 1 7 (-106521794291262) false = box27686_25_gram1671_left := by decide +kernel

private def box27686_25_gram1671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1670_left 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1671_right : Option (Grid 12) := box27686_25_gram1671_rightRows.map Grid.ofRows
private theorem box27686_25_gram1671_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1670_left 0 0 1 7 (-106521794291262) true = box27686_25_gram1671_right := by decide +kernel

private def box27686_25_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1671_left.bind (run row27686Orientation.signs 32 0x93a8a38798a387a38793a983a341a490a940a98398739073a341a490a94097408793a98390739870974087a3a07380737051a3415031403187a3a471a3715371437175317031))).map Grid.toRows)
private def box27686_25_gram1672_run0 : Option (Grid 12) := box27686_25_gram1672_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1672_run0_eq : (box27686_25_gram1671_left.bind (run row27686Orientation.signs 32 0x93a8a38798a387a38793a983a341a490a940a98398739073a341a490a94097408793a98390739870974087a3a07380737051a3415031403187a3a471a3715371437175317031)) = box27686_25_gram1672_run0 := by decide +kernel

private def box27686_25_gram1672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1672_run0.bind (run row27686Orientation.signs 3 0x93a8a38798a3))).map Grid.toRows)
private def box27686_25_gram1672_run32 : Option (Grid 12) := box27686_25_gram1672_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1672_run32_eq : (box27686_25_gram1672_run0.bind (run row27686Orientation.signs 3 0x93a8a38798a3)) = box27686_25_gram1672_run32 := by decide +kernel

private theorem box27686_25_gram1672_run : box27686_25_gram1671_left.bind (run row27686Orientation.signs 35 0x93a8a38798a387a38793a983a341a490a940a98398739073a341a490a94097408793a98390739870974087a3a07380737051a3415031403187a3a471a3715371437175317031) = box27686_25_gram1672_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x93a8a38798a387a38793a983a341a490a940a98398739073a341a490a94097408793a98390739870974087a3a07380737051a3415031403187a3a471a3715371437175317031 box27686_25_gram1672_run0_eq (box27686_25_gram1672_run32_eq)

def box27686_25_gram1672 : Tree 12 := .close 35 0x93a8a38798a387a38793a983a341a490a940a98398739073a341a490a94097408793a98390739870974087a3a07380737051a3415031403187a3a471a3715371437175317031
private theorem box27686_25_gram1672_checked : box27686_25_gram1672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1671_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1672_run (by decide +kernel)

private def box27686_25_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1671_right.bind (run row27686Orientation.signs 15 0xa490a940a983987390739871974087a3a073a34140319143a47143717031))).map Grid.toRows)
private def box27686_25_gram1673_run0 : Option (Grid 12) := box27686_25_gram1673_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1673_run0_eq : (box27686_25_gram1671_right.bind (run row27686Orientation.signs 15 0xa490a940a983987390739871974087a3a073a34140319143a47143717031)) = box27686_25_gram1673_run0 := by decide +kernel

private theorem box27686_25_gram1673_run : box27686_25_gram1671_right.bind (run row27686Orientation.signs 15 0xa490a940a983987390739871974087a3a073a34140319143a47143717031) = box27686_25_gram1673_run0 :=
  box27686_25_gram1673_run0_eq

private def box27686_25_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1673_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1673_left : Option (Grid 12) := box27686_25_gram1673_leftRows.map Grid.ofRows
private theorem box27686_25_gram1673_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1673_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1673_left := by decide +kernel

private def box27686_25_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1673_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1673_right : Option (Grid 12) := box27686_25_gram1673_rightRows.map Grid.ofRows
private theorem box27686_25_gram1673_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1673_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1673_right := by decide +kernel

private def box27686_25_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1673_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341))).map Grid.toRows)
private def box27686_25_gram1674_run0 : Option (Grid 12) := box27686_25_gram1674_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1674_run0_eq : (box27686_25_gram1673_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341)) = box27686_25_gram1674_run0 := by decide +kernel

private theorem box27686_25_gram1674_run : box27686_25_gram1673_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341) = box27686_25_gram1674_run0 :=
  box27686_25_gram1674_run0_eq

def box27686_25_gram1674 : Tree 12 := .close 4 0xa094a983a471a341
private theorem box27686_25_gram1674_checked : box27686_25_gram1674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1673_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1674_run (by decide +kernel)

private def box27686_25_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1673_right.bind (run row27686Orientation.signs 4 0x93a898a3a983a341))).map Grid.toRows)
private def box27686_25_gram1675_run0 : Option (Grid 12) := box27686_25_gram1675_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1675_run0_eq : (box27686_25_gram1673_right.bind (run row27686Orientation.signs 4 0x93a898a3a983a341)) = box27686_25_gram1675_run0 := by decide +kernel

private theorem box27686_25_gram1675_run : box27686_25_gram1673_right.bind (run row27686Orientation.signs 4 0x93a898a3a983a341) = box27686_25_gram1675_run0 :=
  box27686_25_gram1675_run0_eq

def box27686_25_gram1675 : Tree 12 := .close 4 0x93a898a3a983a341
private theorem box27686_25_gram1675_checked : box27686_25_gram1675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1673_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1675_run (by decide +kernel)

def box27686_25_gram1673 : Tree 12 := .split 15 0xa490a940a983987390739871974087a3a073a34140319143a47143717031 1 10 (129203739988456) box27686_25_gram1674 box27686_25_gram1675
private theorem box27686_25_gram1673_checked : box27686_25_gram1673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1671_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1673_run box27686_25_gram1673_left_eq box27686_25_gram1673_right_eq box27686_25_gram1674_checked box27686_25_gram1675_checked

def box27686_25_gram1671 : Tree 12 := .split 0 0x0 1 7 (-106521794291262) box27686_25_gram1672 box27686_25_gram1673
private theorem box27686_25_gram1671_checked : box27686_25_gram1671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1670_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1671_run box27686_25_gram1671_left_eq box27686_25_gram1671_right_eq box27686_25_gram1672_checked box27686_25_gram1673_checked

private def box27686_25_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1670_right.bind (run row27686Orientation.signs 2 0x43515471))).map Grid.toRows)
private def box27686_25_gram1676_run0 : Option (Grid 12) := box27686_25_gram1676_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1676_run0_eq : (box27686_25_gram1670_right.bind (run row27686Orientation.signs 2 0x43515471)) = box27686_25_gram1676_run0 := by decide +kernel

private theorem box27686_25_gram1676_run : box27686_25_gram1670_right.bind (run row27686Orientation.signs 2 0x43515471) = box27686_25_gram1676_run0 :=
  box27686_25_gram1676_run0_eq

private def box27686_25_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1676_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1676_left : Option (Grid 12) := box27686_25_gram1676_leftRows.map Grid.ofRows
private theorem box27686_25_gram1676_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1676_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1676_left := by decide +kernel

private def box27686_25_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1676_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1676_right : Option (Grid 12) := box27686_25_gram1676_rightRows.map Grid.ofRows
private theorem box27686_25_gram1676_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1676_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1676_right := by decide +kernel

private def box27686_25_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1676_left.bind (run row27686Orientation.signs 29 0x91a4917497a3a493a983985395439571a4715471537143714351a341a940974071a5a375a1759173a07375a1a4715471a3715371437175317031))).map Grid.toRows)
private def box27686_25_gram1677_run0 : Option (Grid 12) := box27686_25_gram1677_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1677_run0_eq : (box27686_25_gram1676_left.bind (run row27686Orientation.signs 29 0x91a4917497a3a493a983985395439571a4715471537143714351a341a940974071a5a375a1759173a07375a1a4715471a3715371437175317031)) = box27686_25_gram1677_run0 := by decide +kernel

private theorem box27686_25_gram1677_run : box27686_25_gram1676_left.bind (run row27686Orientation.signs 29 0x91a4917497a3a493a983985395439571a4715471537143714351a341a940974071a5a375a1759173a07375a1a4715471a3715371437175317031) = box27686_25_gram1677_run0 :=
  box27686_25_gram1677_run0_eq

def box27686_25_gram1677 : Tree 12 := .close 29 0x91a4917497a3a493a983985395439571a4715471537143714351a341a940974071a5a375a1759173a07375a1a4715471a3715371437175317031
private theorem box27686_25_gram1677_checked : box27686_25_gram1677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1676_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1677_run (by decide +kernel)

private def box27686_25_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1676_right.bind (run row27686Orientation.signs 25 0x907398a0a940984097408493a983907380739840974084a787a38493a07380737051a3415031403175a1a471537143717031))).map Grid.toRows)
private def box27686_25_gram1678_run0 : Option (Grid 12) := box27686_25_gram1678_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1678_run0_eq : (box27686_25_gram1676_right.bind (run row27686Orientation.signs 25 0x907398a0a940984097408493a983907380739840974084a787a38493a07380737051a3415031403175a1a471537143717031)) = box27686_25_gram1678_run0 := by decide +kernel

private theorem box27686_25_gram1678_run : box27686_25_gram1676_right.bind (run row27686Orientation.signs 25 0x907398a0a940984097408493a983907380739840974084a787a38493a07380737051a3415031403175a1a471537143717031) = box27686_25_gram1678_run0 :=
  box27686_25_gram1678_run0_eq

private def box27686_25_gram1678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1678_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1678_left : Option (Grid 12) := box27686_25_gram1678_leftRows.map Grid.ofRows
private theorem box27686_25_gram1678_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1678_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1678_left := by decide +kernel

private def box27686_25_gram1678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1678_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1678_right : Option (Grid 12) := box27686_25_gram1678_rightRows.map Grid.ofRows
private theorem box27686_25_gram1678_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1678_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1678_right := by decide +kernel

private def box27686_25_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1678_left.bind (run row27686Orientation.signs 10 0x9031913090a4a094917497a3a983a471a051a341))).map Grid.toRows)
private def box27686_25_gram1679_run0 : Option (Grid 12) := box27686_25_gram1679_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1679_run0_eq : (box27686_25_gram1678_left.bind (run row27686Orientation.signs 10 0x9031913090a4a094917497a3a983a471a051a341)) = box27686_25_gram1679_run0 := by decide +kernel

private theorem box27686_25_gram1679_run : box27686_25_gram1678_left.bind (run row27686Orientation.signs 10 0x9031913090a4a094917497a3a983a471a051a341) = box27686_25_gram1679_run0 :=
  box27686_25_gram1679_run0_eq

def box27686_25_gram1679 : Tree 12 := .close 10 0x9031913090a4a094917497a3a983a471a051a341
private theorem box27686_25_gram1679_checked : box27686_25_gram1679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1678_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1679_run (by decide +kernel)

private def box27686_25_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1678_right.bind (run row27686Orientation.signs 21 0x93a898a3a983a341a490a940984084a787a390a387938493a9834351a34180a3a07354a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1680_run0 : Option (Grid 12) := box27686_25_gram1680_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1680_run0_eq : (box27686_25_gram1678_right.bind (run row27686Orientation.signs 21 0x93a898a3a983a341a490a940984084a787a390a387938493a9834351a34180a3a07354a1a471a051a341)) = box27686_25_gram1680_run0 := by decide +kernel

private theorem box27686_25_gram1680_run : box27686_25_gram1678_right.bind (run row27686Orientation.signs 21 0x93a898a3a983a341a490a940984084a787a390a387938493a9834351a34180a3a07354a1a471a051a341) = box27686_25_gram1680_run0 :=
  box27686_25_gram1680_run0_eq

def box27686_25_gram1680 : Tree 12 := .close 21 0x93a898a3a983a341a490a940984084a787a390a387938493a9834351a34180a3a07354a1a471a051a341
private theorem box27686_25_gram1680_checked : box27686_25_gram1680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1678_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1680_run (by decide +kernel)

def box27686_25_gram1678 : Tree 12 := .split 25 0x907398a0a940984097408493a983907380739840974084a787a38493a07380737051a3415031403175a1a471537143717031 1 10 (129203739988456) box27686_25_gram1679 box27686_25_gram1680
private theorem box27686_25_gram1678_checked : box27686_25_gram1678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1676_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1678_run box27686_25_gram1678_left_eq box27686_25_gram1678_right_eq box27686_25_gram1679_checked box27686_25_gram1680_checked

def box27686_25_gram1676 : Tree 12 := .split 2 0x43515471 1 7 (-106521794291262) box27686_25_gram1677 box27686_25_gram1678
private theorem box27686_25_gram1676_checked : box27686_25_gram1676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1670_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1676_run box27686_25_gram1676_left_eq box27686_25_gram1676_right_eq box27686_25_gram1677_checked box27686_25_gram1678_checked

def box27686_25_gram1670 : Tree 12 := .split 2 0x75a1a051 3 7 (55104310989342) box27686_25_gram1671 box27686_25_gram1676
private theorem box27686_25_gram1670_checked : box27686_25_gram1670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1669_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1670_run box27686_25_gram1670_left_eq box27686_25_gram1670_right_eq box27686_25_gram1671_checked box27686_25_gram1676_checked

private def box27686_25_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1669_right.bind (run row27686Orientation.signs 9 0x98a3a940a073a3414351547175a1a471a051))).map Grid.toRows)
private def box27686_25_gram1681_run0 : Option (Grid 12) := box27686_25_gram1681_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1681_run0_eq : (box27686_25_gram1669_right.bind (run row27686Orientation.signs 9 0x98a3a940a073a3414351547175a1a471a051)) = box27686_25_gram1681_run0 := by decide +kernel

private theorem box27686_25_gram1681_run : box27686_25_gram1669_right.bind (run row27686Orientation.signs 9 0x98a3a940a073a3414351547175a1a471a051) = box27686_25_gram1681_run0 :=
  box27686_25_gram1681_run0_eq

private def box27686_25_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1681_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram1681_left : Option (Grid 12) := box27686_25_gram1681_leftRows.map Grid.ofRows
private theorem box27686_25_gram1681_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1681_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1681_left := by decide +kernel

private def box27686_25_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1681_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram1681_right : Option (Grid 12) := box27686_25_gram1681_rightRows.map Grid.ofRows
private theorem box27686_25_gram1681_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1681_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1681_right := by decide +kernel

private def box27686_25_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1681_left.bind (run row27686Orientation.signs 11 0x98408493984084a787a384938073a341403187a34371))).map Grid.toRows)
private def box27686_25_gram1682_run0 : Option (Grid 12) := box27686_25_gram1682_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1682_run0_eq : (box27686_25_gram1681_left.bind (run row27686Orientation.signs 11 0x98408493984084a787a384938073a341403187a34371)) = box27686_25_gram1682_run0 := by decide +kernel

private theorem box27686_25_gram1682_run : box27686_25_gram1681_left.bind (run row27686Orientation.signs 11 0x98408493984084a787a384938073a341403187a34371) = box27686_25_gram1682_run0 :=
  box27686_25_gram1682_run0_eq

private def box27686_25_gram1682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1682_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1682_left : Option (Grid 12) := box27686_25_gram1682_leftRows.map Grid.ofRows
private theorem box27686_25_gram1682_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1682_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1682_left := by decide +kernel

private def box27686_25_gram1682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1682_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1682_right : Option (Grid 12) := box27686_25_gram1682_rightRows.map Grid.ofRows
private theorem box27686_25_gram1682_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1682_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1682_right := by decide +kernel

private def box27686_25_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1682_left.bind (run row27686Orientation.signs 25 0x91a4917497a3a493a9839173a4714371a341a940984084a771a5a475a375a1758493807375a1a47154715371437175317031))).map Grid.toRows)
private def box27686_25_gram1683_run0 : Option (Grid 12) := box27686_25_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1683_run0_eq : (box27686_25_gram1682_left.bind (run row27686Orientation.signs 25 0x91a4917497a3a493a9839173a4714371a341a940984084a771a5a475a375a1758493807375a1a47154715371437175317031)) = box27686_25_gram1683_run0 := by decide +kernel

private theorem box27686_25_gram1683_run : box27686_25_gram1682_left.bind (run row27686Orientation.signs 25 0x91a4917497a3a493a9839173a4714371a341a940984084a771a5a475a375a1758493807375a1a47154715371437175317031) = box27686_25_gram1683_run0 :=
  box27686_25_gram1683_run0_eq

def box27686_25_gram1683 : Tree 12 := .close 25 0x91a4917497a3a493a9839173a4714371a341a940984084a771a5a475a375a1758493807375a1a47154715371437175317031
private theorem box27686_25_gram1683_checked : box27686_25_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1682_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1683_run (by decide +kernel)

private def box27686_25_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1682_right.bind (run row27686Orientation.signs 17 0x92733270984084a787a3849353717051a3415031403175a1a4716371537143717031))).map Grid.toRows)
private def box27686_25_gram1684_run0 : Option (Grid 12) := box27686_25_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1684_run0_eq : (box27686_25_gram1682_right.bind (run row27686Orientation.signs 17 0x92733270984084a787a3849353717051a3415031403175a1a4716371537143717031)) = box27686_25_gram1684_run0 := by decide +kernel

private theorem box27686_25_gram1684_run : box27686_25_gram1682_right.bind (run row27686Orientation.signs 17 0x92733270984084a787a3849353717051a3415031403175a1a4716371537143717031) = box27686_25_gram1684_run0 :=
  box27686_25_gram1684_run0_eq

private def box27686_25_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1684_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1684_left : Option (Grid 12) := box27686_25_gram1684_leftRows.map Grid.ofRows
private theorem box27686_25_gram1684_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1684_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1684_left := by decide +kernel

private def box27686_25_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1684_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1684_right : Option (Grid 12) := box27686_25_gram1684_rightRows.map Grid.ofRows
private theorem box27686_25_gram1684_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1684_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1684_right := by decide +kernel

private def box27686_25_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1684_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b5738273ba92b7928271b3a9b7a852b6b26587a3b2a38793a983b573a2735273ba92b792a34192a032a0a490b26597a3b2a390a3b573a273527332a0a9409740b3a9b7a890a3ba83a983b783a27332a0a940b3a9b39890a387939873a2737051503132a0a940974087a390a3a983a273a07353717051a341a940a07375a1a471a051))).map Grid.toRows)
private def box27686_25_gram1685_run0 : Option (Grid 12) := box27686_25_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1685_run0_eq : (box27686_25_gram1684_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b5738273ba92b7928271b3a9b7a852b6b26587a3b2a38793a983b573a2735273ba92b792a34192a032a0a490b26597a3b2a390a3b573a273527332a0a9409740b3a9b7a890a3ba83a983b783a27332a0a940b3a9b39890a387939873a2737051503132a0a940974087a390a3a983a273a07353717051a341a940a07375a1a471a051)) = box27686_25_gram1685_run0 := by decide +kernel

private def box27686_25_gram1685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1685_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b5738273ba92b7928271b3a9b7a852b6b26587a3b2a38793a983b573a2735273ba92b792a34192a032a0a490b26597a3b2a390a3b573a273527332a0a9409740b3a9))).map Grid.toRows)
private def box27686_25_gram1685_run32 : Option (Grid 12) := box27686_25_gram1685_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1685_run32_eq : (box27686_25_gram1685_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b5738273ba92b7928271b3a9b7a852b6b26587a3b2a38793a983b573a2735273ba92b792a34192a032a0a490b26597a3b2a390a3b573a273527332a0a9409740b3a9)) = box27686_25_gram1685_run32 := by decide +kernel

private def box27686_25_gram1685_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1685_run32.bind (run row27686Orientation.signs 14 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b573))).map Grid.toRows)
private def box27686_25_gram1685_run64 : Option (Grid 12) := box27686_25_gram1685_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1685_run64_eq : (box27686_25_gram1685_run32.bind (run row27686Orientation.signs 14 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b573)) = box27686_25_gram1685_run64 := by decide +kernel

private theorem box27686_25_gram1685_run : box27686_25_gram1684_left.bind (run row27686Orientation.signs 78 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b5738273ba92b7928271b3a9b7a852b6b26587a3b2a38793a983b573a2735273ba92b792a34192a032a0a490b26597a3b2a390a3b573a273527332a0a9409740b3a9b7a890a3ba83a983b783a27332a0a940b3a9b39890a387939873a2737051503132a0a940974087a390a3a983a273a07353717051a341a940a07375a1a471a051) = box27686_25_gram1685_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b5738273ba92b7928271b3a9b7a852b6b26587a3b2a38793a983b573a2735273ba92b792a34192a032a0a490b26597a3b2a390a3b573a273527332a0a9409740b3a9b7a890a3ba83a983b783a27332a0a940b3a9b39890a387939873a2737051503132a0a940974087a390a3a983a273a07353717051a341a940a07375a1a471a051 box27686_25_gram1685_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b5738273ba92b7928271b3a9b7a852b6b26587a3b2a38793a983b573a2735273ba92b792a34192a032a0a490b26597a3b2a390a3b573a273527332a0a9409740b3a9 box27686_25_gram1685_run32_eq (box27686_25_gram1685_run64_eq))

def box27686_25_gram1685 : Tree 12 := .close 78 0xb265b573b273b753b562b352b7327532b7a8b2a852b6b265b2a3b5738273ba92b7928271b3a9b7a852b6b26587a3b2a38793a983b573a2735273ba92b792a34192a032a0a490b26597a3b2a390a3b573a273527332a0a9409740b3a9b7a890a3ba83a983b783a27332a0a940b3a9b39890a387939873a2737051503132a0a940974087a390a3a983a273a07353717051a341a940a07375a1a471a051
private theorem box27686_25_gram1685_checked : box27686_25_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1684_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1685_run (by decide +kernel)

private def box27686_25_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1684_right.bind (run row27686Orientation.signs 32 0xa693a963a653632163a996b898b661a59673a62186217621632132a0a94086b996a561a590a3819398739573a27382732173a62132a0a94097409540914061a590a3a2732173a6537653635295715371705154315031403132a0a94043a7a67587a375a390a3a2735273a073914363725371a34132a0a940974075a3a273a471a051a341))).map Grid.toRows)
private def box27686_25_gram1686_run0 : Option (Grid 12) := box27686_25_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1686_run0_eq : (box27686_25_gram1684_right.bind (run row27686Orientation.signs 32 0xa693a963a653632163a996b898b661a59673a62186217621632132a0a94086b996a561a590a3819398739573a27382732173a62132a0a94097409540914061a590a3a2732173a6537653635295715371705154315031403132a0a94043a7a67587a375a390a3a2735273a073914363725371a34132a0a940974075a3a273a471a051a341)) = box27686_25_gram1686_run0 := by decide +kernel

private def box27686_25_gram1686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1686_run0.bind (run row27686Orientation.signs 32 0xa693a963a653632163a996b898b661a59673a62186217621632132a0a94086b996a561a590a3819398739573a27382732173a62132a0a94097409540914061a590a3a273))).map Grid.toRows)
private def box27686_25_gram1686_run32 : Option (Grid 12) := box27686_25_gram1686_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1686_run32_eq : (box27686_25_gram1686_run0.bind (run row27686Orientation.signs 32 0xa693a963a653632163a996b898b661a59673a62186217621632132a0a94086b996a561a590a3819398739573a27382732173a62132a0a94097409540914061a590a3a273)) = box27686_25_gram1686_run32 := by decide +kernel

private def box27686_25_gram1686_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1686_run32.bind (run row27686Orientation.signs 2 0xa693a963))).map Grid.toRows)
private def box27686_25_gram1686_run64 : Option (Grid 12) := box27686_25_gram1686_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1686_run64_eq : (box27686_25_gram1686_run32.bind (run row27686Orientation.signs 2 0xa693a963)) = box27686_25_gram1686_run64 := by decide +kernel

private theorem box27686_25_gram1686_run : box27686_25_gram1684_right.bind (run row27686Orientation.signs 66 0xa693a963a653632163a996b898b661a59673a62186217621632132a0a94086b996a561a590a3819398739573a27382732173a62132a0a94097409540914061a590a3a2732173a6537653635295715371705154315031403132a0a94043a7a67587a375a390a3a2735273a073914363725371a34132a0a940974075a3a273a471a051a341) = box27686_25_gram1686_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xa693a963a653632163a996b898b661a59673a62186217621632132a0a94086b996a561a590a3819398739573a27382732173a62132a0a94097409540914061a590a3a2732173a6537653635295715371705154315031403132a0a94043a7a67587a375a390a3a2735273a073914363725371a34132a0a940974075a3a273a471a051a341 box27686_25_gram1686_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xa693a963a653632163a996b898b661a59673a62186217621632132a0a94086b996a561a590a3819398739573a27382732173a62132a0a94097409540914061a590a3a273 box27686_25_gram1686_run32_eq (box27686_25_gram1686_run64_eq))

def box27686_25_gram1686 : Tree 12 := .close 66 0xa693a963a653632163a996b898b661a59673a62186217621632132a0a94086b996a561a590a3819398739573a27382732173a62132a0a94097409540914061a590a3a2732173a6537653635295715371705154315031403132a0a94043a7a67587a375a390a3a2735273a073914363725371a34132a0a940974075a3a273a471a051a341
private theorem box27686_25_gram1686_checked : box27686_25_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1684_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1686_run (by decide +kernel)

def box27686_25_gram1684 : Tree 12 := .split 17 0x92733270984084a787a3849353717051a3415031403175a1a4716371537143717031 1 10 (151885685685651) box27686_25_gram1685 box27686_25_gram1686
private theorem box27686_25_gram1684_checked : box27686_25_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1682_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1684_run box27686_25_gram1684_left_eq box27686_25_gram1684_right_eq box27686_25_gram1685_checked box27686_25_gram1686_checked

def box27686_25_gram1682 : Tree 12 := .split 11 0x98408493984084a787a384938073a341403187a34371 1 7 (-106521794291262) box27686_25_gram1683 box27686_25_gram1684
private theorem box27686_25_gram1682_checked : box27686_25_gram1682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1681_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1682_run box27686_25_gram1682_left_eq box27686_25_gram1682_right_eq box27686_25_gram1683_checked box27686_25_gram1684_checked

private def box27686_25_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1681_right.bind (run row27686Orientation.signs 22 0x75a38493a341984084a787a384938073a451435154314031a37587a391735471537143713271705175317031))).map Grid.toRows)
private def box27686_25_gram1687_run0 : Option (Grid 12) := box27686_25_gram1687_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1687_run0_eq : (box27686_25_gram1681_right.bind (run row27686Orientation.signs 22 0x75a38493a341984084a787a384938073a451435154314031a37587a391735471537143713271705175317031)) = box27686_25_gram1687_run0 := by decide +kernel

private theorem box27686_25_gram1687_run : box27686_25_gram1681_right.bind (run row27686Orientation.signs 22 0x75a38493a341984084a787a384938073a451435154314031a37587a391735471537143713271705175317031) = box27686_25_gram1687_run0 :=
  box27686_25_gram1687_run0_eq

private def box27686_25_gram1687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1687_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1687_left : Option (Grid 12) := box27686_25_gram1687_leftRows.map Grid.ofRows
private theorem box27686_25_gram1687_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1687_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1687_left := by decide +kernel

private def box27686_25_gram1687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1687_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1687_right : Option (Grid 12) := box27686_25_gram1687_rightRows.map Grid.ofRows
private theorem box27686_25_gram1687_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1687_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1687_right := by decide +kernel

private def box27686_25_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1687_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_25_gram1688_run0 : Option (Grid 12) := box27686_25_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1688_run0_eq : (box27686_25_gram1687_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_25_gram1688_run0 := by decide +kernel

private theorem box27686_25_gram1688_run : box27686_25_gram1687_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_25_gram1688_run0 :=
  box27686_25_gram1688_run0_eq

def box27686_25_gram1688 : Tree 12 := .close 2 0xa7517531
private theorem box27686_25_gram1688_checked : box27686_25_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1687_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1688_run (by decide +kernel)

private def box27686_25_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1687_right.bind (run row27686Orientation.signs 32 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a387a382a390a38193a9839873a27382735273a0739143615275a1a47153714351a051a341503140313270a940213043a7a375a17587a390a38793a9835273a07375a1a47154715371a451a0517051a341543140313270a9409840974084a7a375a17587a387938493a073807375a1a47163714371705170315031403198409740))).map Grid.toRows)
private def box27686_25_gram1689_run0 : Option (Grid 12) := box27686_25_gram1689_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1689_run0_eq : (box27686_25_gram1687_right.bind (run row27686Orientation.signs 32 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a387a382a390a38193a9839873a27382735273a0739143615275a1a47153714351a051a341503140313270a940213043a7a375a17587a390a38793a9835273a07375a1a47154715371a451a0517051a341543140313270a9409840974084a7a375a17587a387938493a073807375a1a47163714371705170315031403198409740)) = box27686_25_gram1689_run0 := by decide +kernel

private def box27686_25_gram1689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1689_run0.bind (run row27686Orientation.signs 32 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a387a382a390a38193a9839873a27382735273a0739143615275a1a47153714351a051a341503140313270a940213043a7a375a17587a390a38793a9835273a073))).map Grid.toRows)
private def box27686_25_gram1689_run32 : Option (Grid 12) := box27686_25_gram1689_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1689_run32_eq : (box27686_25_gram1689_run0.bind (run row27686Orientation.signs 32 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a387a382a390a38193a9839873a27382735273a0739143615275a1a47153714351a051a341503140313270a940213043a7a375a17587a390a38793a9835273a073)) = box27686_25_gram1689_run32 := by decide +kernel

private def box27686_25_gram1689_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1689_run32.bind (run row27686Orientation.signs 32 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a3))).map Grid.toRows)
private def box27686_25_gram1689_run64 : Option (Grid 12) := box27686_25_gram1689_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1689_run64_eq : (box27686_25_gram1689_run32.bind (run row27686Orientation.signs 32 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a3)) = box27686_25_gram1689_run64 := by decide +kernel

private def box27686_25_gram1689_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1689_run64.bind (run row27686Orientation.signs 4 0x2165527361825371))).map Grid.toRows)
private def box27686_25_gram1689_run96 : Option (Grid 12) := box27686_25_gram1689_run96Rows.map Grid.ofRows
private theorem box27686_25_gram1689_run96_eq : (box27686_25_gram1689_run64.bind (run row27686Orientation.signs 4 0x2165527361825371)) = box27686_25_gram1689_run96 := by decide +kernel

private theorem box27686_25_gram1689_run : box27686_25_gram1687_right.bind (run row27686Orientation.signs 100 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a387a382a390a38193a9839873a27382735273a0739143615275a1a47153714351a051a341503140313270a940213043a7a375a17587a390a38793a9835273a07375a1a47154715371a451a0517051a341543140313270a9409840974084a7a375a17587a387938493a073807375a1a47163714371705170315031403198409740) = box27686_25_gram1689_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a387a382a390a38193a9839873a27382735273a0739143615275a1a47153714351a051a341503140313270a940213043a7a375a17587a390a38793a9835273a07375a1a47154715371a451a0517051a341543140313270a9409840974084a7a375a17587a387938493a073807375a1a47163714371705170315031403198409740 box27686_25_gram1689_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a387a382a390a38193a9839873a27382735273a0739143615275a1a47153714351a051a341503140313270a940213043a7a375a17587a390a38793a9835273a073 box27686_25_gram1689_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a3 box27686_25_gram1689_run64_eq (box27686_25_gram1689_run96_eq)))

def box27686_25_gram1689 : Tree 12 := .close 100 0x21655273618253718261735182a032a0213086b996b861a598a396a375a38193a983a27391738073a65363525371a051a341862132a0a94021306320a675a375a1756075917497a387a382a390a38193a9839873a27382735273a0739143615275a1a47153714351a051a341503140313270a940213043a7a375a17587a390a38793a9835273a07375a1a47154715371a451a0517051a341543140313270a9409840974084a7a375a17587a387938493a073807375a1a47163714371705170315031403198409740
private theorem box27686_25_gram1689_checked : box27686_25_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1687_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1689_run (by decide +kernel)

def box27686_25_gram1687 : Tree 12 := .split 22 0x75a38493a341984084a787a384938073a451435154314031a37587a391735471537143713271705175317031 1 7 (-106521794291262) box27686_25_gram1688 box27686_25_gram1689
private theorem box27686_25_gram1687_checked : box27686_25_gram1687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1681_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1687_run box27686_25_gram1687_left_eq box27686_25_gram1687_right_eq box27686_25_gram1688_checked box27686_25_gram1689_checked

def box27686_25_gram1681 : Tree 12 := .split 9 0x98a3a940a073a3414351547175a1a471a051 3 7 (55104310989342) box27686_25_gram1682 box27686_25_gram1687
private theorem box27686_25_gram1681_checked : box27686_25_gram1681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1669_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1681_run box27686_25_gram1681_left_eq box27686_25_gram1681_right_eq box27686_25_gram1682_checked box27686_25_gram1687_checked

def box27686_25_gram1669 : Tree 12 := .split 10 0xa9419541507375a1a47154713271973175317031 1 10 (140544712837054) box27686_25_gram1670 box27686_25_gram1681
theorem box27686_25_gram1669_checked : box27686_25_gram1669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1668_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1669_run box27686_25_gram1669_left_eq box27686_25_gram1669_right_eq box27686_25_gram1670_checked box27686_25_gram1681_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
