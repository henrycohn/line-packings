module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram1_right.bind (run row27658Orientation.signs 32 0x4375547140515341504140314350713073104375547150714051534150414031435071305471507150417031403143507130731050715041703140314350713073105471437150717031713073107031713073107031713073107031))).map Grid.toRows)
private def box27658_8_gram39_run0 : Option (Grid 12) := box27658_8_gram39_run0Rows.map Grid.ofRows
private theorem box27658_8_gram39_run0_eq : (box27658_8_gram1_right.bind (run row27658Orientation.signs 32 0x4375547140515341504140314350713073104375547150714051534150414031435071305471507150417031403143507130731050715041703140314350713073105471437150717031713073107031713073107031713073107031)) = box27658_8_gram39_run0 := by decide +kernel

private def box27658_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram39_run0.bind (run row27658Orientation.signs 14 0x43755471405153415041403143507130731043755471507140515341))).map Grid.toRows)
private def box27658_8_gram39_run32 : Option (Grid 12) := box27658_8_gram39_run32Rows.map Grid.ofRows
private theorem box27658_8_gram39_run32_eq : (box27658_8_gram39_run0.bind (run row27658Orientation.signs 14 0x43755471405153415041403143507130731043755471507140515341)) = box27658_8_gram39_run32 := by decide +kernel

private theorem box27658_8_gram39_run : box27658_8_gram1_right.bind (run row27658Orientation.signs 46 0x4375547140515341504140314350713073104375547150714051534150414031435071305471507150417031403143507130731050715041703140314350713073105471437150717031713073107031713073107031713073107031) = box27658_8_gram39_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x4375547140515341504140314350713073104375547150714051534150414031435071305471507150417031403143507130731050715041703140314350713073105471437150717031713073107031713073107031713073107031 box27658_8_gram39_run0_eq (box27658_8_gram39_run32_eq)

private def box27658_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram39_run32 0 0 0 7 (94034677685561) false).map Grid.toRows)
private def box27658_8_gram39_left : Option (Grid 12) := box27658_8_gram39_leftRows.map Grid.ofRows
private theorem box27658_8_gram39_left_eq : splitChild? row27658Orientation.signs box27658_8_gram39_run32 0 0 0 7 (94034677685561) false = box27658_8_gram39_left := by decide +kernel

private def box27658_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram39_run32 0 0 0 7 (94034677685561) true).map Grid.toRows)
private def box27658_8_gram39_right : Option (Grid 12) := box27658_8_gram39_rightRows.map Grid.ofRows
private theorem box27658_8_gram39_right_eq : splitChild? row27658Orientation.signs box27658_8_gram39_run32 0 0 0 7 (94034677685561) true = box27658_8_gram39_right := by decide +kernel

private def box27658_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram39_left.bind (run row27658Orientation.signs 32 0x52a66573a25376325341a3b96397a9b6b6a54375b593957365735273763253419740954065ba63974375b5939573907340515341504140319740954043759073507340515341504140319740b3849073763254714371507140515041403143703270974071307310))).map Grid.toRows)
private def box27658_8_gram40_run0 : Option (Grid 12) := box27658_8_gram40_run0Rows.map Grid.ofRows
private theorem box27658_8_gram40_run0_eq : (box27658_8_gram39_left.bind (run row27658Orientation.signs 32 0x52a66573a25376325341a3b96397a9b6b6a54375b593957365735273763253419740954065ba63974375b5939573907340515341504140319740954043759073507340515341504140319740b3849073763254714371507140515041403143703270974071307310)) = box27658_8_gram40_run0 := by decide +kernel

private def box27658_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram40_run0.bind (run row27658Orientation.signs 20 0x52a66573a25376325341a3b96397a9b6b6a54375b593957365735273763253419740954065ba6397))).map Grid.toRows)
private def box27658_8_gram40_run32 : Option (Grid 12) := box27658_8_gram40_run32Rows.map Grid.ofRows
private theorem box27658_8_gram40_run32_eq : (box27658_8_gram40_run0.bind (run row27658Orientation.signs 20 0x52a66573a25376325341a3b96397a9b6b6a54375b593957365735273763253419740954065ba6397)) = box27658_8_gram40_run32 := by decide +kernel

private theorem box27658_8_gram40_run : box27658_8_gram39_left.bind (run row27658Orientation.signs 52 0x52a66573a25376325341a3b96397a9b6b6a54375b593957365735273763253419740954065ba63974375b5939573907340515341504140319740954043759073507340515341504140319740b3849073763254714371507140515041403143703270974071307310) = box27658_8_gram40_run32 :=
  run_from_eq row27658Orientation.signs 32 20 0x52a66573a25376325341a3b96397a9b6b6a54375b593957365735273763253419740954065ba63974375b5939573907340515341504140319740954043759073507340515341504140319740b3849073763254714371507140515041403143703270974071307310 box27658_8_gram40_run0_eq (box27658_8_gram40_run32_eq)

def box27658_8_gram40 : Tree 12 := .close 52 0x52a66573a25376325341a3b96397a9b6b6a54375b593957365735273763253419740954065ba63974375b5939573907340515341504140319740954043759073507340515341504140319740b3849073763254714371507140515041403143703270974071307310
private theorem box27658_8_gram40_checked : box27658_8_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram40_run (by decide +kernel)

private def box27658_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram39_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_8_gram41_run0 : Option (Grid 12) := box27658_8_gram41_run0Rows.map Grid.ofRows
private theorem box27658_8_gram41_run0_eq : (box27658_8_gram39_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_8_gram41_run0 := by decide +kernel

private theorem box27658_8_gram41_run : box27658_8_gram39_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_8_gram41_run0 :=
  box27658_8_gram41_run0_eq

def box27658_8_gram41 : Tree 12 := .close 1 0x7210
private theorem box27658_8_gram41_checked : box27658_8_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram41_run (by decide +kernel)

def box27658_8_gram39 : Tree 12 := .split 46 0x4375547140515341504140314350713073104375547150714051534150414031435071305471507150417031403143507130731050715041703140314350713073105471437150717031713073107031713073107031713073107031 0 7 (94034677685561) box27658_8_gram40 box27658_8_gram41
theorem box27658_8_gram39_checked : box27658_8_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram39_run box27658_8_gram39_left_eq box27658_8_gram39_right_eq box27658_8_gram40_checked box27658_8_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
