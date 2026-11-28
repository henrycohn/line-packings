module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box08.Bounds

/-! # Gram checks for row 27689 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_8_gram29_run : box27689_8_gram5_right.bind (run row27689Orientation.signs 0 0x0) = box27689_8_gram5_right :=
  run_from_zero row27689Orientation.signs 0 box27689_8_gram5_right

private def box27689_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram5_right 0 0 3 7 (71693881273668) false).map Grid.toRows)
private def box27689_8_gram29_left : Option (Grid 12) := box27689_8_gram29_leftRows.map Grid.ofRows
private theorem box27689_8_gram29_left_eq : splitChild? row27689Orientation.signs box27689_8_gram5_right 0 0 3 7 (71693881273668) false = box27689_8_gram29_left := by decide +kernel

private def box27689_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram5_right 0 0 3 7 (71693881273668) true).map Grid.toRows)
private def box27689_8_gram29_right : Option (Grid 12) := box27689_8_gram29_rightRows.map Grid.ofRows
private theorem box27689_8_gram29_right_eq : splitChild? row27689Orientation.signs box27689_8_gram5_right 0 0 3 7 (71693881273668) true = box27689_8_gram29_right := by decide +kernel

private def box27689_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram29_left.bind (run row27689Orientation.signs 6 0xb481b173b175b573b38775a3))).map Grid.toRows)
private def box27689_8_gram30_run0 : Option (Grid 12) := box27689_8_gram30_run0Rows.map Grid.ofRows
private theorem box27689_8_gram30_run0_eq : (box27689_8_gram29_left.bind (run row27689Orientation.signs 6 0xb481b173b175b573b38775a3)) = box27689_8_gram30_run0 := by decide +kernel

private theorem box27689_8_gram30_run : box27689_8_gram29_left.bind (run row27689Orientation.signs 6 0xb481b173b175b573b38775a3) = box27689_8_gram30_run0 :=
  box27689_8_gram30_run0_eq

private def box27689_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram30_run0 0 0 1 7 (-45341255885944) false).map Grid.toRows)
private def box27689_8_gram30_left : Option (Grid 12) := box27689_8_gram30_leftRows.map Grid.ofRows
private theorem box27689_8_gram30_left_eq : splitChild? row27689Orientation.signs box27689_8_gram30_run0 0 0 1 7 (-45341255885944) false = box27689_8_gram30_left := by decide +kernel

private def box27689_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram30_run0 0 0 1 7 (-45341255885944) true).map Grid.toRows)
private def box27689_8_gram30_right : Option (Grid 12) := box27689_8_gram30_rightRows.map Grid.ofRows
private theorem box27689_8_gram30_right_eq : splitChild? row27689Orientation.signs box27689_8_gram30_run0 0 0 1 7 (-45341255885944) true = box27689_8_gram30_right := by decide +kernel

private def box27689_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram30_left.bind (run row27689Orientation.signs 5 0x43a7a471a187a0877031))).map Grid.toRows)
private def box27689_8_gram31_run0 : Option (Grid 12) := box27689_8_gram31_run0Rows.map Grid.ofRows
private theorem box27689_8_gram31_run0_eq : (box27689_8_gram30_left.bind (run row27689Orientation.signs 5 0x43a7a471a187a0877031)) = box27689_8_gram31_run0 := by decide +kernel

private theorem box27689_8_gram31_run : box27689_8_gram30_left.bind (run row27689Orientation.signs 5 0x43a7a471a187a0877031) = box27689_8_gram31_run0 :=
  box27689_8_gram31_run0_eq

private def box27689_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram31_run0 0 0 3 7 (49124060435795) false).map Grid.toRows)
private def box27689_8_gram31_left : Option (Grid 12) := box27689_8_gram31_leftRows.map Grid.ofRows
private theorem box27689_8_gram31_left_eq : splitChild? row27689Orientation.signs box27689_8_gram31_run0 0 0 3 7 (49124060435795) false = box27689_8_gram31_left := by decide +kernel

private def box27689_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram31_run0 0 0 3 7 (49124060435795) true).map Grid.toRows)
private def box27689_8_gram31_right : Option (Grid 12) := box27689_8_gram31_rightRows.map Grid.ofRows
private theorem box27689_8_gram31_right_eq : splitChild? row27689Orientation.signs box27689_8_gram31_run0 0 0 3 7 (49124060435795) true = box27689_8_gram31_right := by decide +kernel

private def box27689_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram31_left.bind (run row27689Orientation.signs 14 0x5041b490b083ba7354714031327043b9b38775a38073537143717031))).map Grid.toRows)
private def box27689_8_gram32_run0 : Option (Grid 12) := box27689_8_gram32_run0Rows.map Grid.ofRows
private theorem box27689_8_gram32_run0_eq : (box27689_8_gram31_left.bind (run row27689Orientation.signs 14 0x5041b490b083ba7354714031327043b9b38775a38073537143717031)) = box27689_8_gram32_run0 := by decide +kernel

private theorem box27689_8_gram32_run : box27689_8_gram31_left.bind (run row27689Orientation.signs 14 0x5041b490b083ba7354714031327043b9b38775a38073537143717031) = box27689_8_gram32_run0 :=
  box27689_8_gram32_run0_eq

private def box27689_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram32_run0 0 0 1 7 (-56896366629870) false).map Grid.toRows)
private def box27689_8_gram32_left : Option (Grid 12) := box27689_8_gram32_leftRows.map Grid.ofRows
private theorem box27689_8_gram32_left_eq : splitChild? row27689Orientation.signs box27689_8_gram32_run0 0 0 1 7 (-56896366629870) false = box27689_8_gram32_left := by decide +kernel

private def box27689_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram32_run0 0 0 1 7 (-56896366629870) true).map Grid.toRows)
private def box27689_8_gram32_right : Option (Grid 12) := box27689_8_gram32_rightRows.map Grid.ofRows
private theorem box27689_8_gram32_right_eq : splitChild? row27689Orientation.signs box27689_8_gram32_run0 0 0 1 7 (-56896366629870) true = box27689_8_gram32_right := by decide +kernel

private def box27689_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram32_left.bind (run row27689Orientation.signs 16 0x735252b675a3b2735273b5713270a3b8b175b394b19491435371437170517031))).map Grid.toRows)
private def box27689_8_gram33_run0 : Option (Grid 12) := box27689_8_gram33_run0Rows.map Grid.ofRows
private theorem box27689_8_gram33_run0_eq : (box27689_8_gram32_left.bind (run row27689Orientation.signs 16 0x735252b675a3b2735273b5713270a3b8b175b394b19491435371437170517031)) = box27689_8_gram33_run0 := by decide +kernel

private theorem box27689_8_gram33_run : box27689_8_gram32_left.bind (run row27689Orientation.signs 16 0x735252b675a3b2735273b5713270a3b8b175b394b19491435371437170517031) = box27689_8_gram33_run0 :=
  box27689_8_gram33_run0_eq

def box27689_8_gram33 : Tree 12 := .close 16 0x735252b675a3b2735273b5713270a3b8b175b394b19491435371437170517031
private theorem box27689_8_gram33_checked : box27689_8_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram33_run (by decide +kernel)

private def box27689_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram32_right.bind (run row27689Orientation.signs 18 0x7532321052b675a3b573b27352732173537121303210a3b8b39475a32173537143712130))).map Grid.toRows)
private def box27689_8_gram34_run0 : Option (Grid 12) := box27689_8_gram34_run0Rows.map Grid.ofRows
private theorem box27689_8_gram34_run0_eq : (box27689_8_gram32_right.bind (run row27689Orientation.signs 18 0x7532321052b675a3b573b27352732173537121303210a3b8b39475a32173537143712130)) = box27689_8_gram34_run0 := by decide +kernel

private theorem box27689_8_gram34_run : box27689_8_gram32_right.bind (run row27689Orientation.signs 18 0x7532321052b675a3b573b27352732173537121303210a3b8b39475a32173537143712130) = box27689_8_gram34_run0 :=
  box27689_8_gram34_run0_eq

def box27689_8_gram34 : Tree 12 := .close 18 0x7532321052b675a3b573b27352732173537121303210a3b8b39475a32173537143712130
private theorem box27689_8_gram34_checked : box27689_8_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram34_run (by decide +kernel)

def box27689_8_gram32 : Tree 12 := .split 14 0x5041b490b083ba7354714031327043b9b38775a38073537143717031 1 7 (-56896366629870) box27689_8_gram33 box27689_8_gram34
private theorem box27689_8_gram32_checked : box27689_8_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram32_run box27689_8_gram32_left_eq box27689_8_gram32_right_eq box27689_8_gram33_checked box27689_8_gram34_checked

private def box27689_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram31_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_8_gram35_run0 : Option (Grid 12) := box27689_8_gram35_run0Rows.map Grid.ofRows
private theorem box27689_8_gram35_run0_eq : (box27689_8_gram31_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_8_gram35_run0 := by decide +kernel

private theorem box27689_8_gram35_run : box27689_8_gram31_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_8_gram35_run0 :=
  box27689_8_gram35_run0_eq

private def box27689_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram35_run0 0 0 1 7 (-56896366629870) false).map Grid.toRows)
private def box27689_8_gram35_left : Option (Grid 12) := box27689_8_gram35_leftRows.map Grid.ofRows
private theorem box27689_8_gram35_left_eq : splitChild? row27689Orientation.signs box27689_8_gram35_run0 0 0 1 7 (-56896366629870) false = box27689_8_gram35_left := by decide +kernel

private def box27689_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram35_run0 0 0 1 7 (-56896366629870) true).map Grid.toRows)
private def box27689_8_gram35_right : Option (Grid 12) := box27689_8_gram35_rightRows.map Grid.ofRows
private theorem box27689_8_gram35_right_eq : splitChild? row27689Orientation.signs box27689_8_gram35_run0 0 0 1 7 (-56896366629870) true = box27689_8_gram35_right := by decide +kernel

private def box27689_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram35_left.bind (run row27689Orientation.signs 4 0x914075a340314371))).map Grid.toRows)
private def box27689_8_gram36_run0 : Option (Grid 12) := box27689_8_gram36_run0Rows.map Grid.ofRows
private theorem box27689_8_gram36_run0_eq : (box27689_8_gram35_left.bind (run row27689Orientation.signs 4 0x914075a340314371)) = box27689_8_gram36_run0 := by decide +kernel

private theorem box27689_8_gram36_run : box27689_8_gram35_left.bind (run row27689Orientation.signs 4 0x914075a340314371) = box27689_8_gram36_run0 :=
  box27689_8_gram36_run0_eq

private def box27689_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram36_run0 0 0 3 7 (60408970854731) false).map Grid.toRows)
private def box27689_8_gram36_left : Option (Grid 12) := box27689_8_gram36_leftRows.map Grid.ofRows
private theorem box27689_8_gram36_left_eq : splitChild? row27689Orientation.signs box27689_8_gram36_run0 0 0 3 7 (60408970854731) false = box27689_8_gram36_left := by decide +kernel

private def box27689_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram36_run0 0 0 3 7 (60408970854731) true).map Grid.toRows)
private def box27689_8_gram36_right : Option (Grid 12) := box27689_8_gram36_rightRows.map Grid.ofRows
private theorem box27689_8_gram36_right_eq : splitChild? row27689Orientation.signs box27689_8_gram36_run0 0 0 3 7 (60408970854731) true = box27689_8_gram36_right := by decide +kernel

private def box27689_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram36_left.bind (run row27689Orientation.signs 32 0x21b881a78275b175a1752175b26575a3b19385735273215385a253a2b5627532b571857132a0914052b6b26575a352a3b193b273a273827352732173a073b571537140313270b387a387b17575a3b19381739143537143717031))).map Grid.toRows)
private def box27689_8_gram37_run0 : Option (Grid 12) := box27689_8_gram37_run0Rows.map Grid.ofRows
private theorem box27689_8_gram37_run0_eq : (box27689_8_gram36_left.bind (run row27689Orientation.signs 32 0x21b881a78275b175a1752175b26575a3b19385735273215385a253a2b5627532b571857132a0914052b6b26575a352a3b193b273a273827352732173a073b571537140313270b387a387b17575a3b19381739143537143717031)) = box27689_8_gram37_run0 := by decide +kernel

private def box27689_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram37_run0.bind (run row27689Orientation.signs 13 0x21b881a78275b175a1752175b26575a3b19385735273215385a2))).map Grid.toRows)
private def box27689_8_gram37_run32 : Option (Grid 12) := box27689_8_gram37_run32Rows.map Grid.ofRows
private theorem box27689_8_gram37_run32_eq : (box27689_8_gram37_run0.bind (run row27689Orientation.signs 13 0x21b881a78275b175a1752175b26575a3b19385735273215385a2)) = box27689_8_gram37_run32 := by decide +kernel

private theorem box27689_8_gram37_run : box27689_8_gram36_left.bind (run row27689Orientation.signs 45 0x21b881a78275b175a1752175b26575a3b19385735273215385a253a2b5627532b571857132a0914052b6b26575a352a3b193b273a273827352732173a073b571537140313270b387a387b17575a3b19381739143537143717031) = box27689_8_gram37_run32 :=
  run_from_eq row27689Orientation.signs 32 13 0x21b881a78275b175a1752175b26575a3b19385735273215385a253a2b5627532b571857132a0914052b6b26575a352a3b193b273a273827352732173a073b571537140313270b387a387b17575a3b19381739143537143717031 box27689_8_gram37_run0_eq (box27689_8_gram37_run32_eq)

def box27689_8_gram37 : Tree 12 := .close 45 0x21b881a78275b175a1752175b26575a3b19385735273215385a253a2b5627532b571857132a0914052b6b26575a352a3b193b273a273827352732173a073b571537140313270b387a387b17575a3b19381739143537143717031
private theorem box27689_8_gram37_checked : box27689_8_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram37_run (by decide +kernel)

private def box27689_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram36_right.bind (run row27689Orientation.signs 32 0x816286b182b1b26121b061b821b7b1756175b265b084b17475a35273b072b56286b176b1b2815371b26186217621b49052b6b17561755273b072b562b57176216175b26575a3b193527376b25371914052b661a575a3b27382732173b571537140313270b387a387a187b17575a3b193b083817380739143537143717031))).map Grid.toRows)
private def box27689_8_gram38_run0 : Option (Grid 12) := box27689_8_gram38_run0Rows.map Grid.ofRows
private theorem box27689_8_gram38_run0_eq : (box27689_8_gram36_right.bind (run row27689Orientation.signs 32 0x816286b182b1b26121b061b821b7b1756175b265b084b17475a35273b072b56286b176b1b2815371b26186217621b49052b6b17561755273b072b562b57176216175b26575a3b193527376b25371914052b661a575a3b27382732173b571537140313270b387a387a187b17575a3b193b083817380739143537143717031)) = box27689_8_gram38_run0 := by decide +kernel

private def box27689_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram38_run0.bind (run row27689Orientation.signs 31 0x816286b182b1b26121b061b821b7b1756175b265b084b17475a35273b072b56286b176b1b2815371b26186217621b49052b6b17561755273b072b562b571))).map Grid.toRows)
private def box27689_8_gram38_run32 : Option (Grid 12) := box27689_8_gram38_run32Rows.map Grid.ofRows
private theorem box27689_8_gram38_run32_eq : (box27689_8_gram38_run0.bind (run row27689Orientation.signs 31 0x816286b182b1b26121b061b821b7b1756175b265b084b17475a35273b072b56286b176b1b2815371b26186217621b49052b6b17561755273b072b562b571)) = box27689_8_gram38_run32 := by decide +kernel

private theorem box27689_8_gram38_run : box27689_8_gram36_right.bind (run row27689Orientation.signs 63 0x816286b182b1b26121b061b821b7b1756175b265b084b17475a35273b072b56286b176b1b2815371b26186217621b49052b6b17561755273b072b562b57176216175b26575a3b193527376b25371914052b661a575a3b27382732173b571537140313270b387a387a187b17575a3b193b083817380739143537143717031) = box27689_8_gram38_run32 :=
  run_from_eq row27689Orientation.signs 32 31 0x816286b182b1b26121b061b821b7b1756175b265b084b17475a35273b072b56286b176b1b2815371b26186217621b49052b6b17561755273b072b562b57176216175b26575a3b193527376b25371914052b661a575a3b27382732173b571537140313270b387a387a187b17575a3b193b083817380739143537143717031 box27689_8_gram38_run0_eq (box27689_8_gram38_run32_eq)

def box27689_8_gram38 : Tree 12 := .close 63 0x816286b182b1b26121b061b821b7b1756175b265b084b17475a35273b072b56286b176b1b2815371b26186217621b49052b6b17561755273b072b562b57176216175b26575a3b193527376b25371914052b661a575a3b27382732173b571537140313270b387a387a187b17575a3b193b083817380739143537143717031
private theorem box27689_8_gram38_checked : box27689_8_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram38_run (by decide +kernel)

def box27689_8_gram36 : Tree 12 := .split 4 0x914075a340314371 3 7 (60408970854731) box27689_8_gram37 box27689_8_gram38
private theorem box27689_8_gram36_checked : box27689_8_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram36_run box27689_8_gram36_left_eq box27689_8_gram36_right_eq box27689_8_gram37_checked box27689_8_gram38_checked

private def box27689_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram35_right.bind (run row27689Orientation.signs 11 0x705150737051507370515371503175a35073537175a3))).map Grid.toRows)
private def box27689_8_gram39_run0 : Option (Grid 12) := box27689_8_gram39_run0Rows.map Grid.ofRows
private theorem box27689_8_gram39_run0_eq : (box27689_8_gram35_right.bind (run row27689Orientation.signs 11 0x705150737051507370515371503175a35073537175a3)) = box27689_8_gram39_run0 := by decide +kernel

private theorem box27689_8_gram39_run : box27689_8_gram35_right.bind (run row27689Orientation.signs 11 0x705150737051507370515371503175a35073537175a3) = box27689_8_gram39_run0 :=
  box27689_8_gram39_run0_eq

private def box27689_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram39_run0 0 0 3 7 (60408970854731) false).map Grid.toRows)
private def box27689_8_gram39_left : Option (Grid 12) := box27689_8_gram39_leftRows.map Grid.ofRows
private theorem box27689_8_gram39_left_eq : splitChild? row27689Orientation.signs box27689_8_gram39_run0 0 0 3 7 (60408970854731) false = box27689_8_gram39_left := by decide +kernel

private def box27689_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram39_run0 0 0 3 7 (60408970854731) true).map Grid.toRows)
private def box27689_8_gram39_right : Option (Grid 12) := box27689_8_gram39_rightRows.map Grid.ofRows
private theorem box27689_8_gram39_right_eq : splitChild? row27689Orientation.signs box27689_8_gram39_run0 0 0 3 7 (60408970854731) true = box27689_8_gram39_right := by decide +kernel

private def box27689_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram39_left.bind (run row27689Orientation.signs 10 0x52b652a3b573b273a2733270b387a38753717031))).map Grid.toRows)
private def box27689_8_gram40_run0 : Option (Grid 12) := box27689_8_gram40_run0Rows.map Grid.ofRows
private theorem box27689_8_gram40_run0_eq : (box27689_8_gram39_left.bind (run row27689Orientation.signs 10 0x52b652a3b573b273a2733270b387a38753717031)) = box27689_8_gram40_run0 := by decide +kernel

private theorem box27689_8_gram40_run : box27689_8_gram39_left.bind (run row27689Orientation.signs 10 0x52b652a3b573b273a2733270b387a38753717031) = box27689_8_gram40_run0 :=
  box27689_8_gram40_run0_eq

def box27689_8_gram40 : Tree 12 := .close 10 0x52b652a3b573b273a2733270b387a38753717031
private theorem box27689_8_gram40_checked : box27689_8_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram40_run (by decide +kernel)

private def box27689_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram39_right.bind (run row27689Orientation.signs 19 0x715252b675a352a3b573b273a2732173537132a0a387b37575a3b573a273a073537170313270))).map Grid.toRows)
private def box27689_8_gram41_run0 : Option (Grid 12) := box27689_8_gram41_run0Rows.map Grid.ofRows
private theorem box27689_8_gram41_run0_eq : (box27689_8_gram39_right.bind (run row27689Orientation.signs 19 0x715252b675a352a3b573b273a2732173537132a0a387b37575a3b573a273a073537170313270)) = box27689_8_gram41_run0 := by decide +kernel

private theorem box27689_8_gram41_run : box27689_8_gram39_right.bind (run row27689Orientation.signs 19 0x715252b675a352a3b573b273a2732173537132a0a387b37575a3b573a273a073537170313270) = box27689_8_gram41_run0 :=
  box27689_8_gram41_run0_eq

def box27689_8_gram41 : Tree 12 := .close 19 0x715252b675a352a3b573b273a2732173537132a0a387b37575a3b573a273a073537170313270
private theorem box27689_8_gram41_checked : box27689_8_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram41_run (by decide +kernel)

def box27689_8_gram39 : Tree 12 := .split 11 0x705150737051507370515371503175a35073537175a3 3 7 (60408970854731) box27689_8_gram40 box27689_8_gram41
private theorem box27689_8_gram39_checked : box27689_8_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram39_run box27689_8_gram39_left_eq box27689_8_gram39_right_eq box27689_8_gram40_checked box27689_8_gram41_checked

def box27689_8_gram35 : Tree 12 := .split 1 0xa387 1 7 (-56896366629870) box27689_8_gram36 box27689_8_gram39
private theorem box27689_8_gram35_checked : box27689_8_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram35_run box27689_8_gram35_left_eq box27689_8_gram35_right_eq box27689_8_gram36_checked box27689_8_gram39_checked

def box27689_8_gram31 : Tree 12 := .split 5 0x43a7a471a187a0877031 3 7 (49124060435795) box27689_8_gram32 box27689_8_gram35
private theorem box27689_8_gram31_checked : box27689_8_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram31_run box27689_8_gram31_left_eq box27689_8_gram31_right_eq box27689_8_gram32_checked box27689_8_gram35_checked

private def box27689_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram30_right.bind (run row27689Orientation.signs 32 0x2173213032102173213032102173213032102173213032102173b571537121303210b17575a3217321303210b1732173213032102173213032102173213032102173537121303270a1877031))).map Grid.toRows)
private def box27689_8_gram42_run0 : Option (Grid 12) := box27689_8_gram42_run0Rows.map Grid.ofRows
private theorem box27689_8_gram42_run0_eq : (box27689_8_gram30_right.bind (run row27689Orientation.signs 32 0x2173213032102173213032102173213032102173213032102173b571537121303210b17575a3217321303210b1732173213032102173213032102173213032102173537121303270a1877031)) = box27689_8_gram42_run0 := by decide +kernel

private def box27689_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram42_run0.bind (run row27689Orientation.signs 6 0x217321303210217321303210))).map Grid.toRows)
private def box27689_8_gram42_run32 : Option (Grid 12) := box27689_8_gram42_run32Rows.map Grid.ofRows
private theorem box27689_8_gram42_run32_eq : (box27689_8_gram42_run0.bind (run row27689Orientation.signs 6 0x217321303210217321303210)) = box27689_8_gram42_run32 := by decide +kernel

private theorem box27689_8_gram42_run : box27689_8_gram30_right.bind (run row27689Orientation.signs 38 0x2173213032102173213032102173213032102173213032102173b571537121303210b17575a3217321303210b1732173213032102173213032102173213032102173537121303270a1877031) = box27689_8_gram42_run32 :=
  run_from_eq row27689Orientation.signs 32 6 0x2173213032102173213032102173213032102173213032102173b571537121303210b17575a3217321303210b1732173213032102173213032102173213032102173537121303270a1877031 box27689_8_gram42_run0_eq (box27689_8_gram42_run32_eq)

private def box27689_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram42_run32 0 0 3 7 (49124060435795) false).map Grid.toRows)
private def box27689_8_gram42_left : Option (Grid 12) := box27689_8_gram42_leftRows.map Grid.ofRows
private theorem box27689_8_gram42_left_eq : splitChild? row27689Orientation.signs box27689_8_gram42_run32 0 0 3 7 (49124060435795) false = box27689_8_gram42_left := by decide +kernel

private def box27689_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram42_run32 0 0 3 7 (49124060435795) true).map Grid.toRows)
private def box27689_8_gram42_right : Option (Grid 12) := box27689_8_gram42_rightRows.map Grid.ofRows
private theorem box27689_8_gram42_right_eq : splitChild? row27689Orientation.signs box27689_8_gram42_run32 0 0 3 7 (49124060435795) true = box27689_8_gram42_right := by decide +kernel

private def box27689_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram42_left.bind (run row27689Orientation.signs 9 0x52b6b573b273527353713210b38775a32173))).map Grid.toRows)
private def box27689_8_gram43_run0 : Option (Grid 12) := box27689_8_gram43_run0Rows.map Grid.ofRows
private theorem box27689_8_gram43_run0_eq : (box27689_8_gram42_left.bind (run row27689Orientation.signs 9 0x52b6b573b273527353713210b38775a32173)) = box27689_8_gram43_run0 := by decide +kernel

private theorem box27689_8_gram43_run : box27689_8_gram42_left.bind (run row27689Orientation.signs 9 0x52b6b573b273527353713210b38775a32173) = box27689_8_gram43_run0 :=
  box27689_8_gram43_run0_eq

def box27689_8_gram43 : Tree 12 := .close 9 0x52b6b573b273527353713210b38775a32173
private theorem box27689_8_gram43_checked : box27689_8_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram43_run (by decide +kernel)

private def box27689_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram42_right.bind (run row27689Orientation.signs 32 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3b573b273a2735273b173b372b5627532537152b6b26575a3b2735273b5627532b5715371321052b6b375b26575a3b2735273b1732173b562b57153712130321052b6b375b26575a3b2735273b1732173b571b37153712130321052b6b17575a3b273b1732173b571b371537121303210a387b17575a3b1732173b37121303210))).map Grid.toRows)
private def box27689_8_gram44_run0 : Option (Grid 12) := box27689_8_gram44_run0Rows.map Grid.ofRows
private theorem box27689_8_gram44_run0_eq : (box27689_8_gram42_right.bind (run row27689Orientation.signs 32 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3b573b273a2735273b173b372b5627532537152b6b26575a3b2735273b5627532b5715371321052b6b375b26575a3b2735273b1732173b562b57153712130321052b6b375b26575a3b2735273b1732173b571b37153712130321052b6b17575a3b273b1732173b571b371537121303210a387b17575a3b1732173b37121303210)) = box27689_8_gram44_run0 := by decide +kernel

private def box27689_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram44_run0.bind (run row27689Orientation.signs 32 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3b573b273a2735273b173b372b5627532537152b6b26575a3b2735273b5627532b5715371321052b6b375b26575a3b2735273b1732173b562b571537121303210))).map Grid.toRows)
private def box27689_8_gram44_run32 : Option (Grid 12) := box27689_8_gram44_run32Rows.map Grid.ofRows
private theorem box27689_8_gram44_run32_eq : (box27689_8_gram44_run0.bind (run row27689Orientation.signs 32 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3b573b273a2735273b173b372b5627532537152b6b26575a3b2735273b5627532b5715371321052b6b375b26575a3b2735273b1732173b562b571537121303210)) = box27689_8_gram44_run32 := by decide +kernel

private def box27689_8_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram44_run32.bind (run row27689Orientation.signs 16 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3))).map Grid.toRows)
private def box27689_8_gram44_run64 : Option (Grid 12) := box27689_8_gram44_run64Rows.map Grid.ofRows
private theorem box27689_8_gram44_run64_eq : (box27689_8_gram44_run32.bind (run row27689Orientation.signs 16 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3)) = box27689_8_gram44_run64 := by decide +kernel

private theorem box27689_8_gram44_run : box27689_8_gram42_right.bind (run row27689Orientation.signs 80 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3b573b273a2735273b173b372b5627532537152b6b26575a3b2735273b5627532b5715371321052b6b375b26575a3b2735273b1732173b562b57153712130321052b6b375b26575a3b2735273b1732173b571b37153712130321052b6b17575a3b273b1732173b571b371537121303210a387b17575a3b1732173b37121303210) = box27689_8_gram44_run64 :=
  run_from_eq row27689Orientation.signs 32 48 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3b573b273a2735273b173b372b5627532537152b6b26575a3b2735273b5627532b5715371321052b6b375b26575a3b2735273b1732173b562b57153712130321052b6b375b26575a3b2735273b1732173b571b37153712130321052b6b17575a3b273b1732173b571b371537121303210a387b17575a3b1732173b37121303210 box27689_8_gram44_run0_eq (run_from_eq row27689Orientation.signs 32 16 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3b573b273a2735273b173b372b5627532537152b6b26575a3b2735273b5627532b5715371321052b6b375b26575a3b2735273b1732173b562b571537121303210 box27689_8_gram44_run32_eq (box27689_8_gram44_run64_eq))

def box27689_8_gram44 : Tree 12 := .close 80 0xb281827182512130321032b721b785a781a752b621a5b375b175a175b26575a3b573b273a2735273b173b372b5627532537152b6b26575a3b2735273b5627532b5715371321052b6b375b26575a3b2735273b1732173b562b57153712130321052b6b375b26575a3b2735273b1732173b571b37153712130321052b6b17575a3b273b1732173b571b371537121303210a387b17575a3b1732173b37121303210
private theorem box27689_8_gram44_checked : box27689_8_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram44_run (by decide +kernel)

def box27689_8_gram42 : Tree 12 := .split 38 0x2173213032102173213032102173213032102173213032102173b571537121303210b17575a3217321303210b1732173213032102173213032102173213032102173537121303270a1877031 3 7 (49124060435795) box27689_8_gram43 box27689_8_gram44
private theorem box27689_8_gram42_checked : box27689_8_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram42_run box27689_8_gram42_left_eq box27689_8_gram42_right_eq box27689_8_gram43_checked box27689_8_gram44_checked

def box27689_8_gram30 : Tree 12 := .split 6 0xb481b173b175b573b38775a3 1 7 (-45341255885944) box27689_8_gram31 box27689_8_gram42
private theorem box27689_8_gram30_checked : box27689_8_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram30_run box27689_8_gram30_left_eq box27689_8_gram30_right_eq box27689_8_gram31_checked box27689_8_gram42_checked

private theorem box27689_8_gram45_run : box27689_8_gram29_right.bind (run row27689Orientation.signs 0 0x0) = box27689_8_gram29_right :=
  run_from_zero row27689Orientation.signs 0 box27689_8_gram29_right

private def box27689_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram29_right 0 0 1 7 (-45341255885944) false).map Grid.toRows)
private def box27689_8_gram45_left : Option (Grid 12) := box27689_8_gram45_leftRows.map Grid.ofRows
private theorem box27689_8_gram45_left_eq : splitChild? row27689Orientation.signs box27689_8_gram29_right 0 0 1 7 (-45341255885944) false = box27689_8_gram45_left := by decide +kernel

private def box27689_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram29_right 0 0 1 7 (-45341255885944) true).map Grid.toRows)
private def box27689_8_gram45_right : Option (Grid 12) := box27689_8_gram45_rightRows.map Grid.ofRows
private theorem box27689_8_gram45_right_eq : splitChild? row27689Orientation.signs box27689_8_gram29_right 0 0 1 7 (-45341255885944) true = box27689_8_gram45_right := by decide +kernel

private def box27689_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram45_left.bind (run row27689Orientation.signs 5 0x75a375a1a471a1878271))).map Grid.toRows)
private def box27689_8_gram46_run0 : Option (Grid 12) := box27689_8_gram46_run0Rows.map Grid.ofRows
private theorem box27689_8_gram46_run0_eq : (box27689_8_gram45_left.bind (run row27689Orientation.signs 5 0x75a375a1a471a1878271)) = box27689_8_gram46_run0 := by decide +kernel

private theorem box27689_8_gram46_run : box27689_8_gram45_left.bind (run row27689Orientation.signs 5 0x75a375a1a471a1878271) = box27689_8_gram46_run0 :=
  box27689_8_gram46_run0_eq

private def box27689_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram46_run0 0 0 3 7 (94263702111541) false).map Grid.toRows)
private def box27689_8_gram46_left : Option (Grid 12) := box27689_8_gram46_leftRows.map Grid.ofRows
private theorem box27689_8_gram46_left_eq : splitChild? row27689Orientation.signs box27689_8_gram46_run0 0 0 3 7 (94263702111541) false = box27689_8_gram46_left := by decide +kernel

private def box27689_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram46_run0 0 0 3 7 (94263702111541) true).map Grid.toRows)
private def box27689_8_gram46_right : Option (Grid 12) := box27689_8_gram46_rightRows.map Grid.ofRows
private theorem box27689_8_gram46_right_eq : splitChild? row27689Orientation.signs box27689_8_gram46_run0 0 0 3 7 (94263702111541) true = box27689_8_gram46_right := by decide +kernel

private def box27689_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram46_left.bind (run row27689Orientation.signs 2 0x43a7a387))).map Grid.toRows)
private def box27689_8_gram47_run0 : Option (Grid 12) := box27689_8_gram47_run0Rows.map Grid.ofRows
private theorem box27689_8_gram47_run0_eq : (box27689_8_gram46_left.bind (run row27689Orientation.signs 2 0x43a7a387)) = box27689_8_gram47_run0 := by decide +kernel

private theorem box27689_8_gram47_run : box27689_8_gram46_left.bind (run row27689Orientation.signs 2 0x43a7a387) = box27689_8_gram47_run0 :=
  box27689_8_gram47_run0_eq

private def box27689_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram47_run0 0 0 1 7 (-56896366629870) false).map Grid.toRows)
private def box27689_8_gram47_left : Option (Grid 12) := box27689_8_gram47_leftRows.map Grid.ofRows
private theorem box27689_8_gram47_left_eq : splitChild? row27689Orientation.signs box27689_8_gram47_run0 0 0 1 7 (-56896366629870) false = box27689_8_gram47_left := by decide +kernel

private def box27689_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram47_run0 0 0 1 7 (-56896366629870) true).map Grid.toRows)
private def box27689_8_gram47_right : Option (Grid 12) := box27689_8_gram47_rightRows.map Grid.ofRows
private theorem box27689_8_gram47_right_eq : splitChild? row27689Orientation.signs box27689_8_gram47_run0 0 0 1 7 (-56896366629870) true = box27689_8_gram47_right := by decide +kernel

private def box27689_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram47_left.bind (run row27689Orientation.signs 14 0x70515031b37575a3b573537161a5b37575a3a1735073537182717031))).map Grid.toRows)
private def box27689_8_gram48_run0 : Option (Grid 12) := box27689_8_gram48_run0Rows.map Grid.ofRows
private theorem box27689_8_gram48_run0_eq : (box27689_8_gram47_left.bind (run row27689Orientation.signs 14 0x70515031b37575a3b573537161a5b37575a3a1735073537182717031)) = box27689_8_gram48_run0 := by decide +kernel

private theorem box27689_8_gram48_run : box27689_8_gram47_left.bind (run row27689Orientation.signs 14 0x70515031b37575a3b573537161a5b37575a3a1735073537182717031) = box27689_8_gram48_run0 :=
  box27689_8_gram48_run0_eq

private def box27689_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram48_run0 0 0 3 7 (82978791692604) false).map Grid.toRows)
private def box27689_8_gram48_left : Option (Grid 12) := box27689_8_gram48_leftRows.map Grid.ofRows
private theorem box27689_8_gram48_left_eq : splitChild? row27689Orientation.signs box27689_8_gram48_run0 0 0 3 7 (82978791692604) false = box27689_8_gram48_left := by decide +kernel

private def box27689_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram48_run0 0 0 3 7 (82978791692604) true).map Grid.toRows)
private def box27689_8_gram48_right : Option (Grid 12) := box27689_8_gram48_rightRows.map Grid.ofRows
private theorem box27689_8_gram48_right_eq : splitChild? row27689Orientation.signs box27689_8_gram48_run0 0 0 3 7 (82978791692604) true = box27689_8_gram48_right := by decide +kernel

private def box27689_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram48_left.bind (run row27689Orientation.signs 32 0x218621a58275617585b475a3b4938573a2735273b372b56286b176b1b781b28154715371b2618621762152b6b176617575a3b193b573527353717621b2a8b375617575a3ba73b573827321733270a387a18761a5b375a17381739143537143717031))).map Grid.toRows)
private def box27689_8_gram49_run0 : Option (Grid 12) := box27689_8_gram49_run0Rows.map Grid.ofRows
private theorem box27689_8_gram49_run0_eq : (box27689_8_gram48_left.bind (run row27689Orientation.signs 32 0x218621a58275617585b475a3b4938573a2735273b372b56286b176b1b781b28154715371b2618621762152b6b176617575a3b193b573527353717621b2a8b375617575a3ba73b573827321733270a387a18761a5b375a17381739143537143717031)) = box27689_8_gram49_run0 := by decide +kernel

private def box27689_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram49_run0.bind (run row27689Orientation.signs 17 0x218621a58275617585b475a3b4938573a2735273b372b56286b176b1b781b2815471))).map Grid.toRows)
private def box27689_8_gram49_run32 : Option (Grid 12) := box27689_8_gram49_run32Rows.map Grid.ofRows
private theorem box27689_8_gram49_run32_eq : (box27689_8_gram49_run0.bind (run row27689Orientation.signs 17 0x218621a58275617585b475a3b4938573a2735273b372b56286b176b1b781b2815471)) = box27689_8_gram49_run32 := by decide +kernel

private theorem box27689_8_gram49_run : box27689_8_gram48_left.bind (run row27689Orientation.signs 49 0x218621a58275617585b475a3b4938573a2735273b372b56286b176b1b781b28154715371b2618621762152b6b176617575a3b193b573527353717621b2a8b375617575a3ba73b573827321733270a387a18761a5b375a17381739143537143717031) = box27689_8_gram49_run32 :=
  run_from_eq row27689Orientation.signs 32 17 0x218621a58275617585b475a3b4938573a2735273b372b56286b176b1b781b28154715371b2618621762152b6b176617575a3b193b573527353717621b2a8b375617575a3ba73b573827321733270a387a18761a5b375a17381739143537143717031 box27689_8_gram49_run0_eq (box27689_8_gram49_run32_eq)

def box27689_8_gram49 : Tree 12 := .close 49 0x218621a58275617585b475a3b4938573a2735273b372b56286b176b1b781b28154715371b2618621762152b6b176617575a3b193b573527353717621b2a8b375617575a3ba73b573827321733270a387a18761a5b375a17381739143537143717031
private theorem box27689_8_gram49_checked : box27689_8_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram49_run (by decide +kernel)

private def box27689_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram48_right.bind (run row27689Orientation.signs 32 0xb76575a3b573b56276525371762152b6617575a352a3b573a27376b2b2815371827121803270a387b17575a3b193b573827381738073914353714371327170313270))).map Grid.toRows)
private def box27689_8_gram50_run0 : Option (Grid 12) := box27689_8_gram50_run0Rows.map Grid.ofRows
private theorem box27689_8_gram50_run0_eq : (box27689_8_gram48_right.bind (run row27689Orientation.signs 32 0xb76575a3b573b56276525371762152b6617575a352a3b573a27376b2b2815371827121803270a387b17575a3b193b573827381738073914353714371327170313270)) = box27689_8_gram50_run0 := by decide +kernel

private def box27689_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram50_run0.bind (run row27689Orientation.signs 1 0xb765))).map Grid.toRows)
private def box27689_8_gram50_run32 : Option (Grid 12) := box27689_8_gram50_run32Rows.map Grid.ofRows
private theorem box27689_8_gram50_run32_eq : (box27689_8_gram50_run0.bind (run row27689Orientation.signs 1 0xb765)) = box27689_8_gram50_run32 := by decide +kernel

private theorem box27689_8_gram50_run : box27689_8_gram48_right.bind (run row27689Orientation.signs 33 0xb76575a3b573b56276525371762152b6617575a352a3b573a27376b2b2815371827121803270a387b17575a3b193b573827381738073914353714371327170313270) = box27689_8_gram50_run32 :=
  run_from_eq row27689Orientation.signs 32 1 0xb76575a3b573b56276525371762152b6617575a352a3b573a27376b2b2815371827121803270a387b17575a3b193b573827381738073914353714371327170313270 box27689_8_gram50_run0_eq (box27689_8_gram50_run32_eq)

def box27689_8_gram50 : Tree 12 := .close 33 0xb76575a3b573b56276525371762152b6617575a352a3b573a27376b2b2815371827121803270a387b17575a3b193b573827381738073914353714371327170313270
private theorem box27689_8_gram50_checked : box27689_8_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram50_run (by decide +kernel)

def box27689_8_gram48 : Tree 12 := .split 14 0x70515031b37575a3b573537161a5b37575a3a1735073537182717031 3 7 (82978791692604) box27689_8_gram49 box27689_8_gram50
private theorem box27689_8_gram48_checked : box27689_8_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram48_run box27689_8_gram48_left_eq box27689_8_gram48_right_eq box27689_8_gram49_checked box27689_8_gram50_checked

private def box27689_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram47_right.bind (run row27689Orientation.signs 5 0x61a5a18775a381737031))).map Grid.toRows)
private def box27689_8_gram51_run0 : Option (Grid 12) := box27689_8_gram51_run0Rows.map Grid.ofRows
private theorem box27689_8_gram51_run0_eq : (box27689_8_gram47_right.bind (run row27689Orientation.signs 5 0x61a5a18775a381737031)) = box27689_8_gram51_run0 := by decide +kernel

private theorem box27689_8_gram51_run : box27689_8_gram47_right.bind (run row27689Orientation.signs 5 0x61a5a18775a381737031) = box27689_8_gram51_run0 :=
  box27689_8_gram51_run0_eq

private def box27689_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram51_run0 0 0 3 7 (82978791692604) false).map Grid.toRows)
private def box27689_8_gram51_left : Option (Grid 12) := box27689_8_gram51_leftRows.map Grid.ofRows
private theorem box27689_8_gram51_left_eq : splitChild? row27689Orientation.signs box27689_8_gram51_run0 0 0 3 7 (82978791692604) false = box27689_8_gram51_left := by decide +kernel

private def box27689_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram51_run0 0 0 3 7 (82978791692604) true).map Grid.toRows)
private def box27689_8_gram51_right : Option (Grid 12) := box27689_8_gram51_rightRows.map Grid.ofRows
private theorem box27689_8_gram51_right_eq : splitChild? row27689Orientation.signs box27689_8_gram51_run0 0 0 3 7 (82978791692604) true = box27689_8_gram51_right := by decide +kernel

private def box27689_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram51_left.bind (run row27689Orientation.signs 21 0x715252b6b562b571b2a8b17575a352a3b193ba73a2738273527321733270a387b3759143537143717031))).map Grid.toRows)
private def box27689_8_gram52_run0 : Option (Grid 12) := box27689_8_gram52_run0Rows.map Grid.ofRows
private theorem box27689_8_gram52_run0_eq : (box27689_8_gram51_left.bind (run row27689Orientation.signs 21 0x715252b6b562b571b2a8b17575a352a3b193ba73a2738273527321733270a387b3759143537143717031)) = box27689_8_gram52_run0 := by decide +kernel

private theorem box27689_8_gram52_run : box27689_8_gram51_left.bind (run row27689Orientation.signs 21 0x715252b6b562b571b2a8b17575a352a3b193ba73a2738273527321733270a387b3759143537143717031) = box27689_8_gram52_run0 :=
  box27689_8_gram52_run0_eq

def box27689_8_gram52 : Tree 12 := .close 21 0x715252b6b562b571b2a8b17575a352a3b193ba73a2738273527321733270a387b3759143537143717031
private theorem box27689_8_gram52_checked : box27689_8_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram52_run (by decide +kernel)

private def box27689_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram51_right.bind (run row27689Orientation.signs 27 0xb083807370b2b072b781b261b176617575a3b193b083537176212180a387b375617575a3b57382738173807391435371437170313270))).map Grid.toRows)
private def box27689_8_gram53_run0 : Option (Grid 12) := box27689_8_gram53_run0Rows.map Grid.ofRows
private theorem box27689_8_gram53_run0_eq : (box27689_8_gram51_right.bind (run row27689Orientation.signs 27 0xb083807370b2b072b781b261b176617575a3b193b083537176212180a387b375617575a3b57382738173807391435371437170313270)) = box27689_8_gram53_run0 := by decide +kernel

private theorem box27689_8_gram53_run : box27689_8_gram51_right.bind (run row27689Orientation.signs 27 0xb083807370b2b072b781b261b176617575a3b193b083537176212180a387b375617575a3b57382738173807391435371437170313270) = box27689_8_gram53_run0 :=
  box27689_8_gram53_run0_eq

def box27689_8_gram53 : Tree 12 := .close 27 0xb083807370b2b072b781b261b176617575a3b193b083537176212180a387b375617575a3b57382738173807391435371437170313270
private theorem box27689_8_gram53_checked : box27689_8_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram53_run (by decide +kernel)

def box27689_8_gram51 : Tree 12 := .split 5 0x61a5a18775a381737031 3 7 (82978791692604) box27689_8_gram52 box27689_8_gram53
private theorem box27689_8_gram51_checked : box27689_8_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram51_run box27689_8_gram51_left_eq box27689_8_gram51_right_eq box27689_8_gram52_checked box27689_8_gram53_checked

def box27689_8_gram47 : Tree 12 := .split 2 0x43a7a387 1 7 (-56896366629870) box27689_8_gram48 box27689_8_gram51
private theorem box27689_8_gram47_checked : box27689_8_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram47_run box27689_8_gram47_left_eq box27689_8_gram47_right_eq box27689_8_gram48_checked box27689_8_gram51_checked

private def box27689_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram46_right.bind (run row27689Orientation.signs 9 0x75a3537175a3537175a3a387507332717031))).map Grid.toRows)
private def box27689_8_gram54_run0 : Option (Grid 12) := box27689_8_gram54_run0Rows.map Grid.ofRows
private theorem box27689_8_gram54_run0_eq : (box27689_8_gram46_right.bind (run row27689Orientation.signs 9 0x75a3537175a3537175a3a387507332717031)) = box27689_8_gram54_run0 := by decide +kernel

private theorem box27689_8_gram54_run : box27689_8_gram46_right.bind (run row27689Orientation.signs 9 0x75a3537175a3537175a3a387507332717031) = box27689_8_gram54_run0 :=
  box27689_8_gram54_run0_eq

private def box27689_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram54_run0 0 0 1 7 (-56896366629870) false).map Grid.toRows)
private def box27689_8_gram54_left : Option (Grid 12) := box27689_8_gram54_leftRows.map Grid.ofRows
private theorem box27689_8_gram54_left_eq : splitChild? row27689Orientation.signs box27689_8_gram54_run0 0 0 1 7 (-56896366629870) false = box27689_8_gram54_left := by decide +kernel

private def box27689_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram54_run0 0 0 1 7 (-56896366629870) true).map Grid.toRows)
private def box27689_8_gram54_right : Option (Grid 12) := box27689_8_gram54_rightRows.map Grid.ofRows
private theorem box27689_8_gram54_right_eq : splitChild? row27689Orientation.signs box27689_8_gram54_run0 0 0 1 7 (-56896366629870) true = box27689_8_gram54_right := by decide +kernel

private def box27689_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram54_left.bind (run row27689Orientation.signs 4 0x73a575a353717531))).map Grid.toRows)
private def box27689_8_gram55_run0 : Option (Grid 12) := box27689_8_gram55_run0Rows.map Grid.ofRows
private theorem box27689_8_gram55_run0_eq : (box27689_8_gram54_left.bind (run row27689Orientation.signs 4 0x73a575a353717531)) = box27689_8_gram55_run0 := by decide +kernel

private theorem box27689_8_gram55_run : box27689_8_gram54_left.bind (run row27689Orientation.signs 4 0x73a575a353717531) = box27689_8_gram55_run0 :=
  box27689_8_gram55_run0_eq

def box27689_8_gram55 : Tree 12 := .close 4 0x73a575a353717531
private theorem box27689_8_gram55_checked : box27689_8_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram55_run (by decide +kernel)

private def box27689_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram54_right.bind (run row27689Orientation.signs 32 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93b07286b1b781b48164715471b2617621b490a94085a784a7b576b176b3756175b193b083b072b371b261403176212180b576b17664756175b19382737621218032706485b375617575a3b57385738273807353714351a0517051327061a5a17575a3a471547153717051a18775a38173a0739143867153714371a05170315031))).map Grid.toRows)
private def box27689_8_gram56_run0 : Option (Grid 12) := box27689_8_gram56_run0Rows.map Grid.ofRows
private theorem box27689_8_gram56_run0_eq : (box27689_8_gram54_right.bind (run row27689Orientation.signs 32 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93b07286b1b781b48164715471b2617621b490a94085a784a7b576b176b3756175b193b083b072b371b261403176212180b576b17664756175b19382737621218032706485b375617575a3b57385738273807353714351a0517051327061a5a17575a3a471547153717051a18775a38173a0739143867153714371a05170315031)) = box27689_8_gram56_run0 := by decide +kernel

private def box27689_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram56_run0.bind (run row27689Orientation.signs 32 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93b07286b1b781b48164715471b2617621b490a94085a784a7b576b176b3756175b193b083b072b371b261403176212180b576b17664756175b193827376212180))).map Grid.toRows)
private def box27689_8_gram56_run32 : Option (Grid 12) := box27689_8_gram56_run32Rows.map Grid.ofRows
private theorem box27689_8_gram56_run32_eq : (box27689_8_gram56_run0.bind (run row27689Orientation.signs 32 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93b07286b1b781b48164715471b2617621b490a94085a784a7b576b176b3756175b193b083b072b371b261403176212180b576b17664756175b193827376212180)) = box27689_8_gram56_run32 := by decide +kernel

private def box27689_8_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram56_run32.bind (run row27689Orientation.signs 17 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93))).map Grid.toRows)
private def box27689_8_gram56_run64 : Option (Grid 12) := box27689_8_gram56_run64Rows.map Grid.ofRows
private theorem box27689_8_gram56_run64_eq : (box27689_8_gram56_run32.bind (run row27689Orientation.signs 17 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93)) = box27689_8_gram56_run64 := by decide +kernel

private theorem box27689_8_gram56_run : box27689_8_gram54_right.bind (run row27689Orientation.signs 81 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93b07286b1b781b48164715471b2617621b490a94085a784a7b576b176b3756175b193b083b072b371b261403176212180b576b17664756175b19382737621218032706485b375617575a3b57385738273807353714351a0517051327061a5a17575a3a471547153717051a18775a38173a0739143867153714371a05170315031) = box27689_8_gram56_run64 :=
  run_from_eq row27689Orientation.signs 32 49 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93b07286b1b781b48164715471b2617621b490a94085a784a7b576b176b3756175b193b083b072b371b261403176212180b576b17664756175b19382737621218032706485b375617575a3b57385738273807353714351a0517051327061a5a17575a3a471547153717051a18775a38173a0739143867153714371a05170315031 box27689_8_gram56_run0_eq (run_from_eq row27689Orientation.signs 32 17 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93b07286b1b781b48164715471b2617621b490a94085a784a7b576b176b3756175b193b083b072b371b261403176212180b576b17664756175b193827376212180 box27689_8_gram56_run32_eq (box27689_8_gram56_run64_eq))

def box27689_8_gram56 : Tree 12 := .close 81 0xb741b490b48040b9b7a8b176ba857685b485617586b485b480b4b584b184b084ba93b07286b1b781b48164715471b2617621b490a94085a784a7b576b176b3756175b193b083b072b371b261403176212180b576b17664756175b19382737621218032706485b375617575a3b57385738273807353714351a0517051327061a5a17575a3a471547153717051a18775a38173a0739143867153714371a05170315031
private theorem box27689_8_gram56_checked : box27689_8_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram56_run (by decide +kernel)

def box27689_8_gram54 : Tree 12 := .split 9 0x75a3537175a3537175a3a387507332717031 1 7 (-56896366629870) box27689_8_gram55 box27689_8_gram56
private theorem box27689_8_gram54_checked : box27689_8_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram54_run box27689_8_gram54_left_eq box27689_8_gram54_right_eq box27689_8_gram55_checked box27689_8_gram56_checked

def box27689_8_gram46 : Tree 12 := .split 5 0x75a375a1a471a1878271 3 7 (94263702111541) box27689_8_gram47 box27689_8_gram54
private theorem box27689_8_gram46_checked : box27689_8_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram46_run box27689_8_gram46_left_eq box27689_8_gram46_right_eq box27689_8_gram47_checked box27689_8_gram54_checked

private def box27689_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram45_right.bind (run row27689Orientation.signs 2 0x75a1a187))).map Grid.toRows)
private def box27689_8_gram57_run0 : Option (Grid 12) := box27689_8_gram57_run0Rows.map Grid.ofRows
private theorem box27689_8_gram57_run0_eq : (box27689_8_gram45_right.bind (run row27689Orientation.signs 2 0x75a1a187)) = box27689_8_gram57_run0 := by decide +kernel

private theorem box27689_8_gram57_run : box27689_8_gram45_right.bind (run row27689Orientation.signs 2 0x75a1a187) = box27689_8_gram57_run0 :=
  box27689_8_gram57_run0_eq

private def box27689_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram57_run0 0 0 3 7 (94263702111541) false).map Grid.toRows)
private def box27689_8_gram57_left : Option (Grid 12) := box27689_8_gram57_leftRows.map Grid.ofRows
private theorem box27689_8_gram57_left_eq : splitChild? row27689Orientation.signs box27689_8_gram57_run0 0 0 3 7 (94263702111541) false = box27689_8_gram57_left := by decide +kernel

private def box27689_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram57_run0 0 0 3 7 (94263702111541) true).map Grid.toRows)
private def box27689_8_gram57_right : Option (Grid 12) := box27689_8_gram57_rightRows.map Grid.ofRows
private theorem box27689_8_gram57_right_eq : splitChild? row27689Orientation.signs box27689_8_gram57_run0 0 0 3 7 (94263702111541) true = box27689_8_gram57_right := by decide +kernel

private def box27689_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram57_left.bind (run row27689Orientation.signs 4 0x75a3b573a38775a3))).map Grid.toRows)
private def box27689_8_gram58_run0 : Option (Grid 12) := box27689_8_gram58_run0Rows.map Grid.ofRows
private theorem box27689_8_gram58_run0_eq : (box27689_8_gram57_left.bind (run row27689Orientation.signs 4 0x75a3b573a38775a3)) = box27689_8_gram58_run0 := by decide +kernel

private theorem box27689_8_gram58_run : box27689_8_gram57_left.bind (run row27689Orientation.signs 4 0x75a3b573a38775a3) = box27689_8_gram58_run0 :=
  box27689_8_gram58_run0_eq

private def box27689_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram58_run0 0 0 1 7 (-33786145142018) false).map Grid.toRows)
private def box27689_8_gram58_left : Option (Grid 12) := box27689_8_gram58_leftRows.map Grid.ofRows
private theorem box27689_8_gram58_left_eq : splitChild? row27689Orientation.signs box27689_8_gram58_run0 0 0 1 7 (-33786145142018) false = box27689_8_gram58_left := by decide +kernel

private def box27689_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram58_run0 0 0 1 7 (-33786145142018) true).map Grid.toRows)
private def box27689_8_gram58_right : Option (Grid 12) := box27689_8_gram58_rightRows.map Grid.ofRows
private theorem box27689_8_gram58_right_eq : splitChild? row27689Orientation.signs box27689_8_gram58_run0 0 0 1 7 (-33786145142018) true = box27689_8_gram58_right := by decide +kernel

private def box27689_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram58_left.bind (run row27689Orientation.signs 12 0x7051503161a55371a187b375b17575a38173507353717031))).map Grid.toRows)
private def box27689_8_gram59_run0 : Option (Grid 12) := box27689_8_gram59_run0Rows.map Grid.ofRows
private theorem box27689_8_gram59_run0_eq : (box27689_8_gram58_left.bind (run row27689Orientation.signs 12 0x7051503161a55371a187b375b17575a38173507353717031)) = box27689_8_gram59_run0 := by decide +kernel

private theorem box27689_8_gram59_run : box27689_8_gram58_left.bind (run row27689Orientation.signs 12 0x7051503161a55371a187b375b17575a38173507353717031) = box27689_8_gram59_run0 :=
  box27689_8_gram59_run0_eq

private def box27689_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram59_run0 0 0 3 7 (82978791692604) false).map Grid.toRows)
private def box27689_8_gram59_left : Option (Grid 12) := box27689_8_gram59_leftRows.map Grid.ofRows
private theorem box27689_8_gram59_left_eq : splitChild? row27689Orientation.signs box27689_8_gram59_run0 0 0 3 7 (82978791692604) false = box27689_8_gram59_left := by decide +kernel

private def box27689_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram59_run0 0 0 3 7 (82978791692604) true).map Grid.toRows)
private def box27689_8_gram59_right : Option (Grid 12) := box27689_8_gram59_rightRows.map Grid.ofRows
private theorem box27689_8_gram59_right_eq : splitChild? row27689Orientation.signs box27689_8_gram59_run0 0 0 3 7 (82978791692604) true = box27689_8_gram59_right := by decide +kernel

private def box27689_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram59_left.bind (run row27689Orientation.signs 13 0x52b652a3b573b273a27353713270a387b37575a3b57353717031))).map Grid.toRows)
private def box27689_8_gram60_run0 : Option (Grid 12) := box27689_8_gram60_run0Rows.map Grid.ofRows
private theorem box27689_8_gram60_run0_eq : (box27689_8_gram59_left.bind (run row27689Orientation.signs 13 0x52b652a3b573b273a27353713270a387b37575a3b57353717031)) = box27689_8_gram60_run0 := by decide +kernel

private theorem box27689_8_gram60_run : box27689_8_gram59_left.bind (run row27689Orientation.signs 13 0x52b652a3b573b273a27353713270a387b37575a3b57353717031) = box27689_8_gram60_run0 :=
  box27689_8_gram60_run0_eq

def box27689_8_gram60 : Tree 12 := .close 13 0x52b652a3b573b273a27353713270a387b37575a3b57353717031
private theorem box27689_8_gram60_checked : box27689_8_gram60.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram60_run (by decide +kernel)

private def box27689_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram59_right.bind (run row27689Orientation.signs 24 0x7562765276b1b78152b6b176617575a352a3a273b5717621b2a8a387b175617575a3ba738273b1738173217353713270))).map Grid.toRows)
private def box27689_8_gram61_run0 : Option (Grid 12) := box27689_8_gram61_run0Rows.map Grid.ofRows
private theorem box27689_8_gram61_run0_eq : (box27689_8_gram59_right.bind (run row27689Orientation.signs 24 0x7562765276b1b78152b6b176617575a352a3a273b5717621b2a8a387b175617575a3ba738273b1738173217353713270)) = box27689_8_gram61_run0 := by decide +kernel

private theorem box27689_8_gram61_run : box27689_8_gram59_right.bind (run row27689Orientation.signs 24 0x7562765276b1b78152b6b176617575a352a3a273b5717621b2a8a387b175617575a3ba738273b1738173217353713270) = box27689_8_gram61_run0 :=
  box27689_8_gram61_run0_eq

def box27689_8_gram61 : Tree 12 := .close 24 0x7562765276b1b78152b6b176617575a352a3a273b5717621b2a8a387b175617575a3ba738273b1738173217353713270
private theorem box27689_8_gram61_checked : box27689_8_gram61.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram61_run (by decide +kernel)

def box27689_8_gram59 : Tree 12 := .split 12 0x7051503161a55371a187b375b17575a38173507353717031 3 7 (82978791692604) box27689_8_gram60 box27689_8_gram61
private theorem box27689_8_gram59_checked : box27689_8_gram59.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram59_run box27689_8_gram59_left_eq box27689_8_gram59_right_eq box27689_8_gram60_checked box27689_8_gram61_checked

private def box27689_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram58_right.bind (run row27689Orientation.signs 4 0x8173738181748173))).map Grid.toRows)
private def box27689_8_gram62_run0 : Option (Grid 12) := box27689_8_gram62_run0Rows.map Grid.ofRows
private theorem box27689_8_gram62_run0_eq : (box27689_8_gram58_right.bind (run row27689Orientation.signs 4 0x8173738181748173)) = box27689_8_gram62_run0 := by decide +kernel

private theorem box27689_8_gram62_run : box27689_8_gram58_right.bind (run row27689Orientation.signs 4 0x8173738181748173) = box27689_8_gram62_run0 :=
  box27689_8_gram62_run0_eq

def box27689_8_gram62 : Tree 12 := .close 4 0x8173738181748173
private theorem box27689_8_gram62_checked : box27689_8_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram62_run (by decide +kernel)

def box27689_8_gram58 : Tree 12 := .split 4 0x75a3b573a38775a3 1 7 (-33786145142018) box27689_8_gram59 box27689_8_gram62
private theorem box27689_8_gram58_checked : box27689_8_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram57_left = true :=
  Tree.checkToFrom_split_eq box27689_8_gram58_run box27689_8_gram58_left_eq box27689_8_gram58_right_eq box27689_8_gram59_checked box27689_8_gram62_checked

private def box27689_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram57_right.bind (run row27689Orientation.signs 10 0x43a775a38273a4713270a387a17575a380737031))).map Grid.toRows)
private def box27689_8_gram63_run0 : Option (Grid 12) := box27689_8_gram63_run0Rows.map Grid.ofRows
private theorem box27689_8_gram63_run0_eq : (box27689_8_gram57_right.bind (run row27689Orientation.signs 10 0x43a775a38273a4713270a387a17575a380737031)) = box27689_8_gram63_run0 := by decide +kernel

private theorem box27689_8_gram63_run : box27689_8_gram57_right.bind (run row27689Orientation.signs 10 0x43a775a38273a4713270a387a17575a380737031) = box27689_8_gram63_run0 :=
  box27689_8_gram63_run0_eq

private def box27689_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram63_run0 0 0 1 7 (-33786145142018) false).map Grid.toRows)
private def box27689_8_gram63_left : Option (Grid 12) := box27689_8_gram63_leftRows.map Grid.ofRows
private theorem box27689_8_gram63_left_eq : splitChild? row27689Orientation.signs box27689_8_gram63_run0 0 0 1 7 (-33786145142018) false = box27689_8_gram63_left := by decide +kernel

private def box27689_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_8_gram63_run0 0 0 1 7 (-33786145142018) true).map Grid.toRows)
private def box27689_8_gram63_right : Option (Grid 12) := box27689_8_gram63_rightRows.map Grid.ofRows
private theorem box27689_8_gram63_right_eq : splitChild? row27689Orientation.signs box27689_8_gram63_run0 0 0 1 7 (-33786145142018) true = box27689_8_gram63_right := by decide +kernel

private def box27689_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram63_left.bind (run row27689Orientation.signs 32 0xb094b084b072b781b481b261b490b176617575a3b193b083b072b781b3715371b26176212180b1766175b1938073b781b3717621b176617575a3b1935371705176212180b375617575a3b5738073537182717051218061a575a35371827140312180a18775a381732173914380435043547153714371))).map Grid.toRows)
private def box27689_8_gram64_run0 : Option (Grid 12) := box27689_8_gram64_run0Rows.map Grid.ofRows
private theorem box27689_8_gram64_run0_eq : (box27689_8_gram63_left.bind (run row27689Orientation.signs 32 0xb094b084b072b781b481b261b490b176617575a3b193b083b072b781b3715371b26176212180b1766175b1938073b781b3717621b176617575a3b1935371705176212180b375617575a3b5738073537182717051218061a575a35371827140312180a18775a381732173914380435043547153714371)) = box27689_8_gram64_run0 := by decide +kernel

private def box27689_8_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram64_run0.bind (run row27689Orientation.signs 27 0xb094b084b072b781b481b261b490b176617575a3b193b083b072b781b3715371b26176212180b1766175b1938073b781b3717621b176))).map Grid.toRows)
private def box27689_8_gram64_run32 : Option (Grid 12) := box27689_8_gram64_run32Rows.map Grid.ofRows
private theorem box27689_8_gram64_run32_eq : (box27689_8_gram64_run0.bind (run row27689Orientation.signs 27 0xb094b084b072b781b481b261b490b176617575a3b193b083b072b781b3715371b26176212180b1766175b1938073b781b3717621b176)) = box27689_8_gram64_run32 := by decide +kernel

private theorem box27689_8_gram64_run : box27689_8_gram63_left.bind (run row27689Orientation.signs 59 0xb094b084b072b781b481b261b490b176617575a3b193b083b072b781b3715371b26176212180b1766175b1938073b781b3717621b176617575a3b1935371705176212180b375617575a3b5738073537182717051218061a575a35371827140312180a18775a381732173914380435043547153714371) = box27689_8_gram64_run32 :=
  run_from_eq row27689Orientation.signs 32 27 0xb094b084b072b781b481b261b490b176617575a3b193b083b072b781b3715371b26176212180b1766175b1938073b781b3717621b176617575a3b1935371705176212180b375617575a3b5738073537182717051218061a575a35371827140312180a18775a381732173914380435043547153714371 box27689_8_gram64_run0_eq (box27689_8_gram64_run32_eq)

def box27689_8_gram64 : Tree 12 := .close 59 0xb094b084b072b781b481b261b490b176617575a3b193b083b072b781b3715371b26176212180b1766175b1938073b781b3717621b176617575a3b1935371705176212180b375617575a3b5738073537182717051218061a575a35371827140312180a18775a381732173914380435043547153714371
private theorem box27689_8_gram64_checked : box27689_8_gram64.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box27689_8_gram64_run (by decide +kernel)

private def box27689_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_8_gram63_right.bind (run row27689Orientation.signs 2 0x80318174))).map Grid.toRows)
private def box27689_8_gram65_run0 : Option (Grid 12) := box27689_8_gram65_run0Rows.map Grid.ofRows
private theorem box27689_8_gram65_run0_eq : (box27689_8_gram63_right.bind (run row27689Orientation.signs 2 0x80318174)) = box27689_8_gram65_run0 := by decide +kernel

private theorem box27689_8_gram65_run : box27689_8_gram63_right.bind (run row27689Orientation.signs 2 0x80318174) = box27689_8_gram65_run0 :=
  box27689_8_gram65_run0_eq

def box27689_8_gram65 : Tree 12 := .close 2 0x80318174
private theorem box27689_8_gram65_checked : box27689_8_gram65.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box27689_8_gram65_run (by decide +kernel)

def box27689_8_gram63 : Tree 12 := .split 10 0x43a775a38273a4713270a387a17575a380737031 1 7 (-33786145142018) box27689_8_gram64 box27689_8_gram65
private theorem box27689_8_gram63_checked : box27689_8_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram63_run box27689_8_gram63_left_eq box27689_8_gram63_right_eq box27689_8_gram64_checked box27689_8_gram65_checked

def box27689_8_gram57 : Tree 12 := .split 2 0x75a1a187 3 7 (94263702111541) box27689_8_gram58 box27689_8_gram63
private theorem box27689_8_gram57_checked : box27689_8_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram57_run box27689_8_gram57_left_eq box27689_8_gram57_right_eq box27689_8_gram58_checked box27689_8_gram63_checked

def box27689_8_gram45 : Tree 12 := .split 0 0x0 1 7 (-45341255885944) box27689_8_gram46 box27689_8_gram57
private theorem box27689_8_gram45_checked : box27689_8_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram45_run box27689_8_gram45_left_eq box27689_8_gram45_right_eq box27689_8_gram46_checked box27689_8_gram57_checked

def box27689_8_gram29 : Tree 12 := .split 0 0x0 3 7 (71693881273668) box27689_8_gram30 box27689_8_gram45
theorem box27689_8_gram29_checked : box27689_8_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_8_gram29_run box27689_8_gram29_left_eq box27689_8_gram29_right_eq box27689_8_gram30_checked box27689_8_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
