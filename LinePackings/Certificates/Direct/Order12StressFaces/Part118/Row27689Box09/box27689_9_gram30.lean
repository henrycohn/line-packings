module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.Bounds

/-! # Gram checks for row 27689 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram29_left.bind (run row27689Orientation.signs 2 0xb38775a3))).map Grid.toRows)
private def box27689_9_gram30_run0 : Option (Grid 12) := box27689_9_gram30_run0Rows.map Grid.ofRows
private theorem box27689_9_gram30_run0_eq : (box27689_9_gram29_left.bind (run row27689Orientation.signs 2 0xb38775a3)) = box27689_9_gram30_run0 := by decide +kernel

private theorem box27689_9_gram30_run : box27689_9_gram29_left.bind (run row27689Orientation.signs 2 0xb38775a3) = box27689_9_gram30_run0 :=
  box27689_9_gram30_run0_eq

private def box27689_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram30_run0 0 0 1 7 (-46206144489424) false).map Grid.toRows)
private def box27689_9_gram30_left : Option (Grid 12) := box27689_9_gram30_leftRows.map Grid.ofRows
private theorem box27689_9_gram30_left_eq : splitChild? row27689Orientation.signs box27689_9_gram30_run0 0 0 1 7 (-46206144489424) false = box27689_9_gram30_left := by decide +kernel

private def box27689_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram30_run0 0 0 1 7 (-46206144489424) true).map Grid.toRows)
private def box27689_9_gram30_right : Option (Grid 12) := box27689_9_gram30_rightRows.map Grid.ofRows
private theorem box27689_9_gram30_right_eq : splitChild? row27689Orientation.signs box27689_9_gram30_run0 0 0 1 7 (-46206144489424) true = box27689_9_gram30_right := by decide +kernel

private def box27689_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram30_left.bind (run row27689Orientation.signs 5 0x43a7a471a187a0877031))).map Grid.toRows)
private def box27689_9_gram31_run0 : Option (Grid 12) := box27689_9_gram31_run0Rows.map Grid.ofRows
private theorem box27689_9_gram31_run0_eq : (box27689_9_gram30_left.bind (run row27689Orientation.signs 5 0x43a7a471a187a0877031)) = box27689_9_gram31_run0 := by decide +kernel

private theorem box27689_9_gram31_run : box27689_9_gram30_left.bind (run row27689Orientation.signs 5 0x43a7a471a187a0877031) = box27689_9_gram31_run0 :=
  box27689_9_gram31_run0_eq

private def box27689_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram31_run0 0 0 3 7 (50063314234064) false).map Grid.toRows)
private def box27689_9_gram31_left : Option (Grid 12) := box27689_9_gram31_leftRows.map Grid.ofRows
private theorem box27689_9_gram31_left_eq : splitChild? row27689Orientation.signs box27689_9_gram31_run0 0 0 3 7 (50063314234064) false = box27689_9_gram31_left := by decide +kernel

private def box27689_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram31_run0 0 0 3 7 (50063314234064) true).map Grid.toRows)
private def box27689_9_gram31_right : Option (Grid 12) := box27689_9_gram31_rightRows.map Grid.ofRows
private theorem box27689_9_gram31_right_eq : splitChild? row27689Orientation.signs box27689_9_gram31_run0 0 0 3 7 (50063314234064) true = box27689_9_gram31_right := by decide +kernel

private def box27689_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram31_left.bind (run row27689Orientation.signs 14 0xb490213075a3b083ba734031327043b9b387b4938073537143717031))).map Grid.toRows)
private def box27689_9_gram32_run0 : Option (Grid 12) := box27689_9_gram32_run0Rows.map Grid.ofRows
private theorem box27689_9_gram32_run0_eq : (box27689_9_gram31_left.bind (run row27689Orientation.signs 14 0xb490213075a3b083ba734031327043b9b387b4938073537143717031)) = box27689_9_gram32_run0 := by decide +kernel

private theorem box27689_9_gram32_run : box27689_9_gram31_left.bind (run row27689Orientation.signs 14 0xb490213075a3b083ba734031327043b9b387b4938073537143717031) = box27689_9_gram32_run0 :=
  box27689_9_gram32_run0_eq

private def box27689_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram32_run0 0 0 1 7 (-57650513303179) false).map Grid.toRows)
private def box27689_9_gram32_left : Option (Grid 12) := box27689_9_gram32_leftRows.map Grid.ofRows
private theorem box27689_9_gram32_left_eq : splitChild? row27689Orientation.signs box27689_9_gram32_run0 0 0 1 7 (-57650513303179) false = box27689_9_gram32_left := by decide +kernel

private def box27689_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram32_run0 0 0 1 7 (-57650513303179) true).map Grid.toRows)
private def box27689_9_gram32_right : Option (Grid 12) := box27689_9_gram32_rightRows.map Grid.ofRows
private theorem box27689_9_gram32_right_eq : splitChild? row27689Orientation.signs box27689_9_gram32_run0 0 0 1 7 (-57650513303179) true = box27689_9_gram32_right := by decide +kernel

private def box27689_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram32_left.bind (run row27689Orientation.signs 32 0x7521213032b752b621a53275a175b26575a3b273a27352735372b5627532b571a3b852b6b265b394b17475a3b2735273b571b4903270a3b852b6b175b394b17475a3b0839043b57153717051504150314031b490a3b8a187b175b394b194b17475a3b0838073914390435471537143717031))).map Grid.toRows)
private def box27689_9_gram33_run0 : Option (Grid 12) := box27689_9_gram33_run0Rows.map Grid.ofRows
private theorem box27689_9_gram33_run0_eq : (box27689_9_gram32_left.bind (run row27689Orientation.signs 32 0x7521213032b752b621a53275a175b26575a3b273a27352735372b5627532b571a3b852b6b265b394b17475a3b2735273b571b4903270a3b852b6b175b394b17475a3b0839043b57153717051504150314031b490a3b8a187b175b394b194b17475a3b0838073914390435471537143717031)) = box27689_9_gram33_run0 := by decide +kernel

private def box27689_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram33_run0.bind (run row27689Orientation.signs 25 0x7521213032b752b621a53275a175b26575a3b273a27352735372b5627532b571a3b852b6b265b394b17475a3b2735273b571))).map Grid.toRows)
private def box27689_9_gram33_run32 : Option (Grid 12) := box27689_9_gram33_run32Rows.map Grid.ofRows
private theorem box27689_9_gram33_run32_eq : (box27689_9_gram33_run0.bind (run row27689Orientation.signs 25 0x7521213032b752b621a53275a175b26575a3b273a27352735372b5627532b571a3b852b6b265b394b17475a3b2735273b571)) = box27689_9_gram33_run32 := by decide +kernel

private theorem box27689_9_gram33_run : box27689_9_gram32_left.bind (run row27689Orientation.signs 57 0x7521213032b752b621a53275a175b26575a3b273a27352735372b5627532b571a3b852b6b265b394b17475a3b2735273b571b4903270a3b852b6b175b394b17475a3b0839043b57153717051504150314031b490a3b8a187b175b394b194b17475a3b0838073914390435471537143717031) = box27689_9_gram33_run32 :=
  run_from_eq row27689Orientation.signs 32 25 0x7521213032b752b621a53275a175b26575a3b273a27352735372b5627532b571a3b852b6b265b394b17475a3b2735273b571b4903270a3b852b6b175b394b17475a3b0839043b57153717051504150314031b490a3b8a187b175b394b194b17475a3b0838073914390435471537143717031 box27689_9_gram33_run0_eq (box27689_9_gram33_run32_eq)

def box27689_9_gram33 : Tree 12 := .close 57 0x7521213032b752b621a53275a175b26575a3b273a27352735372b5627532b571a3b852b6b265b394b17475a3b2735273b571b4903270a3b852b6b175b394b17475a3b0839043b57153717051504150314031b490a3b8a187b175b394b194b17475a3b0838073914390435471537143717031
private theorem box27689_9_gram33_checked : box27689_9_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram33_run (by decide +kernel)

private def box27689_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram32_right.bind (run row27689Orientation.signs 28 0x7152753253712130321052b675a3b573b27352732173537121303210a3b8b39475a321735371b49021303210b08321738073904343717031))).map Grid.toRows)
private def box27689_9_gram34_run0 : Option (Grid 12) := box27689_9_gram34_run0Rows.map Grid.ofRows
private theorem box27689_9_gram34_run0_eq : (box27689_9_gram32_right.bind (run row27689Orientation.signs 28 0x7152753253712130321052b675a3b573b27352732173537121303210a3b8b39475a321735371b49021303210b08321738073904343717031)) = box27689_9_gram34_run0 := by decide +kernel

private theorem box27689_9_gram34_run : box27689_9_gram32_right.bind (run row27689Orientation.signs 28 0x7152753253712130321052b675a3b573b27352732173537121303210a3b8b39475a321735371b49021303210b08321738073904343717031) = box27689_9_gram34_run0 :=
  box27689_9_gram34_run0_eq

def box27689_9_gram34 : Tree 12 := .close 28 0x7152753253712130321052b675a3b573b27352732173537121303210a3b8b39475a321735371b49021303210b08321738073904343717031
private theorem box27689_9_gram34_checked : box27689_9_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram34_run (by decide +kernel)

def box27689_9_gram32 : Tree 12 := .split 14 0xb490213075a3b083ba734031327043b9b387b4938073537143717031 1 7 (-57650513303179) box27689_9_gram33 box27689_9_gram34
private theorem box27689_9_gram32_checked : box27689_9_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram32_run box27689_9_gram32_left_eq box27689_9_gram32_right_eq box27689_9_gram33_checked box27689_9_gram34_checked

private def box27689_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram31_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_9_gram35_run0 : Option (Grid 12) := box27689_9_gram35_run0Rows.map Grid.ofRows
private theorem box27689_9_gram35_run0_eq : (box27689_9_gram31_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_9_gram35_run0 := by decide +kernel

private theorem box27689_9_gram35_run : box27689_9_gram31_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_9_gram35_run0 :=
  box27689_9_gram35_run0_eq

private def box27689_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram35_run0 0 0 1 7 (-57650513303179) false).map Grid.toRows)
private def box27689_9_gram35_left : Option (Grid 12) := box27689_9_gram35_leftRows.map Grid.ofRows
private theorem box27689_9_gram35_left_eq : splitChild? row27689Orientation.signs box27689_9_gram35_run0 0 0 1 7 (-57650513303179) false = box27689_9_gram35_left := by decide +kernel

private def box27689_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram35_run0 0 0 1 7 (-57650513303179) true).map Grid.toRows)
private def box27689_9_gram35_right : Option (Grid 12) := box27689_9_gram35_rightRows.map Grid.ofRows
private theorem box27689_9_gram35_right_eq : splitChild? row27689Orientation.signs box27689_9_gram35_run0 0 0 1 7 (-57650513303179) true = box27689_9_gram35_right := by decide +kernel

private theorem box27689_9_gram36_run : box27689_9_gram35_left.bind (run row27689Orientation.signs 0 0x0) = box27689_9_gram35_left :=
  run_from_zero row27689Orientation.signs 0 box27689_9_gram35_left

private def box27689_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram35_left 0 0 3 7 (61307523375048) false).map Grid.toRows)
private def box27689_9_gram36_left : Option (Grid 12) := box27689_9_gram36_leftRows.map Grid.ofRows
private theorem box27689_9_gram36_left_eq : splitChild? row27689Orientation.signs box27689_9_gram35_left 0 0 3 7 (61307523375048) false = box27689_9_gram36_left := by decide +kernel

private def box27689_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram35_left 0 0 3 7 (61307523375048) true).map Grid.toRows)
private def box27689_9_gram36_right : Option (Grid 12) := box27689_9_gram36_rightRows.map Grid.ofRows
private theorem box27689_9_gram36_right_eq : splitChild? row27689Orientation.signs box27689_9_gram35_left 0 0 3 7 (61307523375048) true = box27689_9_gram36_right := by decide +kernel

private def box27689_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram36_left.bind (run row27689Orientation.signs 32 0x10636372607276b163b9b1769675617597b4b394b174763276b1b49063b995b6b07296719571762195b66175b26575a35273b562b5715371762152b66175b26597b475a3b193527376b263526152b57153719741b490914052b675a352a3b193b083b273a27321736372b571537140313270b387a387b17575a3b19380739143537143717031))).map Grid.toRows)
private def box27689_9_gram37_run0 : Option (Grid 12) := box27689_9_gram37_run0Rows.map Grid.ofRows
private theorem box27689_9_gram37_run0_eq : (box27689_9_gram36_left.bind (run row27689Orientation.signs 32 0x10636372607276b163b9b1769675617597b4b394b174763276b1b49063b995b6b07296719571762195b66175b26575a35273b562b5715371762152b66175b26597b475a3b193527376b263526152b57153719741b490914052b675a352a3b193b083b273a27321736372b571537140313270b387a387b17575a3b19380739143537143717031)) = box27689_9_gram37_run0 := by decide +kernel

private def box27689_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram37_run0.bind (run row27689Orientation.signs 32 0x10636372607276b163b9b1769675617597b4b394b174763276b1b49063b995b6b07296719571762195b66175b26575a35273b562b5715371762152b66175b26597b475a3b193))).map Grid.toRows)
private def box27689_9_gram37_run32 : Option (Grid 12) := box27689_9_gram37_run32Rows.map Grid.ofRows
private theorem box27689_9_gram37_run32_eq : (box27689_9_gram37_run0.bind (run row27689Orientation.signs 32 0x10636372607276b163b9b1769675617597b4b394b174763276b1b49063b995b6b07296719571762195b66175b26575a35273b562b5715371762152b66175b26597b475a3b193)) = box27689_9_gram37_run32 := by decide +kernel

private def box27689_9_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram37_run32.bind (run row27689Orientation.signs 3 0x106363726072))).map Grid.toRows)
private def box27689_9_gram37_run64 : Option (Grid 12) := box27689_9_gram37_run64Rows.map Grid.ofRows
private theorem box27689_9_gram37_run64_eq : (box27689_9_gram37_run32.bind (run row27689Orientation.signs 3 0x106363726072)) = box27689_9_gram37_run64 := by decide +kernel

private theorem box27689_9_gram37_run : box27689_9_gram36_left.bind (run row27689Orientation.signs 67 0x10636372607276b163b9b1769675617597b4b394b174763276b1b49063b995b6b07296719571762195b66175b26575a35273b562b5715371762152b66175b26597b475a3b193527376b263526152b57153719741b490914052b675a352a3b193b083b273a27321736372b571537140313270b387a387b17575a3b19380739143537143717031) = box27689_9_gram37_run64 :=
  run_from_eq row27689Orientation.signs 32 35 0x10636372607276b163b9b1769675617597b4b394b174763276b1b49063b995b6b07296719571762195b66175b26575a35273b562b5715371762152b66175b26597b475a3b193527376b263526152b57153719741b490914052b675a352a3b193b083b273a27321736372b571537140313270b387a387b17575a3b19380739143537143717031 box27689_9_gram37_run0_eq (run_from_eq row27689Orientation.signs 32 3 0x10636372607276b163b9b1769675617597b4b394b174763276b1b49063b995b6b07296719571762195b66175b26575a35273b562b5715371762152b66175b26597b475a3b193 box27689_9_gram37_run32_eq (box27689_9_gram37_run64_eq))

def box27689_9_gram37 : Tree 12 := .close 67 0x10636372607276b163b9b1769675617597b4b394b174763276b1b49063b995b6b07296719571762195b66175b26575a35273b562b5715371762152b66175b26597b475a3b193527376b263526152b57153719741b490914052b675a352a3b193b083b273a27321736372b571537140313270b387a387b17575a3b19380739143537143717031
private theorem box27689_9_gram37_checked : box27689_9_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram37_run (by decide +kernel)

private def box27689_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram36_right.bind (run row27689Orientation.signs 32 0x70b6b076b084608363726072763286b176b18621b49063b8b1766175b174b072763286b176b1b2618621b49063b9b1766375617575a3b07276b196715371b2617621b17561757621617561a575a3b193a65376b263525371914052b675a352a3b083b273a273827321736372b571973140313270b387a387a187b193b17381738073914343717031))).map Grid.toRows)
private def box27689_9_gram38_run0 : Option (Grid 12) := box27689_9_gram38_run0Rows.map Grid.ofRows
private theorem box27689_9_gram38_run0_eq : (box27689_9_gram36_right.bind (run row27689Orientation.signs 32 0x70b6b076b084608363726072763286b176b18621b49063b8b1766175b174b072763286b176b1b2618621b49063b9b1766375617575a3b07276b196715371b2617621b17561757621617561a575a3b193a65376b263525371914052b675a352a3b083b273a273827321736372b571973140313270b387a387a187b193b17381738073914343717031)) = box27689_9_gram38_run0 := by decide +kernel

private def box27689_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram38_run0.bind (run row27689Orientation.signs 32 0x70b6b076b084608363726072763286b176b18621b49063b8b1766175b174b072763286b176b1b2618621b49063b9b1766375617575a3b07276b196715371b2617621b17561757621))).map Grid.toRows)
private def box27689_9_gram38_run32 : Option (Grid 12) := box27689_9_gram38_run32Rows.map Grid.ofRows
private theorem box27689_9_gram38_run32_eq : (box27689_9_gram38_run0.bind (run row27689Orientation.signs 32 0x70b6b076b084608363726072763286b176b18621b49063b8b1766175b174b072763286b176b1b2618621b49063b9b1766375617575a3b07276b196715371b2617621b17561757621)) = box27689_9_gram38_run32 := by decide +kernel

private def box27689_9_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram38_run32.bind (run row27689Orientation.signs 4 0x70b6b076b0846083))).map Grid.toRows)
private def box27689_9_gram38_run64 : Option (Grid 12) := box27689_9_gram38_run64Rows.map Grid.ofRows
private theorem box27689_9_gram38_run64_eq : (box27689_9_gram38_run32.bind (run row27689Orientation.signs 4 0x70b6b076b0846083)) = box27689_9_gram38_run64 := by decide +kernel

private theorem box27689_9_gram38_run : box27689_9_gram36_right.bind (run row27689Orientation.signs 68 0x70b6b076b084608363726072763286b176b18621b49063b8b1766175b174b072763286b176b1b2618621b49063b9b1766375617575a3b07276b196715371b2617621b17561757621617561a575a3b193a65376b263525371914052b675a352a3b083b273a273827321736372b571973140313270b387a387a187b193b17381738073914343717031) = box27689_9_gram38_run64 :=
  run_from_eq row27689Orientation.signs 32 36 0x70b6b076b084608363726072763286b176b18621b49063b8b1766175b174b072763286b176b1b2618621b49063b9b1766375617575a3b07276b196715371b2617621b17561757621617561a575a3b193a65376b263525371914052b675a352a3b083b273a273827321736372b571973140313270b387a387a187b193b17381738073914343717031 box27689_9_gram38_run0_eq (run_from_eq row27689Orientation.signs 32 4 0x70b6b076b084608363726072763286b176b18621b49063b8b1766175b174b072763286b176b1b2618621b49063b9b1766375617575a3b07276b196715371b2617621b17561757621 box27689_9_gram38_run32_eq (box27689_9_gram38_run64_eq))

def box27689_9_gram38 : Tree 12 := .close 68 0x70b6b076b084608363726072763286b176b18621b49063b8b1766175b174b072763286b176b1b2618621b49063b9b1766375617575a3b07276b196715371b2617621b17561757621617561a575a3b193a65376b263525371914052b675a352a3b083b273a273827321736372b571973140313270b387a387a187b193b17381738073914343717031
private theorem box27689_9_gram38_checked : box27689_9_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram38_run (by decide +kernel)

def box27689_9_gram36 : Tree 12 := .split 0 0x0 3 7 (61307523375048) box27689_9_gram37 box27689_9_gram38
private theorem box27689_9_gram36_checked : box27689_9_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram36_run box27689_9_gram36_left_eq box27689_9_gram36_right_eq box27689_9_gram37_checked box27689_9_gram38_checked

private def box27689_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram35_right.bind (run row27689Orientation.signs 2 0x75a37031))).map Grid.toRows)
private def box27689_9_gram39_run0 : Option (Grid 12) := box27689_9_gram39_run0Rows.map Grid.ofRows
private theorem box27689_9_gram39_run0_eq : (box27689_9_gram35_right.bind (run row27689Orientation.signs 2 0x75a37031)) = box27689_9_gram39_run0 := by decide +kernel

private theorem box27689_9_gram39_run : box27689_9_gram35_right.bind (run row27689Orientation.signs 2 0x75a37031) = box27689_9_gram39_run0 :=
  box27689_9_gram39_run0_eq

private def box27689_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram39_run0 0 0 3 7 (61307523375048) false).map Grid.toRows)
private def box27689_9_gram39_left : Option (Grid 12) := box27689_9_gram39_leftRows.map Grid.ofRows
private theorem box27689_9_gram39_left_eq : splitChild? row27689Orientation.signs box27689_9_gram39_run0 0 0 3 7 (61307523375048) false = box27689_9_gram39_left := by decide +kernel

private def box27689_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram39_run0 0 0 3 7 (61307523375048) true).map Grid.toRows)
private def box27689_9_gram39_right : Option (Grid 12) := box27689_9_gram39_rightRows.map Grid.ofRows
private theorem box27689_9_gram39_right_eq : splitChild? row27689Orientation.signs box27689_9_gram39_run0 0 0 3 7 (61307523375048) true = box27689_9_gram39_right := by decide +kernel

private def box27689_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram39_left.bind (run row27689Orientation.signs 19 0x753232a052b675a352a3b573b273a273a073537132a0b387a38775a3a273a073537170313270))).map Grid.toRows)
private def box27689_9_gram40_run0 : Option (Grid 12) := box27689_9_gram40_run0Rows.map Grid.ofRows
private theorem box27689_9_gram40_run0_eq : (box27689_9_gram39_left.bind (run row27689Orientation.signs 19 0x753232a052b675a352a3b573b273a273a073537132a0b387a38775a3a273a073537170313270)) = box27689_9_gram40_run0 := by decide +kernel

private theorem box27689_9_gram40_run : box27689_9_gram39_left.bind (run row27689Orientation.signs 19 0x753232a052b675a352a3b573b273a273a073537132a0b387a38775a3a273a073537170313270) = box27689_9_gram40_run0 :=
  box27689_9_gram40_run0_eq

def box27689_9_gram40 : Tree 12 := .close 19 0x753232a052b675a352a3b573b273a273a073537132a0b387a38775a3a273a073537170313270
private theorem box27689_9_gram40_checked : box27689_9_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram40_run (by decide +kernel)

private def box27689_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram39_right.bind (run row27689Orientation.signs 30 0x715353a273527152753252b675a3b573b273a27352732173b562537132a052b6b37575a352a3b573b273a273a07353713270b387a38775a353717031))).map Grid.toRows)
private def box27689_9_gram41_run0 : Option (Grid 12) := box27689_9_gram41_run0Rows.map Grid.ofRows
private theorem box27689_9_gram41_run0_eq : (box27689_9_gram39_right.bind (run row27689Orientation.signs 30 0x715353a273527152753252b675a3b573b273a27352732173b562537132a052b6b37575a352a3b573b273a273a07353713270b387a38775a353717031)) = box27689_9_gram41_run0 := by decide +kernel

private theorem box27689_9_gram41_run : box27689_9_gram39_right.bind (run row27689Orientation.signs 30 0x715353a273527152753252b675a3b573b273a27352732173b562537132a052b6b37575a352a3b573b273a273a07353713270b387a38775a353717031) = box27689_9_gram41_run0 :=
  box27689_9_gram41_run0_eq

def box27689_9_gram41 : Tree 12 := .close 30 0x715353a273527152753252b675a3b573b273a27352732173b562537132a052b6b37575a352a3b573b273a273a07353713270b387a38775a353717031
private theorem box27689_9_gram41_checked : box27689_9_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram41_run (by decide +kernel)

def box27689_9_gram39 : Tree 12 := .split 2 0x75a37031 3 7 (61307523375048) box27689_9_gram40 box27689_9_gram41
private theorem box27689_9_gram39_checked : box27689_9_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram39_run box27689_9_gram39_left_eq box27689_9_gram39_right_eq box27689_9_gram40_checked box27689_9_gram41_checked

def box27689_9_gram35 : Tree 12 := .split 1 0xa387 1 7 (-57650513303179) box27689_9_gram36 box27689_9_gram39
private theorem box27689_9_gram35_checked : box27689_9_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram35_run box27689_9_gram35_left_eq box27689_9_gram35_right_eq box27689_9_gram36_checked box27689_9_gram39_checked

def box27689_9_gram31 : Tree 12 := .split 5 0x43a7a471a187a0877031 3 7 (50063314234064) box27689_9_gram32 box27689_9_gram35
private theorem box27689_9_gram31_checked : box27689_9_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram31_run box27689_9_gram31_left_eq box27689_9_gram31_right_eq box27689_9_gram32_checked box27689_9_gram35_checked

private def box27689_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram30_right.bind (run row27689Orientation.signs 24 0x21733210217321303210217332102173321021733210217332102173a031321021733210217321303270a187b5737031))).map Grid.toRows)
private def box27689_9_gram42_run0 : Option (Grid 12) := box27689_9_gram42_run0Rows.map Grid.ofRows
private theorem box27689_9_gram42_run0_eq : (box27689_9_gram30_right.bind (run row27689Orientation.signs 24 0x21733210217321303210217332102173321021733210217332102173a031321021733210217321303270a187b5737031)) = box27689_9_gram42_run0 := by decide +kernel

private theorem box27689_9_gram42_run : box27689_9_gram30_right.bind (run row27689Orientation.signs 24 0x21733210217321303210217332102173321021733210217332102173a031321021733210217321303270a187b5737031) = box27689_9_gram42_run0 :=
  box27689_9_gram42_run0_eq

private def box27689_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram42_run0 0 0 3 7 (50063314234064) false).map Grid.toRows)
private def box27689_9_gram42_left : Option (Grid 12) := box27689_9_gram42_leftRows.map Grid.ofRows
private theorem box27689_9_gram42_left_eq : splitChild? row27689Orientation.signs box27689_9_gram42_run0 0 0 3 7 (50063314234064) false = box27689_9_gram42_left := by decide +kernel

private def box27689_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram42_run0 0 0 3 7 (50063314234064) true).map Grid.toRows)
private def box27689_9_gram42_right : Option (Grid 12) := box27689_9_gram42_rightRows.map Grid.ofRows
private theorem box27689_9_gram42_right_eq : splitChild? row27689Orientation.signs box27689_9_gram42_run0 0 0 3 7 (50063314234064) true = box27689_9_gram42_right := by decide +kernel

private def box27689_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram42_left.bind (run row27689Orientation.signs 22 0x7532321052b675a3b573b2735273217353712130321075a32173537121303210b38775a32173537121303210))).map Grid.toRows)
private def box27689_9_gram43_run0 : Option (Grid 12) := box27689_9_gram43_run0Rows.map Grid.ofRows
private theorem box27689_9_gram43_run0_eq : (box27689_9_gram42_left.bind (run row27689Orientation.signs 22 0x7532321052b675a3b573b2735273217353712130321075a32173537121303210b38775a32173537121303210)) = box27689_9_gram43_run0 := by decide +kernel

private theorem box27689_9_gram43_run : box27689_9_gram42_left.bind (run row27689Orientation.signs 22 0x7532321052b675a3b573b2735273217353712130321075a32173537121303210b38775a32173537121303210) = box27689_9_gram43_run0 :=
  box27689_9_gram43_run0_eq

def box27689_9_gram43 : Tree 12 := .close 22 0x7532321052b675a3b573b2735273217353712130321075a32173537121303210b38775a32173537121303210
private theorem box27689_9_gram43_checked : box27689_9_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram43_run (by decide +kernel)

private def box27689_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram42_right.bind (run row27689Orientation.signs 8 0xb17575a32173537121303210a3872173))).map Grid.toRows)
private def box27689_9_gram44_run0 : Option (Grid 12) := box27689_9_gram44_run0Rows.map Grid.ofRows
private theorem box27689_9_gram44_run0_eq : (box27689_9_gram42_right.bind (run row27689Orientation.signs 8 0xb17575a32173537121303210a3872173)) = box27689_9_gram44_run0 := by decide +kernel

private theorem box27689_9_gram44_run : box27689_9_gram42_right.bind (run row27689Orientation.signs 8 0xb17575a32173537121303210a3872173) = box27689_9_gram44_run0 :=
  box27689_9_gram44_run0_eq

private def box27689_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram44_run0 0 0 1 7 (-34761775675669) false).map Grid.toRows)
private def box27689_9_gram44_left : Option (Grid 12) := box27689_9_gram44_leftRows.map Grid.ofRows
private theorem box27689_9_gram44_left_eq : splitChild? row27689Orientation.signs box27689_9_gram44_run0 0 0 1 7 (-34761775675669) false = box27689_9_gram44_left := by decide +kernel

private def box27689_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram44_run0 0 0 1 7 (-34761775675669) true).map Grid.toRows)
private def box27689_9_gram44_right : Option (Grid 12) := box27689_9_gram44_rightRows.map Grid.ofRows
private theorem box27689_9_gram44_right_eq : splitChild? row27689Orientation.signs box27689_9_gram44_run0 0 0 1 7 (-34761775675669) true = box27689_9_gram44_right := by decide +kernel

private theorem box27689_9_gram45_run : box27689_9_gram44_left.bind (run row27689Orientation.signs 0 0x0) = box27689_9_gram44_left :=
  run_from_zero row27689Orientation.signs 0 box27689_9_gram44_left

private def box27689_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram44_left 0 0 3 7 (61307523375048) false).map Grid.toRows)
private def box27689_9_gram45_left : Option (Grid 12) := box27689_9_gram45_leftRows.map Grid.ofRows
private theorem box27689_9_gram45_left_eq : splitChild? row27689Orientation.signs box27689_9_gram44_left 0 0 3 7 (61307523375048) false = box27689_9_gram45_left := by decide +kernel

private def box27689_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram44_left 0 0 3 7 (61307523375048) true).map Grid.toRows)
private def box27689_9_gram45_right : Option (Grid 12) := box27689_9_gram45_rightRows.map Grid.ofRows
private theorem box27689_9_gram45_right_eq : splitChild? row27689Orientation.signs box27689_9_gram44_left 0 0 3 7 (61307523375048) true = box27689_9_gram45_right := by decide +kernel

private def box27689_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram45_left.bind (run row27689Orientation.signs 11 0x52b652a3b573b273a27332a0a387a273a07353717031))).map Grid.toRows)
private def box27689_9_gram46_run0 : Option (Grid 12) := box27689_9_gram46_run0Rows.map Grid.ofRows
private theorem box27689_9_gram46_run0_eq : (box27689_9_gram45_left.bind (run row27689Orientation.signs 11 0x52b652a3b573b273a27332a0a387a273a07353717031)) = box27689_9_gram46_run0 := by decide +kernel

private theorem box27689_9_gram46_run : box27689_9_gram45_left.bind (run row27689Orientation.signs 11 0x52b652a3b573b273a27332a0a387a273a07353717031) = box27689_9_gram46_run0 :=
  box27689_9_gram46_run0_eq

def box27689_9_gram46 : Tree 12 := .close 11 0x52b652a3b573b273a27332a0a387a273a07353717031
private theorem box27689_9_gram46_checked : box27689_9_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram46_run (by decide +kernel)

private def box27689_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram45_right.bind (run row27689Orientation.signs 12 0x52b652a3b573b273a27332a0a387b375a273a07353717031))).map Grid.toRows)
private def box27689_9_gram47_run0 : Option (Grid 12) := box27689_9_gram47_run0Rows.map Grid.ofRows
private theorem box27689_9_gram47_run0_eq : (box27689_9_gram45_right.bind (run row27689Orientation.signs 12 0x52b652a3b573b273a27332a0a387b375a273a07353717031)) = box27689_9_gram47_run0 := by decide +kernel

private theorem box27689_9_gram47_run : box27689_9_gram45_right.bind (run row27689Orientation.signs 12 0x52b652a3b573b273a27332a0a387b375a273a07353717031) = box27689_9_gram47_run0 :=
  box27689_9_gram47_run0_eq

def box27689_9_gram47 : Tree 12 := .close 12 0x52b652a3b573b273a27332a0a387b375a273a07353717031
private theorem box27689_9_gram47_checked : box27689_9_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram47_run (by decide +kernel)

def box27689_9_gram45 : Tree 12 := .split 0 0x0 3 7 (61307523375048) box27689_9_gram46 box27689_9_gram47
private theorem box27689_9_gram45_checked : box27689_9_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram45_run box27689_9_gram45_left_eq box27689_9_gram45_right_eq box27689_9_gram46_checked box27689_9_gram47_checked

private def box27689_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram44_right.bind (run row27689Orientation.signs 14 0x52b6b2735273b571b37153713210b17475a3b1732173537121303210))).map Grid.toRows)
private def box27689_9_gram48_run0 : Option (Grid 12) := box27689_9_gram48_run0Rows.map Grid.ofRows
private theorem box27689_9_gram48_run0_eq : (box27689_9_gram44_right.bind (run row27689Orientation.signs 14 0x52b6b2735273b571b37153713210b17475a3b1732173537121303210)) = box27689_9_gram48_run0 := by decide +kernel

private theorem box27689_9_gram48_run : box27689_9_gram44_right.bind (run row27689Orientation.signs 14 0x52b6b2735273b571b37153713210b17475a3b1732173537121303210) = box27689_9_gram48_run0 :=
  box27689_9_gram48_run0_eq

def box27689_9_gram48 : Tree 12 := .close 14 0x52b6b2735273b571b37153713210b17475a3b1732173537121303210
private theorem box27689_9_gram48_checked : box27689_9_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram48_run (by decide +kernel)

def box27689_9_gram44 : Tree 12 := .split 8 0xb17575a32173537121303210a3872173 1 7 (-34761775675669) box27689_9_gram45 box27689_9_gram48
private theorem box27689_9_gram44_checked : box27689_9_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram44_run box27689_9_gram44_left_eq box27689_9_gram44_right_eq box27689_9_gram45_checked box27689_9_gram48_checked

def box27689_9_gram42 : Tree 12 := .split 24 0x21733210217321303210217332102173321021733210217332102173a031321021733210217321303270a187b5737031 3 7 (50063314234064) box27689_9_gram43 box27689_9_gram44
private theorem box27689_9_gram42_checked : box27689_9_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram42_run box27689_9_gram42_left_eq box27689_9_gram42_right_eq box27689_9_gram43_checked box27689_9_gram44_checked

def box27689_9_gram30 : Tree 12 := .split 2 0xb38775a3 1 7 (-46206144489424) box27689_9_gram31 box27689_9_gram42
theorem box27689_9_gram30_checked : box27689_9_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram30_run box27689_9_gram30_left_eq box27689_9_gram30_right_eq box27689_9_gram31_checked box27689_9_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
