module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

/-! # Gram checks for row 27689 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram62_right.bind (run row27689Orientation.signs 4 0xa471a187a0877031))).map Grid.toRows)
private def box27689_15_gram88_run0 : Option (Grid 12) := box27689_15_gram88_run0Rows.map Grid.ofRows
private theorem box27689_15_gram88_run0_eq : (box27689_15_gram62_right.bind (run row27689Orientation.signs 4 0xa471a187a0877031)) = box27689_15_gram88_run0 := by decide +kernel

private theorem box27689_15_gram88_run : box27689_15_gram62_right.bind (run row27689Orientation.signs 4 0xa471a187a0877031) = box27689_15_gram88_run0 :=
  box27689_15_gram88_run0_eq

private def box27689_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram88_run0 0 0 3 7 (66743566215494) false).map Grid.toRows)
private def box27689_15_gram88_left : Option (Grid 12) := box27689_15_gram88_leftRows.map Grid.ofRows
private theorem box27689_15_gram88_left_eq : splitChild? row27689Orientation.signs box27689_15_gram88_run0 0 0 3 7 (66743566215494) false = box27689_15_gram88_left := by decide +kernel

private def box27689_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram88_run0 0 0 3 7 (66743566215494) true).map Grid.toRows)
private def box27689_15_gram88_right : Option (Grid 12) := box27689_15_gram88_rightRows.map Grid.ofRows
private theorem box27689_15_gram88_right_eq : splitChild? row27689Orientation.signs box27689_15_gram88_run0 0 0 3 7 (66743566215494) true = box27689_15_gram88_right := by decide +kernel

private def box27689_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram88_left.bind (run row27689Orientation.signs 17 0x75a3a273537132a075a3a2736372537132a075a3a273a073327043a7b387a3877031))).map Grid.toRows)
private def box27689_15_gram89_run0 : Option (Grid 12) := box27689_15_gram89_run0Rows.map Grid.ofRows
private theorem box27689_15_gram89_run0_eq : (box27689_15_gram88_left.bind (run row27689Orientation.signs 17 0x75a3a273537132a075a3a2736372537132a075a3a273a073327043a7b387a3877031)) = box27689_15_gram89_run0 := by decide +kernel

private theorem box27689_15_gram89_run : box27689_15_gram88_left.bind (run row27689Orientation.signs 17 0x75a3a273537132a075a3a2736372537132a075a3a273a073327043a7b387a3877031) = box27689_15_gram89_run0 :=
  box27689_15_gram89_run0_eq

private def box27689_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram89_run0 0 0 1 7 (-40553173015479) false).map Grid.toRows)
private def box27689_15_gram89_left : Option (Grid 12) := box27689_15_gram89_leftRows.map Grid.ofRows
private theorem box27689_15_gram89_left_eq : splitChild? row27689Orientation.signs box27689_15_gram89_run0 0 0 1 7 (-40553173015479) false = box27689_15_gram89_left := by decide +kernel

private def box27689_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram89_run0 0 0 1 7 (-40553173015479) true).map Grid.toRows)
private def box27689_15_gram89_right : Option (Grid 12) := box27689_15_gram89_rightRows.map Grid.ofRows
private theorem box27689_15_gram89_right_eq : splitChild? row27689Orientation.signs box27689_15_gram89_run0 0 0 1 7 (-40553173015479) true = box27689_15_gram89_right := by decide +kernel

private def box27689_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram89_left.bind (run row27689Orientation.signs 9 0x32a061a5a65363525273a173a07353717031))).map Grid.toRows)
private def box27689_15_gram90_run0 : Option (Grid 12) := box27689_15_gram90_run0Rows.map Grid.ofRows
private theorem box27689_15_gram90_run0_eq : (box27689_15_gram89_left.bind (run row27689Orientation.signs 9 0x32a061a5a65363525273a173a07353717031)) = box27689_15_gram90_run0 := by decide +kernel

private theorem box27689_15_gram90_run : box27689_15_gram89_left.bind (run row27689Orientation.signs 9 0x32a061a5a65363525273a173a07353717031) = box27689_15_gram90_run0 :=
  box27689_15_gram90_run0_eq

private def box27689_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram90_run0 0 0 3 7 (61245285775727) false).map Grid.toRows)
private def box27689_15_gram90_left : Option (Grid 12) := box27689_15_gram90_leftRows.map Grid.ofRows
private theorem box27689_15_gram90_left_eq : splitChild? row27689Orientation.signs box27689_15_gram90_run0 0 0 3 7 (61245285775727) false = box27689_15_gram90_left := by decide +kernel

private def box27689_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram90_run0 0 0 3 7 (61245285775727) true).map Grid.toRows)
private def box27689_15_gram90_right : Option (Grid 12) := box27689_15_gram90_rightRows.map Grid.ofRows
private theorem box27689_15_gram90_right_eq : splitChild? row27689Orientation.signs box27689_15_gram90_run0 0 0 3 7 (61245285775727) true = box27689_15_gram90_right := by decide +kernel

private def box27689_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram90_left.bind (run row27689Orientation.signs 32 0x71a3715353a2a152753252b6b576b573b273a2735273b5625371762132a052b66175b26575a3b573b273a27352732173a0735371762132a0b387a387617575a3a2732173a07353717031))).map Grid.toRows)
private def box27689_15_gram91_run0 : Option (Grid 12) := box27689_15_gram91_run0Rows.map Grid.ofRows
private theorem box27689_15_gram91_run0_eq : (box27689_15_gram90_left.bind (run row27689Orientation.signs 32 0x71a3715353a2a152753252b6b576b573b273a2735273b5625371762132a052b66175b26575a3b573b273a27352732173a0735371762132a0b387a387617575a3a2732173a07353717031)) = box27689_15_gram91_run0 := by decide +kernel

private def box27689_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram91_run0.bind (run row27689Orientation.signs 5 0x71a3715353a2a1527532))).map Grid.toRows)
private def box27689_15_gram91_run32 : Option (Grid 12) := box27689_15_gram91_run32Rows.map Grid.ofRows
private theorem box27689_15_gram91_run32_eq : (box27689_15_gram91_run0.bind (run row27689Orientation.signs 5 0x71a3715353a2a1527532)) = box27689_15_gram91_run32 := by decide +kernel

private theorem box27689_15_gram91_run : box27689_15_gram90_left.bind (run row27689Orientation.signs 37 0x71a3715353a2a152753252b6b576b573b273a2735273b5625371762132a052b66175b26575a3b573b273a27352732173a0735371762132a0b387a387617575a3a2732173a07353717031) = box27689_15_gram91_run32 :=
  run_from_eq row27689Orientation.signs 32 5 0x71a3715353a2a152753252b6b576b573b273a2735273b5625371762132a052b66175b26575a3b573b273a27352732173a0735371762132a0b387a387617575a3a2732173a07353717031 box27689_15_gram91_run0_eq (box27689_15_gram91_run32_eq)

def box27689_15_gram91 : Tree 12 := .close 37 0x71a3715353a2a152753252b6b576b573b273a2735273b5625371762132a052b66175b26575a3b573b273a27352732173a0735371762132a0b387a387617575a3a2732173a07353717031
private theorem box27689_15_gram91_checked : box27689_15_gram91.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram91_run (by decide +kernel)

private def box27689_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram90_right.bind (run row27689Orientation.signs 30 0x52b6b576b5735273b562b2815371b176617582732173762132a0617575a3a273b1732173a0735371762132a0a387617575a3a27381732173a0737031))).map Grid.toRows)
private def box27689_15_gram92_run0 : Option (Grid 12) := box27689_15_gram92_run0Rows.map Grid.ofRows
private theorem box27689_15_gram92_run0_eq : (box27689_15_gram90_right.bind (run row27689Orientation.signs 30 0x52b6b576b5735273b562b2815371b176617582732173762132a0617575a3a273b1732173a0735371762132a0a387617575a3a27381732173a0737031)) = box27689_15_gram92_run0 := by decide +kernel

private theorem box27689_15_gram92_run : box27689_15_gram90_right.bind (run row27689Orientation.signs 30 0x52b6b576b5735273b562b2815371b176617582732173762132a0617575a3a273b1732173a0735371762132a0a387617575a3a27381732173a0737031) = box27689_15_gram92_run0 :=
  box27689_15_gram92_run0_eq

def box27689_15_gram92 : Tree 12 := .close 30 0x52b6b576b5735273b562b2815371b176617582732173762132a0617575a3a273b1732173a0735371762132a0a387617575a3a27381732173a0737031
private theorem box27689_15_gram92_checked : box27689_15_gram92.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram92_run (by decide +kernel)

def box27689_15_gram90 : Tree 12 := .split 9 0x32a061a5a65363525273a173a07353717031 3 7 (61245285775727) box27689_15_gram91 box27689_15_gram92
private theorem box27689_15_gram90_checked : box27689_15_gram90.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram90_run box27689_15_gram90_left_eq box27689_15_gram90_right_eq box27689_15_gram91_checked box27689_15_gram92_checked

private def box27689_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram89_right.bind (run row27689Orientation.signs 32 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6b175b265b573b273a273b072b56232a0b49052b6b375b265b273a2735273b072b562b37132a052b6b26575a3b573b273a2735273b173b562537132a052b6b26575a3b573b273a2735273b571b371537132a052b675a3b083b573b273a273b173b781b571b3715371403132a0b174817475a3b1738173a0738073537143717031))).map Grid.toRows)
private def box27689_15_gram93_run0 : Option (Grid 12) := box27689_15_gram93_run0Rows.map Grid.ofRows
private theorem box27689_15_gram93_run0_eq : (box27689_15_gram89_right.bind (run row27689Orientation.signs 32 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6b175b265b573b273a273b072b56232a0b49052b6b375b265b273a2735273b072b562b37132a052b6b26575a3b573b273a2735273b173b562537132a052b6b26575a3b573b273a2735273b571b371537132a052b675a3b083b573b273a273b173b781b571b3715371403132a0b174817475a3b1738173a0738073537143717031)) = box27689_15_gram93_run0 := by decide +kernel

private def box27689_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram93_run0.bind (run row27689Orientation.signs 32 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6b175b265b573b273a273b072b56232a0b49052b6b375b265b273a2735273b072b562b37132a052b6b26575a3b573b273a2735273b173b562537132a052b6b265))).map Grid.toRows)
private def box27689_15_gram93_run32 : Option (Grid 12) := box27689_15_gram93_run32Rows.map Grid.ofRows
private theorem box27689_15_gram93_run32_eq : (box27689_15_gram93_run0.bind (run row27689Orientation.signs 32 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6b175b265b573b273a273b072b56232a0b49052b6b375b265b273a2735273b072b562b37132a052b6b26575a3b573b273a2735273b173b562537132a052b6b265)) = box27689_15_gram93_run32 := by decide +kernel

private def box27689_15_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram93_run32.bind (run row27689Orientation.signs 27 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6))).map Grid.toRows)
private def box27689_15_gram93_run64 : Option (Grid 12) := box27689_15_gram93_run64Rows.map Grid.ofRows
private theorem box27689_15_gram93_run64_eq : (box27689_15_gram93_run32.bind (run row27689Orientation.signs 27 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6)) = box27689_15_gram93_run64 := by decide +kernel

private theorem box27689_15_gram93_run : box27689_15_gram89_right.bind (run row27689Orientation.signs 91 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6b175b265b573b273a273b072b56232a0b49052b6b375b265b273a2735273b072b562b37132a052b6b26575a3b573b273a2735273b173b562537132a052b6b26575a3b573b273a2735273b571b371537132a052b675a3b083b573b273a273b173b781b571b3715371403132a0b174817475a3b1738173a0738073537143717031) = box27689_15_gram93_run64 :=
  run_from_eq row27689Orientation.signs 32 59 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6b175b265b573b273a273b072b56232a0b49052b6b375b265b273a2735273b072b562b37132a052b6b26575a3b573b273a2735273b173b562537132a052b6b26575a3b573b273a2735273b571b371537132a052b675a3b083b573b273a273b173b781b571b3715371403132a0b174817475a3b1738173a0738073537143717031 box27689_15_gram93_run0_eq (run_from_eq row27689Orientation.signs 32 27 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6b175b265b573b273a273b072b56232a0b49052b6b375b265b273a2735273b072b562b37132a052b6b26575a3b573b273a2735273b173b562537132a052b6b265 box27689_15_gram93_run32_eq (box27689_15_gram93_run64_eq))

def box27689_15_gram93 : Tree 12 := .close 91 0xb275b26575a3b573527353a2b562a352b7327532b7815371b34052b6b175b265b083b573b273b072b5627532b78132a0b490b34052b6b175b265b573b273a273b072b56232a0b49052b6b375b265b273a2735273b072b562b37132a052b6b26575a3b573b273a2735273b173b562537132a052b6b26575a3b573b273a2735273b571b371537132a052b675a3b083b573b273a273b173b781b571b3715371403132a0b174817475a3b1738173a0738073537143717031
private theorem box27689_15_gram93_checked : box27689_15_gram93.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram93_run (by decide +kernel)

def box27689_15_gram89 : Tree 12 := .split 17 0x75a3a273537132a075a3a2736372537132a075a3a273a073327043a7b387a3877031 1 7 (-40553173015479) box27689_15_gram90 box27689_15_gram93
private theorem box27689_15_gram89_checked : box27689_15_gram89.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram89_run box27689_15_gram89_left_eq box27689_15_gram89_right_eq box27689_15_gram90_checked box27689_15_gram93_checked

private def box27689_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram88_right.bind (run row27689Orientation.signs 11 0x75a3a2736372537132a075a3a273a073a38770313270))).map Grid.toRows)
private def box27689_15_gram94_run0 : Option (Grid 12) := box27689_15_gram94_run0Rows.map Grid.ofRows
private theorem box27689_15_gram94_run0_eq : (box27689_15_gram88_right.bind (run row27689Orientation.signs 11 0x75a3a2736372537132a075a3a273a073a38770313270)) = box27689_15_gram94_run0 := by decide +kernel

private theorem box27689_15_gram94_run : box27689_15_gram88_right.bind (run row27689Orientation.signs 11 0x75a3a2736372537132a075a3a273a073a38770313270) = box27689_15_gram94_run0 :=
  box27689_15_gram94_run0_eq

private def box27689_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram94_run0 0 0 1 7 (-40553173015479) false).map Grid.toRows)
private def box27689_15_gram94_left : Option (Grid 12) := box27689_15_gram94_leftRows.map Grid.ofRows
private theorem box27689_15_gram94_left_eq : splitChild? row27689Orientation.signs box27689_15_gram94_run0 0 0 1 7 (-40553173015479) false = box27689_15_gram94_left := by decide +kernel

private def box27689_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram94_run0 0 0 1 7 (-40553173015479) true).map Grid.toRows)
private def box27689_15_gram94_right : Option (Grid 12) := box27689_15_gram94_rightRows.map Grid.ofRows
private theorem box27689_15_gram94_right_eq : splitChild? row27689Orientation.signs box27689_15_gram94_run0 0 0 1 7 (-40553173015479) true = box27689_15_gram94_right := by decide +kernel

private def box27689_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram94_left.bind (run row27689Orientation.signs 19 0x7051503132a0617575a361a5a2732173a6536352537132a075a35273a173a073507353717031))).map Grid.toRows)
private def box27689_15_gram95_run0 : Option (Grid 12) := box27689_15_gram95_run0Rows.map Grid.ofRows
private theorem box27689_15_gram95_run0_eq : (box27689_15_gram94_left.bind (run row27689Orientation.signs 19 0x7051503132a0617575a361a5a2732173a6536352537132a075a35273a173a073507353717031)) = box27689_15_gram95_run0 := by decide +kernel

private theorem box27689_15_gram95_run : box27689_15_gram94_left.bind (run row27689Orientation.signs 19 0x7051503132a0617575a361a5a2732173a6536352537132a075a35273a173a073507353717031) = box27689_15_gram95_run0 :=
  box27689_15_gram95_run0_eq

private def box27689_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram95_run0 0 0 3 7 (72241846655261) false).map Grid.toRows)
private def box27689_15_gram95_left : Option (Grid 12) := box27689_15_gram95_leftRows.map Grid.ofRows
private theorem box27689_15_gram95_left_eq : splitChild? row27689Orientation.signs box27689_15_gram95_run0 0 0 3 7 (72241846655261) false = box27689_15_gram95_left := by decide +kernel

private def box27689_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram95_run0 0 0 3 7 (72241846655261) true).map Grid.toRows)
private def box27689_15_gram95_right : Option (Grid 12) := box27689_15_gram95_rightRows.map Grid.ofRows
private theorem box27689_15_gram95_right_eq : splitChild? row27689Orientation.signs box27689_15_gram95_run0 0 0 3 7 (72241846655261) true = box27689_15_gram95_right := by decide +kernel

private def box27689_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram95_left.bind (run row27689Orientation.signs 32 0x75627652753276b1b78132a052b6b576b176617575a3b573a273527353717621b2a8617575a3ba738273b1732173a0735371762132a0b387a387617575a3a27381732173a073703176213270))).map Grid.toRows)
private def box27689_15_gram96_run0 : Option (Grid 12) := box27689_15_gram96_run0Rows.map Grid.ofRows
private theorem box27689_15_gram96_run0_eq : (box27689_15_gram95_left.bind (run row27689Orientation.signs 32 0x75627652753276b1b78132a052b6b576b176617575a3b573a273527353717621b2a8617575a3ba738273b1732173a0735371762132a0b387a387617575a3a27381732173a073703176213270)) = box27689_15_gram96_run0 := by decide +kernel

private def box27689_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram96_run0.bind (run row27689Orientation.signs 6 0x75627652753276b1b78132a0))).map Grid.toRows)
private def box27689_15_gram96_run32 : Option (Grid 12) := box27689_15_gram96_run32Rows.map Grid.ofRows
private theorem box27689_15_gram96_run32_eq : (box27689_15_gram96_run0.bind (run row27689Orientation.signs 6 0x75627652753276b1b78132a0)) = box27689_15_gram96_run32 := by decide +kernel

private theorem box27689_15_gram96_run : box27689_15_gram95_left.bind (run row27689Orientation.signs 38 0x75627652753276b1b78132a052b6b576b176617575a3b573a273527353717621b2a8617575a3ba738273b1732173a0735371762132a0b387a387617575a3a27381732173a073703176213270) = box27689_15_gram96_run32 :=
  run_from_eq row27689Orientation.signs 32 6 0x75627652753276b1b78132a052b6b576b176617575a3b573a273527353717621b2a8617575a3ba738273b1732173a0735371762132a0b387a387617575a3a27381732173a073703176213270 box27689_15_gram96_run0_eq (box27689_15_gram96_run32_eq)

def box27689_15_gram96 : Tree 12 := .close 38 0x75627652753276b1b78132a052b6b576b176617575a3b573a273527353717621b2a8617575a3ba738273b1732173a0735371762132a0b387a387617575a3a27381732173a073703176213270
private theorem box27689_15_gram96_checked : box27689_15_gram96.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram96_run (by decide +kernel)

private def box27689_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram95_right.bind (run row27689Orientation.signs 32 0x75627652753276b1b78132a052b6b186b576b176617575a3b573a2735273b17386b1b781b37153718621762132a0b2a8b176617575a3ba73a2738273b1732173a073537170515031762132a0b387a387617575a3a27381732173a073537170317621))).map Grid.toRows)
private def box27689_15_gram97_run0 : Option (Grid 12) := box27689_15_gram97_run0Rows.map Grid.ofRows
private theorem box27689_15_gram97_run0_eq : (box27689_15_gram95_right.bind (run row27689Orientation.signs 32 0x75627652753276b1b78132a052b6b186b576b176617575a3b573a2735273b17386b1b781b37153718621762132a0b2a8b176617575a3ba73a2738273b1732173a073537170515031762132a0b387a387617575a3a27381732173a073537170317621)) = box27689_15_gram97_run0 := by decide +kernel

private def box27689_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram97_run0.bind (run row27689Orientation.signs 17 0x75627652753276b1b78132a052b6b186b576b176617575a3b573a2735273b17386b1))).map Grid.toRows)
private def box27689_15_gram97_run32 : Option (Grid 12) := box27689_15_gram97_run32Rows.map Grid.ofRows
private theorem box27689_15_gram97_run32_eq : (box27689_15_gram97_run0.bind (run row27689Orientation.signs 17 0x75627652753276b1b78132a052b6b186b576b176617575a3b573a2735273b17386b1)) = box27689_15_gram97_run32 := by decide +kernel

private theorem box27689_15_gram97_run : box27689_15_gram95_right.bind (run row27689Orientation.signs 49 0x75627652753276b1b78132a052b6b186b576b176617575a3b573a2735273b17386b1b781b37153718621762132a0b2a8b176617575a3ba73a2738273b1732173a073537170515031762132a0b387a387617575a3a27381732173a073537170317621) = box27689_15_gram97_run32 :=
  run_from_eq row27689Orientation.signs 32 17 0x75627652753276b1b78132a052b6b186b576b176617575a3b573a2735273b17386b1b781b37153718621762132a0b2a8b176617575a3ba73a2738273b1732173a073537170515031762132a0b387a387617575a3a27381732173a073537170317621 box27689_15_gram97_run0_eq (box27689_15_gram97_run32_eq)

def box27689_15_gram97 : Tree 12 := .close 49 0x75627652753276b1b78132a052b6b186b576b176617575a3b573a2735273b17386b1b781b37153718621762132a0b2a8b176617575a3ba73a2738273b1732173a073537170515031762132a0b387a387617575a3a27381732173a073537170317621
private theorem box27689_15_gram97_checked : box27689_15_gram97.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram97_run (by decide +kernel)

def box27689_15_gram95 : Tree 12 := .split 19 0x7051503132a0617575a361a5a2732173a6536352537132a075a35273a173a073507353717031 3 7 (72241846655261) box27689_15_gram96 box27689_15_gram97
private theorem box27689_15_gram95_checked : box27689_15_gram95.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram95_run box27689_15_gram95_left_eq box27689_15_gram95_right_eq box27689_15_gram96_checked box27689_15_gram97_checked

private def box27689_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram94_right.bind (run row27689Orientation.signs 21 0x52b6b275b56252b6b26575a3b573b2735273b781b571b371537132a0b17475a3b1738173a07353717031))).map Grid.toRows)
private def box27689_15_gram98_run0 : Option (Grid 12) := box27689_15_gram98_run0Rows.map Grid.ofRows
private theorem box27689_15_gram98_run0_eq : (box27689_15_gram94_right.bind (run row27689Orientation.signs 21 0x52b6b275b56252b6b26575a3b573b2735273b781b571b371537132a0b17475a3b1738173a07353717031)) = box27689_15_gram98_run0 := by decide +kernel

private theorem box27689_15_gram98_run : box27689_15_gram94_right.bind (run row27689Orientation.signs 21 0x52b6b275b56252b6b26575a3b573b2735273b781b571b371537132a0b17475a3b1738173a07353717031) = box27689_15_gram98_run0 :=
  box27689_15_gram98_run0_eq

def box27689_15_gram98 : Tree 12 := .close 21 0x52b6b275b56252b6b26575a3b573b2735273b781b571b371537132a0b17475a3b1738173a07353717031
private theorem box27689_15_gram98_checked : box27689_15_gram98.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram98_run (by decide +kernel)

def box27689_15_gram94 : Tree 12 := .split 11 0x75a3a2736372537132a075a3a273a073a38770313270 1 7 (-40553173015479) box27689_15_gram95 box27689_15_gram98
private theorem box27689_15_gram94_checked : box27689_15_gram94.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram94_run box27689_15_gram94_left_eq box27689_15_gram94_right_eq box27689_15_gram95_checked box27689_15_gram98_checked

def box27689_15_gram88 : Tree 12 := .split 4 0xa471a187a0877031 3 7 (66743566215494) box27689_15_gram89 box27689_15_gram94
theorem box27689_15_gram88_checked : box27689_15_gram88.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram88_run box27689_15_gram88_left_eq box27689_15_gram88_right_eq box27689_15_gram89_checked box27689_15_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
