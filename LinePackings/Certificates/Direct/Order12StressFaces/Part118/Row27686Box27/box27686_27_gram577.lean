module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram539_right.bind (run row27686Orientation.signs 4 0x703270313270a471))).map Grid.toRows)
private def box27686_27_gram577_run0 : Option (Grid 12) := box27686_27_gram577_run0Rows.map Grid.ofRows
private theorem box27686_27_gram577_run0_eq : (box27686_27_gram539_right.bind (run row27686Orientation.signs 4 0x703270313270a471)) = box27686_27_gram577_run0 := by decide +kernel

private theorem box27686_27_gram577_run : box27686_27_gram539_right.bind (run row27686Orientation.signs 4 0x703270313270a471) = box27686_27_gram577_run0 :=
  box27686_27_gram577_run0_eq

private def box27686_27_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram577_run0 0 0 3 7 (-50088197390671) false).map Grid.toRows)
private def box27686_27_gram577_left : Option (Grid 12) := box27686_27_gram577_leftRows.map Grid.ofRows
private theorem box27686_27_gram577_left_eq : splitChild? row27686Orientation.signs box27686_27_gram577_run0 0 0 3 7 (-50088197390671) false = box27686_27_gram577_left := by decide +kernel

private def box27686_27_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram577_run0 0 0 3 7 (-50088197390671) true).map Grid.toRows)
private def box27686_27_gram577_right : Option (Grid 12) := box27686_27_gram577_rightRows.map Grid.ofRows
private theorem box27686_27_gram577_right_eq : splitChild? row27686Orientation.signs box27686_27_gram577_run0 0 0 3 7 (-50088197390671) true = box27686_27_gram577_right := by decide +kernel

private def box27686_27_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram577_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371))).map Grid.toRows)
private def box27686_27_gram578_run0 : Option (Grid 12) := box27686_27_gram578_run0Rows.map Grid.ofRows
private theorem box27686_27_gram578_run0_eq : (box27686_27_gram577_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371)) = box27686_27_gram578_run0 := by decide +kernel

private theorem box27686_27_gram578_run : box27686_27_gram577_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371) = box27686_27_gram578_run0 :=
  box27686_27_gram578_run0_eq

def box27686_27_gram578 : Tree 12 := .close 4 0x734143a771a3a371
private theorem box27686_27_gram578_checked : box27686_27_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram577_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram578_run (by decide +kernel)

private def box27686_27_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram577_right.bind (run row27686Orientation.signs 32 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a321737132a37153712130321075a321737132a371213032102173923021303210217321303210213021733270))).map Grid.toRows)
private def box27686_27_gram579_run0 : Option (Grid 12) := box27686_27_gram579_run0Rows.map Grid.ofRows
private theorem box27686_27_gram579_run0_eq : (box27686_27_gram577_right.bind (run row27686Orientation.signs 32 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a321737132a37153712130321075a321737132a371213032102173923021303210217321303210213021733270)) = box27686_27_gram579_run0 := by decide +kernel

private def box27686_27_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram579_run0.bind (run row27686Orientation.signs 6 0x75a3a17321737132a3715371))).map Grid.toRows)
private def box27686_27_gram579_run32 : Option (Grid 12) := box27686_27_gram579_run32Rows.map Grid.ofRows
private theorem box27686_27_gram579_run32_eq : (box27686_27_gram579_run0.bind (run row27686Orientation.signs 6 0x75a3a17321737132a3715371)) = box27686_27_gram579_run32 := by decide +kernel

private theorem box27686_27_gram579_run : box27686_27_gram577_right.bind (run row27686Orientation.signs 38 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a321737132a37153712130321075a321737132a371213032102173923021303210217321303210213021733270) = box27686_27_gram579_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a321737132a37153712130321075a321737132a371213032102173923021303210217321303210213021733270 box27686_27_gram579_run0_eq (box27686_27_gram579_run32_eq)

private def box27686_27_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram579_run32 0 0 1 10 (136155319418217) false).map Grid.toRows)
private def box27686_27_gram579_left : Option (Grid 12) := box27686_27_gram579_leftRows.map Grid.ofRows
private theorem box27686_27_gram579_left_eq : splitChild? row27686Orientation.signs box27686_27_gram579_run32 0 0 1 10 (136155319418217) false = box27686_27_gram579_left := by decide +kernel

private def box27686_27_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram579_run32 0 0 1 10 (136155319418217) true).map Grid.toRows)
private def box27686_27_gram579_right : Option (Grid 12) := box27686_27_gram579_rightRows.map Grid.ofRows
private theorem box27686_27_gram579_right_eq : splitChild? row27686Orientation.signs box27686_27_gram579_run32 0 0 1 10 (136155319418217) true = box27686_27_gram579_right := by decide +kernel

private def box27686_27_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram579_left.bind (run row27686Orientation.signs 3 0x6320437554a1))).map Grid.toRows)
private def box27686_27_gram580_run0 : Option (Grid 12) := box27686_27_gram580_run0Rows.map Grid.ofRows
private theorem box27686_27_gram580_run0_eq : (box27686_27_gram579_left.bind (run row27686Orientation.signs 3 0x6320437554a1)) = box27686_27_gram580_run0 := by decide +kernel

private theorem box27686_27_gram580_run : box27686_27_gram579_left.bind (run row27686Orientation.signs 3 0x6320437554a1) = box27686_27_gram580_run0 :=
  box27686_27_gram580_run0_eq

private def box27686_27_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram580_run0 0 0 1 7 (-65186680448382) false).map Grid.toRows)
private def box27686_27_gram580_left : Option (Grid 12) := box27686_27_gram580_leftRows.map Grid.ofRows
private theorem box27686_27_gram580_left_eq : splitChild? row27686Orientation.signs box27686_27_gram580_run0 0 0 1 7 (-65186680448382) false = box27686_27_gram580_left := by decide +kernel

private def box27686_27_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram580_run0 0 0 1 7 (-65186680448382) true).map Grid.toRows)
private def box27686_27_gram580_right : Option (Grid 12) := box27686_27_gram580_rightRows.map Grid.ofRows
private theorem box27686_27_gram580_right_eq : splitChild? row27686Orientation.signs box27686_27_gram580_run0 0 0 1 7 (-65186680448382) true = box27686_27_gram580_right := by decide +kernel

private def box27686_27_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram580_left.bind (run row27686Orientation.signs 17 0x973191408493985395438571547153714031a974957487a3914375a1a47143719731))).map Grid.toRows)
private def box27686_27_gram581_run0 : Option (Grid 12) := box27686_27_gram581_run0Rows.map Grid.ofRows
private theorem box27686_27_gram581_run0_eq : (box27686_27_gram580_left.bind (run row27686Orientation.signs 17 0x973191408493985395438571547153714031a974957487a3914375a1a47143719731)) = box27686_27_gram581_run0 := by decide +kernel

private theorem box27686_27_gram581_run : box27686_27_gram580_left.bind (run row27686Orientation.signs 17 0x973191408493985395438571547153714031a974957487a3914375a1a47143719731) = box27686_27_gram581_run0 :=
  box27686_27_gram581_run0_eq

private def box27686_27_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram581_run0 0 0 3 7 (-37693999143788) false).map Grid.toRows)
private def box27686_27_gram581_left : Option (Grid 12) := box27686_27_gram581_leftRows.map Grid.ofRows
private theorem box27686_27_gram581_left_eq : splitChild? row27686Orientation.signs box27686_27_gram581_run0 0 0 3 7 (-37693999143788) false = box27686_27_gram581_left := by decide +kernel

private def box27686_27_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram581_run0 0 0 3 7 (-37693999143788) true).map Grid.toRows)
private def box27686_27_gram581_right : Option (Grid 12) := box27686_27_gram581_rightRows.map Grid.ofRows
private theorem box27686_27_gram581_right_eq : splitChild? row27686Orientation.signs box27686_27_gram581_run0 0 0 3 7 (-37693999143788) true = box27686_27_gram581_right := by decide +kernel

private def box27686_27_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram581_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_27_gram582_run0 : Option (Grid 12) := box27686_27_gram582_run0Rows.map Grid.ofRows
private theorem box27686_27_gram582_run0_eq : (box27686_27_gram581_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_27_gram582_run0 := by decide +kernel

private theorem box27686_27_gram582_run : box27686_27_gram581_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_27_gram582_run0 :=
  box27686_27_gram582_run0_eq

def box27686_27_gram582 : Tree 12 := .close 1 0x3174
private theorem box27686_27_gram582_checked : box27686_27_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram582_run (by decide +kernel)

private def box27686_27_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram581_right.bind (run row27686Orientation.signs 23 0x2173213032105273217321303210217321303210217385718471a9402130321087a32173a073a371703121303210))).map Grid.toRows)
private def box27686_27_gram583_run0 : Option (Grid 12) := box27686_27_gram583_run0Rows.map Grid.ofRows
private theorem box27686_27_gram583_run0_eq : (box27686_27_gram581_right.bind (run row27686Orientation.signs 23 0x2173213032105273217321303210217321303210217385718471a9402130321087a32173a073a371703121303210)) = box27686_27_gram583_run0 := by decide +kernel

private theorem box27686_27_gram583_run : box27686_27_gram581_right.bind (run row27686Orientation.signs 23 0x2173213032105273217321303210217321303210217385718471a9402130321087a32173a073a371703121303210) = box27686_27_gram583_run0 :=
  box27686_27_gram583_run0_eq

private def box27686_27_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram583_run0 0 0 1 10 (127375177352552) false).map Grid.toRows)
private def box27686_27_gram583_left : Option (Grid 12) := box27686_27_gram583_leftRows.map Grid.ofRows
private theorem box27686_27_gram583_left_eq : splitChild? row27686Orientation.signs box27686_27_gram583_run0 0 0 1 10 (127375177352552) false = box27686_27_gram583_left := by decide +kernel

private def box27686_27_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram583_run0 0 0 1 10 (127375177352552) true).map Grid.toRows)
private def box27686_27_gram583_right : Option (Grid 12) := box27686_27_gram583_rightRows.map Grid.ofRows
private theorem box27686_27_gram583_right_eq : splitChild? row27686Orientation.signs box27686_27_gram583_run0 0 0 1 10 (127375177352552) true = box27686_27_gram583_right := by decide +kernel

private def box27686_27_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram583_left.bind (run row27686Orientation.signs 13 0x61a5a653765363527632527353716352703275a1632121303210))).map Grid.toRows)
private def box27686_27_gram584_run0 : Option (Grid 12) := box27686_27_gram584_run0Rows.map Grid.ofRows
private theorem box27686_27_gram584_run0_eq : (box27686_27_gram583_left.bind (run row27686Orientation.signs 13 0x61a5a653765363527632527353716352703275a1632121303210)) = box27686_27_gram584_run0 := by decide +kernel

private theorem box27686_27_gram584_run : box27686_27_gram583_left.bind (run row27686Orientation.signs 13 0x61a5a653765363527632527353716352703275a1632121303210) = box27686_27_gram584_run0 :=
  box27686_27_gram584_run0_eq

private def box27686_27_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram584_run0 0 0 1 7 (-73137512444958) false).map Grid.toRows)
private def box27686_27_gram584_left : Option (Grid 12) := box27686_27_gram584_leftRows.map Grid.ofRows
private theorem box27686_27_gram584_left_eq : splitChild? row27686Orientation.signs box27686_27_gram584_run0 0 0 1 7 (-73137512444958) false = box27686_27_gram584_left := by decide +kernel

private def box27686_27_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram584_run0 0 0 1 7 (-73137512444958) true).map Grid.toRows)
private def box27686_27_gram584_right : Option (Grid 12) := box27686_27_gram584_rightRows.map Grid.ofRows
private theorem box27686_27_gram584_right_eq : splitChild? row27686Orientation.signs box27686_27_gram584_run0 0 0 1 7 (-73137512444958) true = box27686_27_gram584_right := by decide +kernel

private def box27686_27_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram584_left.bind (run row27686Orientation.signs 32 0x6054649396739753765364539562965263526052753264a15041529664a561a5a675957492a3a6939673527395436352763254715371a941974197315031a94091409610a2735273a073914390436072635275a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_27_gram585_run0 : Option (Grid 12) := box27686_27_gram585_run0Rows.map Grid.ofRows
private theorem box27686_27_gram585_run0_eq : (box27686_27_gram584_left.bind (run row27686Orientation.signs 32 0x6054649396739753765364539562965263526052753264a15041529664a561a5a675957492a3a6939673527395436352763254715371a941974197315031a94091409610a2735273a073914390436072635275a1a471a3715371437170317621)) = box27686_27_gram585_run0 := by decide +kernel

private def box27686_27_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram585_run0.bind (run row27686Orientation.signs 16 0x6054649396739753765364539562965263526052753264a15041529664a561a5))).map Grid.toRows)
private def box27686_27_gram585_run32 : Option (Grid 12) := box27686_27_gram585_run32Rows.map Grid.ofRows
private theorem box27686_27_gram585_run32_eq : (box27686_27_gram585_run0.bind (run row27686Orientation.signs 16 0x6054649396739753765364539562965263526052753264a15041529664a561a5)) = box27686_27_gram585_run32 := by decide +kernel

private theorem box27686_27_gram585_run : box27686_27_gram584_left.bind (run row27686Orientation.signs 48 0x6054649396739753765364539562965263526052753264a15041529664a561a5a675957492a3a6939673527395436352763254715371a941974197315031a94091409610a2735273a073914390436072635275a1a471a3715371437170317621) = box27686_27_gram585_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x6054649396739753765364539562965263526052753264a15041529664a561a5a675957492a3a6939673527395436352763254715371a941974197315031a94091409610a2735273a073914390436072635275a1a471a3715371437170317621 box27686_27_gram585_run0_eq (box27686_27_gram585_run32_eq)

def box27686_27_gram585 : Tree 12 := .close 48 0x6054649396739753765364539562965263526052753264a15041529664a561a5a675957492a3a6939673527395436352763254715371a941974197315031a94091409610a2735273a073914390436072635275a1a471a3715371437170317621
private theorem box27686_27_gram585_checked : box27686_27_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram584_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram585_run (by decide +kernel)

private def box27686_27_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram584_right.bind (run row27686Orientation.signs 32 0x946364536472637276526352763254714231752121303210529696a392a3a693a27352732173a653954363726352547153717621a94021309610321061a5a97452732173a073a65390436372607275a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_27_gram586_run0 : Option (Grid 12) := box27686_27_gram586_run0Rows.map Grid.ofRows
private theorem box27686_27_gram586_run0_eq : (box27686_27_gram584_right.bind (run row27686Orientation.signs 32 0x946364536472637276526352763254714231752121303210529696a392a3a693a27352732173a653954363726352547153717621a94021309610321061a5a97452732173a073a65390436372607275a1a471a37153714371973170317621)) = box27686_27_gram586_run0 := by decide +kernel

private def box27686_27_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram586_run0.bind (run row27686Orientation.signs 15 0x946364536472637276526352763254714231752121303210529696a392a3))).map Grid.toRows)
private def box27686_27_gram586_run32 : Option (Grid 12) := box27686_27_gram586_run32Rows.map Grid.ofRows
private theorem box27686_27_gram586_run32_eq : (box27686_27_gram586_run0.bind (run row27686Orientation.signs 15 0x946364536472637276526352763254714231752121303210529696a392a3)) = box27686_27_gram586_run32 := by decide +kernel

private theorem box27686_27_gram586_run : box27686_27_gram584_right.bind (run row27686Orientation.signs 47 0x946364536472637276526352763254714231752121303210529696a392a3a693a27352732173a653954363726352547153717621a94021309610321061a5a97452732173a073a65390436372607275a1a471a37153714371973170317621) = box27686_27_gram586_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x946364536472637276526352763254714231752121303210529696a392a3a693a27352732173a653954363726352547153717621a94021309610321061a5a97452732173a073a65390436372607275a1a471a37153714371973170317621 box27686_27_gram586_run0_eq (box27686_27_gram586_run32_eq)

def box27686_27_gram586 : Tree 12 := .close 47 0x946364536472637276526352763254714231752121303210529696a392a3a693a27352732173a653954363726352547153717621a94021309610321061a5a97452732173a073a65390436372607275a1a471a37153714371973170317621
private theorem box27686_27_gram586_checked : box27686_27_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram584_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram586_run (by decide +kernel)

def box27686_27_gram584 : Tree 12 := .split 13 0x61a5a653765363527632527353716352703275a1632121303210 1 7 (-73137512444958) box27686_27_gram585 box27686_27_gram586
private theorem box27686_27_gram584_checked : box27686_27_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram583_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram584_run box27686_27_gram584_left_eq box27686_27_gram584_right_eq box27686_27_gram585_checked box27686_27_gram586_checked

private def box27686_27_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram583_right.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940984086b961a596a392a390a38493a2738273a653956296526352a621a9409840321061a5957496a392a390a380a38493a27352732173a6539543635296a1847153719741a031a6216321a940984091402130321061a587a390a380a38493a973a2735273217380739853a6539543635287a175a154a1a471a371a03121303210))).map Grid.toRows)
private def box27686_27_gram587_run0 : Option (Grid 12) := box27686_27_gram587_run0Rows.map Grid.ofRows
private theorem box27686_27_gram587_run0_eq : (box27686_27_gram583_right.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940984086b961a596a392a390a38493a2738273a653956296526352a621a9409840321061a5957496a392a390a380a38493a27352732173a6539543635296a1847153719741a031a6216321a940984091402130321061a587a390a380a38493a973a2735273217380739853a6539543635287a175a154a1a471a371a03121303210)) = box27686_27_gram587_run0 := by decide +kernel

private def box27686_27_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram587_run0.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940984086b961a596a392a390a38493a2738273a653956296526352a621a9409840321061a5957496a392a390a380a38493a27352732173a6539543635296a18471))).map Grid.toRows)
private def box27686_27_gram587_run32 : Option (Grid 12) := box27686_27_gram587_run32Rows.map Grid.ofRows
private theorem box27686_27_gram587_run32_eq : (box27686_27_gram587_run0.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940984086b961a596a392a390a38493a2738273a653956296526352a621a9409840321061a5957496a392a390a380a38493a27352732173a6539543635296a18471)) = box27686_27_gram587_run32 := by decide +kernel

private def box27686_27_gram587_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram587_run32.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940))).map Grid.toRows)
private def box27686_27_gram587_run64 : Option (Grid 12) := box27686_27_gram587_run64Rows.map Grid.ofRows
private theorem box27686_27_gram587_run64_eq : (box27686_27_gram587_run32.bind (run row27686Orientation.signs 32 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940)) = box27686_27_gram587_run64 := by decide +kernel

private def box27686_27_gram587_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram587_run64.bind (run row27686Orientation.signs 19 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493))).map Grid.toRows)
private def box27686_27_gram587_run96 : Option (Grid 12) := box27686_27_gram587_run96Rows.map Grid.ofRows
private theorem box27686_27_gram587_run96_eq : (box27686_27_gram587_run64.bind (run row27686Orientation.signs 19 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493)) = box27686_27_gram587_run96 := by decide +kernel

private theorem box27686_27_gram587_run : box27686_27_gram583_right.bind (run row27686Orientation.signs 115 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940984086b961a596a392a390a38493a2738273a653956296526352a621a9409840321061a5957496a392a390a380a38493a27352732173a6539543635296a1847153719741a031a6216321a940984091402130321061a587a390a380a38493a973a2735273217380739853a6539543635287a175a154a1a471a371a03121303210) = box27686_27_gram587_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940984086b961a596a392a390a38493a2738273a653956296526352a621a9409840321061a5957496a392a390a380a38493a27352732173a6539543635296a1847153719741a031a6216321a940984091402130321061a587a390a380a38493a973a2735273217380739853a6539543635287a175a154a1a471a371a03121303210 box27686_27_gram587_run0_eq (run_from_eq row27686Orientation.signs 32 51 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940984086b961a596a392a390a38493a2738273a653956296526352a621a9409840321061a5957496a392a390a380a38493a27352732173a6539543635296a18471 box27686_27_gram587_run32_eq (run_from_eq row27686Orientation.signs 32 19 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940 box27686_27_gram587_run64_eq (box27686_27_gram587_run96_eq)))

def box27686_27_gram587 : Tree 12 := .close 115 0x9265957497539562965296b898b6957492a3a953975395629652984086b996b898b692a38493a98395629652984086b998b692a38493a95395629652984086b998b692a38493956296528621a940984086b998b661a592a390a3849395629652a6218621a940984086b961a596a392a390a38493a2738273a653956296526352a621a9409840321061a5957496a392a390a380a38493a27352732173a6539543635296a1847153719741a031a6216321a940984091402130321061a587a390a380a38493a973a2735273217380739853a6539543635287a175a154a1a471a371a03121303210
private theorem box27686_27_gram587_checked : box27686_27_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram583_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram587_run (by decide +kernel)

def box27686_27_gram583 : Tree 12 := .split 23 0x2173213032105273217321303210217321303210217385718471a9402130321087a32173a073a371703121303210 1 10 (127375177352552) box27686_27_gram584 box27686_27_gram587
private theorem box27686_27_gram583_checked : box27686_27_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram581_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram583_run box27686_27_gram583_left_eq box27686_27_gram583_right_eq box27686_27_gram584_checked box27686_27_gram587_checked

def box27686_27_gram581 : Tree 12 := .split 17 0x973191408493985395438571547153714031a974957487a3914375a1a47143719731 3 7 (-37693999143788) box27686_27_gram582 box27686_27_gram583
private theorem box27686_27_gram581_checked : box27686_27_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram580_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram581_run box27686_27_gram581_left_eq box27686_27_gram581_right_eq box27686_27_gram582_checked box27686_27_gram583_checked

private def box27686_27_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram580_right.bind (run row27686Orientation.signs 5 0x73212130321021733271))).map Grid.toRows)
private def box27686_27_gram588_run0 : Option (Grid 12) := box27686_27_gram588_run0Rows.map Grid.ofRows
private theorem box27686_27_gram588_run0_eq : (box27686_27_gram580_right.bind (run row27686Orientation.signs 5 0x73212130321021733271)) = box27686_27_gram588_run0 := by decide +kernel

private theorem box27686_27_gram588_run : box27686_27_gram580_right.bind (run row27686Orientation.signs 5 0x73212130321021733271) = box27686_27_gram588_run0 :=
  box27686_27_gram588_run0_eq

def box27686_27_gram588 : Tree 12 := .close 5 0x73212130321021733271
private theorem box27686_27_gram588_checked : box27686_27_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram580_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram588_run (by decide +kernel)

def box27686_27_gram580 : Tree 12 := .split 3 0x6320437554a1 1 7 (-65186680448382) box27686_27_gram581 box27686_27_gram588
private theorem box27686_27_gram580_checked : box27686_27_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram579_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram580_run box27686_27_gram580_left_eq box27686_27_gram580_right_eq box27686_27_gram581_checked box27686_27_gram588_checked

private def box27686_27_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram579_right.bind (run row27686Orientation.signs 32 0x9265957492a39753956296525471962192a09650a940914021309610321040a7957475a392a352a390a350a3a27352732173a0735073a9539753a9439543914361526052703273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210))).map Grid.toRows)
private def box27686_27_gram589_run0 : Option (Grid 12) := box27686_27_gram589_run0Rows.map Grid.ofRows
private theorem box27686_27_gram589_run0_eq : (box27686_27_gram579_right.bind (run row27686Orientation.signs 32 0x9265957492a39753956296525471962192a09650a940914021309610321040a7957475a392a352a390a350a3a27352732173a0735073a9539753a9439543914361526052703273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210)) = box27686_27_gram589_run0 := by decide +kernel

private def box27686_27_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram589_run0.bind (run row27686Orientation.signs 32 0x9265957492a39753956296525471962192a09650a940914021309610321040a7957475a392a352a390a350a3a27352732173a0735073a9539753a94395439143))).map Grid.toRows)
private def box27686_27_gram589_run32 : Option (Grid 12) := box27686_27_gram589_run32Rows.map Grid.ofRows
private theorem box27686_27_gram589_run32_eq : (box27686_27_gram589_run0.bind (run row27686Orientation.signs 32 0x9265957492a39753956296525471962192a09650a940914021309610321040a7957475a392a352a390a350a3a27352732173a0735073a9539753a94395439143)) = box27686_27_gram589_run32 := by decide +kernel

private theorem box27686_27_gram589_run : box27686_27_gram579_right.bind (run row27686Orientation.signs 64 0x9265957492a39753956296525471962192a09650a940914021309610321040a7957475a392a352a390a350a3a27352732173a0735073a9539753a9439543914361526052703273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210) = box27686_27_gram589_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x9265957492a39753956296525471962192a09650a940914021309610321040a7957475a392a352a390a350a3a27352732173a0735073a9539753a9439543914361526052703273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210 box27686_27_gram589_run0_eq (box27686_27_gram589_run32_eq)

def box27686_27_gram589 : Tree 12 := .close 64 0x9265957492a39753956296525471962192a09650a940914021309610321040a7957475a392a352a390a350a3a27352732173a0735073a9539753a9439543914361526052703273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210
private theorem box27686_27_gram589_checked : box27686_27_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram579_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram589_run (by decide +kernel)

def box27686_27_gram579 : Tree 12 := .split 38 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a321737132a37153712130321075a321737132a371213032102173923021303210217321303210213021733270 1 10 (136155319418217) box27686_27_gram580 box27686_27_gram589
private theorem box27686_27_gram579_checked : box27686_27_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram577_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram579_run box27686_27_gram579_left_eq box27686_27_gram579_right_eq box27686_27_gram580_checked box27686_27_gram589_checked

def box27686_27_gram577 : Tree 12 := .split 4 0x703270313270a471 3 7 (-50088197390671) box27686_27_gram578 box27686_27_gram579
theorem box27686_27_gram577_checked : box27686_27_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram577_run box27686_27_gram577_left_eq box27686_27_gram577_right_eq box27686_27_gram578_checked box27686_27_gram579_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
