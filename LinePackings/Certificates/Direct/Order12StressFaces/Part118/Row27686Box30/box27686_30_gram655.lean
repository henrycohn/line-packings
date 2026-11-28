module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram603_right.bind (run row27686Orientation.signs 2 0xa471a371))).map Grid.toRows)
private def box27686_30_gram655_run0 : Option (Grid 12) := box27686_30_gram655_run0Rows.map Grid.ofRows
private theorem box27686_30_gram655_run0_eq : (box27686_30_gram603_right.bind (run row27686Orientation.signs 2 0xa471a371)) = box27686_30_gram655_run0 := by decide +kernel

private theorem box27686_30_gram655_run : box27686_30_gram603_right.bind (run row27686Orientation.signs 2 0xa471a371) = box27686_30_gram655_run0 :=
  box27686_30_gram655_run0_eq

private def box27686_30_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram655_run0 0 0 3 7 (-47524007205028) false).map Grid.toRows)
private def box27686_30_gram655_left : Option (Grid 12) := box27686_30_gram655_leftRows.map Grid.ofRows
private theorem box27686_30_gram655_left_eq : splitChild? row27686Orientation.signs box27686_30_gram655_run0 0 0 3 7 (-47524007205028) false = box27686_30_gram655_left := by decide +kernel

private def box27686_30_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram655_run0 0 0 3 7 (-47524007205028) true).map Grid.toRows)
private def box27686_30_gram655_right : Option (Grid 12) := box27686_30_gram655_rightRows.map Grid.ofRows
private theorem box27686_30_gram655_right_eq : splitChild? row27686Orientation.signs box27686_30_gram655_run0 0 0 3 7 (-47524007205028) true = box27686_30_gram655_right := by decide +kernel

private def box27686_30_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram655_left.bind (run row27686Orientation.signs 5 0x71434371734143a771a3))).map Grid.toRows)
private def box27686_30_gram656_run0 : Option (Grid 12) := box27686_30_gram656_run0Rows.map Grid.ofRows
private theorem box27686_30_gram656_run0_eq : (box27686_30_gram655_left.bind (run row27686Orientation.signs 5 0x71434371734143a771a3)) = box27686_30_gram656_run0 := by decide +kernel

private theorem box27686_30_gram656_run : box27686_30_gram655_left.bind (run row27686Orientation.signs 5 0x71434371734143a771a3) = box27686_30_gram656_run0 :=
  box27686_30_gram656_run0_eq

def box27686_30_gram656 : Tree 12 := .close 5 0x71434371734143a771a3
private theorem box27686_30_gram656_checked : box27686_30_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram655_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram656_run (by decide +kernel)

private def box27686_30_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram655_right.bind (run row27686Orientation.signs 19 0x21732130321021732130321021732130321021733210217321303270923043a7703270313270))).map Grid.toRows)
private def box27686_30_gram657_run0 : Option (Grid 12) := box27686_30_gram657_run0Rows.map Grid.ofRows
private theorem box27686_30_gram657_run0_eq : (box27686_30_gram655_right.bind (run row27686Orientation.signs 19 0x21732130321021732130321021732130321021733210217321303270923043a7703270313270)) = box27686_30_gram657_run0 := by decide +kernel

private theorem box27686_30_gram657_run : box27686_30_gram655_right.bind (run row27686Orientation.signs 19 0x21732130321021732130321021732130321021733210217321303270923043a7703270313270) = box27686_30_gram657_run0 :=
  box27686_30_gram657_run0_eq

private def box27686_30_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram657_run0 0 0 1 7 (-65519636153797) false).map Grid.toRows)
private def box27686_30_gram657_left : Option (Grid 12) := box27686_30_gram657_leftRows.map Grid.ofRows
private theorem box27686_30_gram657_left_eq : splitChild? row27686Orientation.signs box27686_30_gram657_run0 0 0 1 7 (-65519636153797) false = box27686_30_gram657_left := by decide +kernel

private def box27686_30_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram657_run0 0 0 1 7 (-65519636153797) true).map Grid.toRows)
private def box27686_30_gram657_right : Option (Grid 12) := box27686_30_gram657_rightRows.map Grid.ofRows
private theorem box27686_30_gram657_right_eq : splitChild? row27686Orientation.signs box27686_30_gram657_run0 0 0 1 7 (-65519636153797) true = box27686_30_gram657_right := by decide +kernel

private def box27686_30_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram657_left.bind (run row27686Orientation.signs 21 0x53712130321075a321735371213032102173403121303210a1732173914375a1a3714371703121303210))).map Grid.toRows)
private def box27686_30_gram658_run0 : Option (Grid 12) := box27686_30_gram658_run0Rows.map Grid.ofRows
private theorem box27686_30_gram658_run0_eq : (box27686_30_gram657_left.bind (run row27686Orientation.signs 21 0x53712130321075a321735371213032102173403121303210a1732173914375a1a3714371703121303210)) = box27686_30_gram658_run0 := by decide +kernel

private theorem box27686_30_gram658_run : box27686_30_gram657_left.bind (run row27686Orientation.signs 21 0x53712130321075a321735371213032102173403121303210a1732173914375a1a3714371703121303210) = box27686_30_gram658_run0 :=
  box27686_30_gram658_run0_eq

private def box27686_30_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram658_run0 0 0 1 10 (136053975241352) false).map Grid.toRows)
private def box27686_30_gram658_left : Option (Grid 12) := box27686_30_gram658_leftRows.map Grid.ofRows
private theorem box27686_30_gram658_left_eq : splitChild? row27686Orientation.signs box27686_30_gram658_run0 0 0 1 10 (136053975241352) false = box27686_30_gram658_left := by decide +kernel

private def box27686_30_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram658_run0 0 0 1 10 (136053975241352) true).map Grid.toRows)
private def box27686_30_gram658_right : Option (Grid 12) := box27686_30_gram658_rightRows.map Grid.ofRows
private theorem box27686_30_gram658_right_eq : splitChild? row27686Orientation.signs box27686_30_gram658_run0 0 0 1 10 (136053975241352) true = box27686_30_gram658_right := by decide +kernel

private def box27686_30_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram658_left.bind (run row27686Orientation.signs 8 0x6320605250419574527375a154a1a471))).map Grid.toRows)
private def box27686_30_gram659_run0 : Option (Grid 12) := box27686_30_gram659_run0Rows.map Grid.ofRows
private theorem box27686_30_gram659_run0_eq : (box27686_30_gram658_left.bind (run row27686Orientation.signs 8 0x6320605250419574527375a154a1a471)) = box27686_30_gram659_run0 := by decide +kernel

private theorem box27686_30_gram659_run : box27686_30_gram658_left.bind (run row27686Orientation.signs 8 0x6320605250419574527375a154a1a471) = box27686_30_gram659_run0 :=
  box27686_30_gram659_run0_eq

private def box27686_30_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram659_run0 0 0 3 7 (-36320923747993) false).map Grid.toRows)
private def box27686_30_gram659_left : Option (Grid 12) := box27686_30_gram659_leftRows.map Grid.ofRows
private theorem box27686_30_gram659_left_eq : splitChild? row27686Orientation.signs box27686_30_gram659_run0 0 0 3 7 (-36320923747993) false = box27686_30_gram659_left := by decide +kernel

private def box27686_30_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram659_run0 0 0 3 7 (-36320923747993) true).map Grid.toRows)
private def box27686_30_gram659_right : Option (Grid 12) := box27686_30_gram659_rightRows.map Grid.ofRows
private theorem box27686_30_gram659_right_eq : splitChild? row27686Orientation.signs box27686_30_gram659_run0 0 0 3 7 (-36320923747993) true = box27686_30_gram659_right := by decide +kernel

private def box27686_30_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram659_left.bind (run row27686Orientation.signs 7 0x6352213032105273217332102173))).map Grid.toRows)
private def box27686_30_gram660_run0 : Option (Grid 12) := box27686_30_gram660_run0Rows.map Grid.ofRows
private theorem box27686_30_gram660_run0_eq : (box27686_30_gram659_left.bind (run row27686Orientation.signs 7 0x6352213032105273217332102173)) = box27686_30_gram660_run0 := by decide +kernel

private theorem box27686_30_gram660_run : box27686_30_gram659_left.bind (run row27686Orientation.signs 7 0x6352213032105273217332102173) = box27686_30_gram660_run0 :=
  box27686_30_gram660_run0_eq

private def box27686_30_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram660_run0 0 0 1 7 (-74548906098962) false).map Grid.toRows)
private def box27686_30_gram660_left : Option (Grid 12) := box27686_30_gram660_leftRows.map Grid.ofRows
private theorem box27686_30_gram660_left_eq : splitChild? row27686Orientation.signs box27686_30_gram660_run0 0 0 1 7 (-74548906098962) false = box27686_30_gram660_left := by decide +kernel

private def box27686_30_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram660_run0 0 0 1 7 (-74548906098962) true).map Grid.toRows)
private def box27686_30_gram660_right : Option (Grid 12) := box27686_30_gram660_rightRows.map Grid.ofRows
private theorem box27686_30_gram660_right_eq : splitChild? row27686Orientation.signs box27686_30_gram660_run0 0 0 1 7 (-74548906098962) true = box27686_30_gram660_right := by decide +kernel

private def box27686_30_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram660_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_30_gram661_run0 : Option (Grid 12) := box27686_30_gram661_run0Rows.map Grid.ofRows
private theorem box27686_30_gram661_run0_eq : (box27686_30_gram660_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_30_gram661_run0 := by decide +kernel

private theorem box27686_30_gram661_run : box27686_30_gram660_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_30_gram661_run0 :=
  box27686_30_gram661_run0_eq

def box27686_30_gram661 : Tree 12 := .close 1 0x3174
private theorem box27686_30_gram661_checked : box27686_30_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram660_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram661_run (by decide +kernel)

private def box27686_30_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram660_right.bind (run row27686Orientation.signs 32 0x52969265957492a35273a9539543956296525471974196503210917475a392a352a390a3a9739573a2732173a0735073a95397439543607276325471a371537143717341973170313210))).map Grid.toRows)
private def box27686_30_gram662_run0 : Option (Grid 12) := box27686_30_gram662_run0Rows.map Grid.ofRows
private theorem box27686_30_gram662_run0_eq : (box27686_30_gram660_right.bind (run row27686Orientation.signs 32 0x52969265957492a35273a9539543956296525471974196503210917475a392a352a390a3a9739573a2732173a0735073a95397439543607276325471a371537143717341973170313210)) = box27686_30_gram662_run0 := by decide +kernel

private def box27686_30_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram662_run0.bind (run row27686Orientation.signs 5 0x52969265957492a35273))).map Grid.toRows)
private def box27686_30_gram662_run32 : Option (Grid 12) := box27686_30_gram662_run32Rows.map Grid.ofRows
private theorem box27686_30_gram662_run32_eq : (box27686_30_gram662_run0.bind (run row27686Orientation.signs 5 0x52969265957492a35273)) = box27686_30_gram662_run32 := by decide +kernel

private theorem box27686_30_gram662_run : box27686_30_gram660_right.bind (run row27686Orientation.signs 37 0x52969265957492a35273a9539543956296525471974196503210917475a392a352a390a3a9739573a2732173a0735073a95397439543607276325471a371537143717341973170313210) = box27686_30_gram662_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52969265957492a35273a9539543956296525471974196503210917475a392a352a390a3a9739573a2732173a0735073a95397439543607276325471a371537143717341973170313210 box27686_30_gram662_run0_eq (box27686_30_gram662_run32_eq)

def box27686_30_gram662 : Tree 12 := .close 37 0x52969265957492a35273a9539543956296525471974196503210917475a392a352a390a3a9739573a2732173a0735073a95397439543607276325471a371537143717341973170313210
private theorem box27686_30_gram662_checked : box27686_30_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram660_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram662_run (by decide +kernel)

def box27686_30_gram660 : Tree 12 := .split 7 0x6352213032105273217332102173 1 7 (-74548906098962) box27686_30_gram661 box27686_30_gram662
private theorem box27686_30_gram660_checked : box27686_30_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram659_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram660_run box27686_30_gram660_left_eq box27686_30_gram660_right_eq box27686_30_gram661_checked box27686_30_gram662_checked

private def box27686_30_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram659_right.bind (run row27686Orientation.signs 4 0x2173213032102173))).map Grid.toRows)
private def box27686_30_gram663_run0 : Option (Grid 12) := box27686_30_gram663_run0Rows.map Grid.ofRows
private theorem box27686_30_gram663_run0_eq : (box27686_30_gram659_right.bind (run row27686Orientation.signs 4 0x2173213032102173)) = box27686_30_gram663_run0 := by decide +kernel

private theorem box27686_30_gram663_run : box27686_30_gram659_right.bind (run row27686Orientation.signs 4 0x2173213032102173) = box27686_30_gram663_run0 :=
  box27686_30_gram663_run0_eq

private def box27686_30_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram663_run0 0 0 1 7 (-74548906098962) false).map Grid.toRows)
private def box27686_30_gram663_left : Option (Grid 12) := box27686_30_gram663_leftRows.map Grid.ofRows
private theorem box27686_30_gram663_left_eq : splitChild? row27686Orientation.signs box27686_30_gram663_run0 0 0 1 7 (-74548906098962) false = box27686_30_gram663_left := by decide +kernel

private def box27686_30_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram663_run0 0 0 1 7 (-74548906098962) true).map Grid.toRows)
private def box27686_30_gram663_right : Option (Grid 12) := box27686_30_gram663_rightRows.map Grid.ofRows
private theorem box27686_30_gram663_right_eq : splitChild? row27686Orientation.signs box27686_30_gram663_run0 0 0 1 7 (-74548906098962) true = box27686_30_gram663_right := by decide +kernel

private def box27686_30_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram663_left.bind (run row27686Orientation.signs 32 0x321021736321213032102173763297419731914021309610321061a52173a6539043635260528471503140312130321064a587a3849352732173a073a9539143a37153714371703121303210))).map Grid.toRows)
private def box27686_30_gram664_run0 : Option (Grid 12) := box27686_30_gram664_run0Rows.map Grid.ofRows
private theorem box27686_30_gram664_run0_eq : (box27686_30_gram663_left.bind (run row27686Orientation.signs 32 0x321021736321213032102173763297419731914021309610321061a52173a6539043635260528471503140312130321064a587a3849352732173a073a9539143a37153714371703121303210)) = box27686_30_gram664_run0 := by decide +kernel

private def box27686_30_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram664_run0.bind (run row27686Orientation.signs 6 0x321021736321213032102173))).map Grid.toRows)
private def box27686_30_gram664_run32 : Option (Grid 12) := box27686_30_gram664_run32Rows.map Grid.ofRows
private theorem box27686_30_gram664_run32_eq : (box27686_30_gram664_run0.bind (run row27686Orientation.signs 6 0x321021736321213032102173)) = box27686_30_gram664_run32 := by decide +kernel

private theorem box27686_30_gram664_run : box27686_30_gram663_left.bind (run row27686Orientation.signs 38 0x321021736321213032102173763297419731914021309610321061a52173a6539043635260528471503140312130321064a587a3849352732173a073a9539143a37153714371703121303210) = box27686_30_gram664_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x321021736321213032102173763297419731914021309610321061a52173a6539043635260528471503140312130321064a587a3849352732173a073a9539143a37153714371703121303210 box27686_30_gram664_run0_eq (box27686_30_gram664_run32_eq)

private def box27686_30_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram664_run32 0 0 1 10 (127874615533069) false).map Grid.toRows)
private def box27686_30_gram664_left : Option (Grid 12) := box27686_30_gram664_leftRows.map Grid.ofRows
private theorem box27686_30_gram664_left_eq : splitChild? row27686Orientation.signs box27686_30_gram664_run32 0 0 1 10 (127874615533069) false = box27686_30_gram664_left := by decide +kernel

private def box27686_30_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram664_run32 0 0 1 10 (127874615533069) true).map Grid.toRows)
private def box27686_30_gram664_right : Option (Grid 12) := box27686_30_gram664_rightRows.map Grid.ofRows
private theorem box27686_30_gram664_right_eq : splitChild? row27686Orientation.signs box27686_30_gram664_run32 0 0 1 10 (127874615533069) true = box27686_30_gram664_right := by decide +kernel

private def box27686_30_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram664_left.bind (run row27686Orientation.signs 19 0x984084939840a6758493763263525041a940984080a3527354715371a041807387a175a1a471))).map Grid.toRows)
private def box27686_30_gram665_run0 : Option (Grid 12) := box27686_30_gram665_run0Rows.map Grid.ofRows
private theorem box27686_30_gram665_run0_eq : (box27686_30_gram664_left.bind (run row27686Orientation.signs 19 0x984084939840a6758493763263525041a940984080a3527354715371a041807387a175a1a471)) = box27686_30_gram665_run0 := by decide +kernel

private theorem box27686_30_gram665_run : box27686_30_gram664_left.bind (run row27686Orientation.signs 19 0x984084939840a6758493763263525041a940984080a3527354715371a041807387a175a1a471) = box27686_30_gram665_run0 :=
  box27686_30_gram665_run0_eq

private def box27686_30_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram665_run0 0 0 3 7 (-30719382019476) false).map Grid.toRows)
private def box27686_30_gram665_left : Option (Grid 12) := box27686_30_gram665_leftRows.map Grid.ofRows
private theorem box27686_30_gram665_left_eq : splitChild? row27686Orientation.signs box27686_30_gram665_run0 0 0 3 7 (-30719382019476) false = box27686_30_gram665_left := by decide +kernel

private def box27686_30_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram665_run0 0 0 3 7 (-30719382019476) true).map Grid.toRows)
private def box27686_30_gram665_right : Option (Grid 12) := box27686_30_gram665_rightRows.map Grid.ofRows
private theorem box27686_30_gram665_right_eq : splitChild? row27686Orientation.signs box27686_30_gram665_run0 0 0 3 7 (-30719382019476) true = box27686_30_gram665_right := by decide +kernel

private def box27686_30_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram665_left.bind (run row27686Orientation.signs 32 0x945395629652926121309610321096b898b6529696a586a561a592a3a69398738573a27352732173a953a653954390439562965263526052537197414031a94091402130321086b95296957487a396a375a392a3a27352732173a0735073a6539543914390436352a3715371437197317031))).map Grid.toRows)
private def box27686_30_gram666_run0 : Option (Grid 12) := box27686_30_gram666_run0Rows.map Grid.ofRows
private theorem box27686_30_gram666_run0_eq : (box27686_30_gram665_left.bind (run row27686Orientation.signs 32 0x945395629652926121309610321096b898b6529696a586a561a592a3a69398738573a27352732173a953a653954390439562965263526052537197414031a94091402130321086b95296957487a396a375a392a3a27352732173a0735073a6539543914390436352a3715371437197317031)) = box27686_30_gram666_run0 := by decide +kernel

private def box27686_30_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram666_run0.bind (run row27686Orientation.signs 25 0x945395629652926121309610321096b898b6529696a586a561a592a3a69398738573a27352732173a953a653954390439562))).map Grid.toRows)
private def box27686_30_gram666_run32 : Option (Grid 12) := box27686_30_gram666_run32Rows.map Grid.ofRows
private theorem box27686_30_gram666_run32_eq : (box27686_30_gram666_run0.bind (run row27686Orientation.signs 25 0x945395629652926121309610321096b898b6529696a586a561a592a3a69398738573a27352732173a953a653954390439562)) = box27686_30_gram666_run32 := by decide +kernel

private theorem box27686_30_gram666_run : box27686_30_gram665_left.bind (run row27686Orientation.signs 57 0x945395629652926121309610321096b898b6529696a586a561a592a3a69398738573a27352732173a953a653954390439562965263526052537197414031a94091402130321086b95296957487a396a375a392a3a27352732173a0735073a6539543914390436352a3715371437197317031) = box27686_30_gram666_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x945395629652926121309610321096b898b6529696a586a561a592a3a69398738573a27352732173a953a653954390439562965263526052537197414031a94091402130321086b95296957487a396a375a392a3a27352732173a0735073a6539543914390436352a3715371437197317031 box27686_30_gram666_run0_eq (box27686_30_gram666_run32_eq)

def box27686_30_gram666 : Tree 12 := .close 57 0x945395629652926121309610321096b898b6529696a586a561a592a3a69398738573a27352732173a953a653954390439562965263526052537197414031a94091402130321086b95296957487a396a375a392a3a27352732173a0735073a6539543914390436352a3715371437197317031
private theorem box27686_30_gram666_checked : box27686_30_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram665_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram666_run (by decide +kernel)

private def box27686_30_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram665_right.bind (run row27686Orientation.signs 32 0xa165617476a3a69364939683a9536492956296526352763264a1423186212130321086b996b898b6529661a592a3a693a273827352739652635286212130321086b961a5957496a392a39873a2738273527381732173a6539543635254715371a94098402130321042a7a67587a375a3a27352732173a0738073a37163717031))).map Grid.toRows)
private def box27686_30_gram667_run0 : Option (Grid 12) := box27686_30_gram667_run0Rows.map Grid.ofRows
private theorem box27686_30_gram667_run0_eq : (box27686_30_gram665_right.bind (run row27686Orientation.signs 32 0xa165617476a3a69364939683a9536492956296526352763264a1423186212130321086b996b898b6529661a592a3a693a273827352739652635286212130321086b961a5957496a392a39873a2738273527381732173a6539543635254715371a94098402130321042a7a67587a375a3a27352732173a0738073a37163717031)) = box27686_30_gram667_run0 := by decide +kernel

private def box27686_30_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram667_run0.bind (run row27686Orientation.signs 32 0xa165617476a3a69364939683a9536492956296526352763264a1423186212130321086b996b898b6529661a592a3a693a2738273527396526352862121303210))).map Grid.toRows)
private def box27686_30_gram667_run32 : Option (Grid 12) := box27686_30_gram667_run32Rows.map Grid.ofRows
private theorem box27686_30_gram667_run32_eq : (box27686_30_gram667_run0.bind (run row27686Orientation.signs 32 0xa165617476a3a69364939683a9536492956296526352763264a1423186212130321086b996b898b6529661a592a3a693a2738273527396526352862121303210)) = box27686_30_gram667_run32 := by decide +kernel

private theorem box27686_30_gram667_run : box27686_30_gram665_right.bind (run row27686Orientation.signs 64 0xa165617476a3a69364939683a9536492956296526352763264a1423186212130321086b996b898b6529661a592a3a693a273827352739652635286212130321086b961a5957496a392a39873a2738273527381732173a6539543635254715371a94098402130321042a7a67587a375a3a27352732173a0738073a37163717031) = box27686_30_gram667_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xa165617476a3a69364939683a9536492956296526352763264a1423186212130321086b996b898b6529661a592a3a693a273827352739652635286212130321086b961a5957496a392a39873a2738273527381732173a6539543635254715371a94098402130321042a7a67587a375a3a27352732173a0738073a37163717031 box27686_30_gram667_run0_eq (box27686_30_gram667_run32_eq)

def box27686_30_gram667 : Tree 12 := .close 64 0xa165617476a3a69364939683a9536492956296526352763264a1423186212130321086b996b898b6529661a592a3a693a273827352739652635286212130321086b961a5957496a392a39873a2738273527381732173a6539543635254715371a94098402130321042a7a67587a375a3a27352732173a0738073a37163717031
private theorem box27686_30_gram667_checked : box27686_30_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram665_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram667_run (by decide +kernel)

def box27686_30_gram665 : Tree 12 := .split 19 0x984084939840a6758493763263525041a940984080a3527354715371a041807387a175a1a471 3 7 (-30719382019476) box27686_30_gram666 box27686_30_gram667
private theorem box27686_30_gram665_checked : box27686_30_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram664_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram665_run box27686_30_gram665_left_eq box27686_30_gram665_right_eq box27686_30_gram666_checked box27686_30_gram667_checked

private def box27686_30_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram664_right.bind (run row27686Orientation.signs 22 0x9265957492a3a9539753956296525296957496a392a395436352a940a675a273527375a154a1a471a371a031))).map Grid.toRows)
private def box27686_30_gram668_run0 : Option (Grid 12) := box27686_30_gram668_run0Rows.map Grid.ofRows
private theorem box27686_30_gram668_run0_eq : (box27686_30_gram664_right.bind (run row27686Orientation.signs 22 0x9265957492a3a9539753956296525296957496a392a395436352a940a675a273527375a154a1a471a371a031)) = box27686_30_gram668_run0 := by decide +kernel

private theorem box27686_30_gram668_run : box27686_30_gram664_right.bind (run row27686Orientation.signs 22 0x9265957492a3a9539753956296525296957496a392a395436352a940a675a273527375a154a1a471a371a031) = box27686_30_gram668_run0 :=
  box27686_30_gram668_run0_eq

def box27686_30_gram668 : Tree 12 := .close 22 0x9265957492a3a9539753956296525296957496a392a395436352a940a675a273527375a154a1a471a371a031
private theorem box27686_30_gram668_checked : box27686_30_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram668_run (by decide +kernel)

def box27686_30_gram664 : Tree 12 := .split 38 0x321021736321213032102173763297419731914021309610321061a52173a6539043635260528471503140312130321064a587a3849352732173a073a9539143a37153714371703121303210 1 10 (127874615533069) box27686_30_gram665 box27686_30_gram668
private theorem box27686_30_gram664_checked : box27686_30_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram664_run box27686_30_gram664_left_eq box27686_30_gram664_right_eq box27686_30_gram665_checked box27686_30_gram668_checked

private def box27686_30_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram663_right.bind (run row27686Orientation.signs 32 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a653954395629652635254715371a621a94098402130321061a5957496a375a392a390a38493a27352732173a65363526321a940984021309610321061a5a67590a380a38493527321739853a6539543635260528571847154715371a0314031a94021303210a97487a375a3849352732173a07380735073703287a1a471a371537143719731703121303210))).map Grid.toRows)
private def box27686_30_gram669_run0 : Option (Grid 12) := box27686_30_gram669_run0Rows.map Grid.ofRows
private theorem box27686_30_gram669_run0_eq : (box27686_30_gram663_right.bind (run row27686Orientation.signs 32 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a653954395629652635254715371a621a94098402130321061a5957496a375a392a390a38493a27352732173a65363526321a940984021309610321061a5a67590a380a38493527321739853a6539543635260528571847154715371a0314031a94021303210a97487a375a3849352732173a07380735073703287a1a471a371537143719731703121303210)) = box27686_30_gram669_run0 := by decide +kernel

private def box27686_30_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram669_run0.bind (run row27686Orientation.signs 32 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a653954395629652635254715371a621a94098402130321061a5957496a375a392a390a38493a27352732173a65363526321a940984021309610321061a5a67590a380a38493527321739853))).map Grid.toRows)
private def box27686_30_gram669_run32 : Option (Grid 12) := box27686_30_gram669_run32Rows.map Grid.ofRows
private theorem box27686_30_gram669_run32_eq : (box27686_30_gram669_run0.bind (run row27686Orientation.signs 32 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a653954395629652635254715371a621a94098402130321061a5957496a375a392a390a38493a27352732173a65363526321a940984021309610321061a5a67590a380a38493527321739853)) = box27686_30_gram669_run32 := by decide +kernel

private def box27686_30_gram669_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram669_run32.bind (run row27686Orientation.signs 32 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a65395439562965263525471))).map Grid.toRows)
private def box27686_30_gram669_run64 : Option (Grid 12) := box27686_30_gram669_run64Rows.map Grid.ofRows
private theorem box27686_30_gram669_run64_eq : (box27686_30_gram669_run32.bind (run row27686Orientation.signs 32 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a65395439562965263525471)) = box27686_30_gram669_run64 := by decide +kernel

private def box27686_30_gram669_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram669_run64.bind (run row27686Orientation.signs 32 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3))).map Grid.toRows)
private def box27686_30_gram669_run96 : Option (Grid 12) := box27686_30_gram669_run96Rows.map Grid.ofRows
private theorem box27686_30_gram669_run96_eq : (box27686_30_gram669_run64.bind (run row27686Orientation.signs 32 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3)) = box27686_30_gram669_run96 := by decide +kernel

private def box27686_30_gram669_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram669_run96.bind (run row27686Orientation.signs 9 0x52969265957492a3a95397539562965296b8))).map Grid.toRows)
private def box27686_30_gram669_run128 : Option (Grid 12) := box27686_30_gram669_run128Rows.map Grid.ofRows
private theorem box27686_30_gram669_run128_eq : (box27686_30_gram669_run96.bind (run row27686Orientation.signs 9 0x52969265957492a3a95397539562965296b8)) = box27686_30_gram669_run128 := by decide +kernel

private theorem box27686_30_gram669_run : box27686_30_gram663_right.bind (run row27686Orientation.signs 137 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a653954395629652635254715371a621a94098402130321061a5957496a375a392a390a38493a27352732173a65363526321a940984021309610321061a5a67590a380a38493527321739853a6539543635260528571847154715371a0314031a94021303210a97487a375a3849352732173a07380735073703287a1a471a371537143719731703121303210) = box27686_30_gram669_run128 :=
  run_from_eq row27686Orientation.signs 32 105 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a653954395629652635254715371a621a94098402130321061a5957496a375a392a390a38493a27352732173a65363526321a940984021309610321061a5a67590a380a38493527321739853a6539543635260528571847154715371a0314031a94021303210a97487a375a3849352732173a07380735073703287a1a471a371537143719731703121303210 box27686_30_gram669_run0_eq (run_from_eq row27686Orientation.signs 32 73 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a653954395629652635254715371a621a94098402130321061a5957496a375a392a390a38493a27352732173a65363526321a940984021309610321061a5a67590a380a38493527321739853 box27686_30_gram669_run32_eq (run_from_eq row27686Orientation.signs 32 41 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a65395439562965263525471 box27686_30_gram669_run64_eq (run_from_eq row27686Orientation.signs 32 9 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3 box27686_30_gram669_run96_eq (box27686_30_gram669_run128_eq))))

def box27686_30_gram669 : Tree 12 := .close 137 0x52969265957492a3a95397539562965296b898b692a35273a95395629652862198402130321086b998b661a592a38493a273827352732173a953a653956296526352a62186212130321086b998b661a592a3a273827352732173a953a653954395629652635254715371a621862198402130321086b961a575a392a38493a273827352732173a653954395629652635254715371a621a94098402130321061a5957496a375a392a390a38493a27352732173a65363526321a940984021309610321061a5a67590a380a38493527321739853a6539543635260528571847154715371a0314031a94021303210a97487a375a3849352732173a07380735073703287a1a471a371537143719731703121303210
private theorem box27686_30_gram669_checked : box27686_30_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram663_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram669_run (by decide +kernel)

def box27686_30_gram663 : Tree 12 := .split 4 0x2173213032102173 1 7 (-74548906098962) box27686_30_gram664 box27686_30_gram669
private theorem box27686_30_gram663_checked : box27686_30_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram659_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram663_run box27686_30_gram663_left_eq box27686_30_gram663_right_eq box27686_30_gram664_checked box27686_30_gram669_checked

def box27686_30_gram659 : Tree 12 := .split 8 0x6320605250419574527375a154a1a471 3 7 (-36320923747993) box27686_30_gram660 box27686_30_gram663
private theorem box27686_30_gram659_checked : box27686_30_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram658_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram659_run box27686_30_gram659_left_eq box27686_30_gram659_right_eq box27686_30_gram660_checked box27686_30_gram663_checked

private def box27686_30_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram658_right.bind (run row27686Orientation.signs 32 0x9453956296525471529692a3a2735273a9539562965275a192a032a09650a9409610957475a390a350a3a2735273a173a0735073954391436152605275a173a1a4715471a3715371437197419731a0317031a94091403210957475a371a390a3a9835273a1732173a073507375a154a173a1a471a371a931a0313210))).map Grid.toRows)
private def box27686_30_gram670_run0 : Option (Grid 12) := box27686_30_gram670_run0Rows.map Grid.ofRows
private theorem box27686_30_gram670_run0_eq : (box27686_30_gram658_right.bind (run row27686Orientation.signs 32 0x9453956296525471529692a3a2735273a9539562965275a192a032a09650a9409610957475a390a350a3a2735273a173a0735073954391436152605275a173a1a4715471a3715371437197419731a0317031a94091403210957475a371a390a3a9835273a1732173a073507375a154a173a1a471a371a931a0313210)) = box27686_30_gram670_run0 := by decide +kernel

private def box27686_30_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram670_run0.bind (run row27686Orientation.signs 30 0x9453956296525471529692a3a2735273a9539562965275a192a032a09650a9409610957475a390a350a3a2735273a173a07350739543914361526052))).map Grid.toRows)
private def box27686_30_gram670_run32 : Option (Grid 12) := box27686_30_gram670_run32Rows.map Grid.ofRows
private theorem box27686_30_gram670_run32_eq : (box27686_30_gram670_run0.bind (run row27686Orientation.signs 30 0x9453956296525471529692a3a2735273a9539562965275a192a032a09650a9409610957475a390a350a3a2735273a173a07350739543914361526052)) = box27686_30_gram670_run32 := by decide +kernel

private theorem box27686_30_gram670_run : box27686_30_gram658_right.bind (run row27686Orientation.signs 62 0x9453956296525471529692a3a2735273a9539562965275a192a032a09650a9409610957475a390a350a3a2735273a173a0735073954391436152605275a173a1a4715471a3715371437197419731a0317031a94091403210957475a371a390a3a9835273a1732173a073507375a154a173a1a471a371a931a0313210) = box27686_30_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x9453956296525471529692a3a2735273a9539562965275a192a032a09650a9409610957475a390a350a3a2735273a173a0735073954391436152605275a173a1a4715471a3715371437197419731a0317031a94091403210957475a371a390a3a9835273a1732173a073507375a154a173a1a471a371a931a0313210 box27686_30_gram670_run0_eq (box27686_30_gram670_run32_eq)

def box27686_30_gram670 : Tree 12 := .close 62 0x9453956296525471529692a3a2735273a9539562965275a192a032a09650a9409610957475a390a350a3a2735273a173a0735073954391436152605275a173a1a4715471a3715371437197419731a0317031a94091403210957475a371a390a3a9835273a1732173a073507375a154a173a1a471a371a931a0313210
private theorem box27686_30_gram670_checked : box27686_30_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram658_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram670_run (by decide +kernel)

def box27686_30_gram658 : Tree 12 := .split 21 0x53712130321075a321735371213032102173403121303210a1732173914375a1a3714371703121303210 1 10 (136053975241352) box27686_30_gram659 box27686_30_gram670
private theorem box27686_30_gram658_checked : box27686_30_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram657_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram658_run box27686_30_gram658_left_eq box27686_30_gram658_right_eq box27686_30_gram659_checked box27686_30_gram670_checked

private def box27686_30_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram657_right.bind (run row27686Orientation.signs 17 0x20717031213032102173703232717321213071203210217370323271703121303210))).map Grid.toRows)
private def box27686_30_gram671_run0 : Option (Grid 12) := box27686_30_gram671_run0Rows.map Grid.ofRows
private theorem box27686_30_gram671_run0_eq : (box27686_30_gram657_right.bind (run row27686Orientation.signs 17 0x20717031213032102173703232717321213071203210217370323271703121303210)) = box27686_30_gram671_run0 := by decide +kernel

private theorem box27686_30_gram671_run : box27686_30_gram657_right.bind (run row27686Orientation.signs 17 0x20717031213032102173703232717321213071203210217370323271703121303210) = box27686_30_gram671_run0 :=
  box27686_30_gram671_run0_eq

def box27686_30_gram671 : Tree 12 := .close 17 0x20717031213032102173703232717321213071203210217370323271703121303210
private theorem box27686_30_gram671_checked : box27686_30_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram657_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram671_run (by decide +kernel)

def box27686_30_gram657 : Tree 12 := .split 19 0x21732130321021732130321021732130321021733210217321303270923043a7703270313270 1 7 (-65519636153797) box27686_30_gram658 box27686_30_gram671
private theorem box27686_30_gram657_checked : box27686_30_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram657_run box27686_30_gram657_left_eq box27686_30_gram657_right_eq box27686_30_gram658_checked box27686_30_gram671_checked

def box27686_30_gram655 : Tree 12 := .split 2 0xa471a371 3 7 (-47524007205028) box27686_30_gram656 box27686_30_gram657
theorem box27686_30_gram655_checked : box27686_30_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram603_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram655_run box27686_30_gram655_left_eq box27686_30_gram655_right_eq box27686_30_gram656_checked box27686_30_gram657_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
