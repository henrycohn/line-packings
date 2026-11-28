module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram521_right.bind (run row27686Orientation.signs 4 0x7032a471a3717031))).map Grid.toRows)
private def box27686_26_gram553_run0 : Option (Grid 12) := box27686_26_gram553_run0Rows.map Grid.ofRows
private theorem box27686_26_gram553_run0_eq : (box27686_26_gram521_right.bind (run row27686Orientation.signs 4 0x7032a471a3717031)) = box27686_26_gram553_run0 := by decide +kernel

private theorem box27686_26_gram553_run : box27686_26_gram521_right.bind (run row27686Orientation.signs 4 0x7032a471a3717031) = box27686_26_gram553_run0 :=
  box27686_26_gram553_run0_eq

private def box27686_26_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram553_run0 0 0 3 7 (-50643487233730) false).map Grid.toRows)
private def box27686_26_gram553_left : Option (Grid 12) := box27686_26_gram553_leftRows.map Grid.ofRows
private theorem box27686_26_gram553_left_eq : splitChild? row27686Orientation.signs box27686_26_gram553_run0 0 0 3 7 (-50643487233730) false = box27686_26_gram553_left := by decide +kernel

private def box27686_26_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram553_run0 0 0 3 7 (-50643487233730) true).map Grid.toRows)
private def box27686_26_gram553_right : Option (Grid 12) := box27686_26_gram553_rightRows.map Grid.ofRows
private theorem box27686_26_gram553_right_eq : splitChild? row27686Orientation.signs box27686_26_gram553_run0 0 0 3 7 (-50643487233730) true = box27686_26_gram553_right := by decide +kernel

private def box27686_26_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram553_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_26_gram554_run0 : Option (Grid 12) := box27686_26_gram554_run0Rows.map Grid.ofRows
private theorem box27686_26_gram554_run0_eq : (box27686_26_gram553_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_26_gram554_run0 := by decide +kernel

private theorem box27686_26_gram554_run : box27686_26_gram553_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_26_gram554_run0 :=
  box27686_26_gram554_run0_eq

def box27686_26_gram554 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_26_gram554_checked : box27686_26_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram553_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram554_run (by decide +kernel)

private def box27686_26_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram553_right.bind (run row27686Orientation.signs 32 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a32173713253712130321075a32173321021735371213032102173923021303210957475a354a1213043a7217397313270))).map Grid.toRows)
private def box27686_26_gram555_run0 : Option (Grid 12) := box27686_26_gram555_run0Rows.map Grid.ofRows
private theorem box27686_26_gram555_run0_eq : (box27686_26_gram553_right.bind (run row27686Orientation.signs 32 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a32173713253712130321075a32173321021735371213032102173923021303210957475a354a1213043a7217397313270)) = box27686_26_gram555_run0 := by decide +kernel

private def box27686_26_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram555_run0.bind (run row27686Orientation.signs 8 0x75a3a17321737132a371537121303210))).map Grid.toRows)
private def box27686_26_gram555_run32 : Option (Grid 12) := box27686_26_gram555_run32Rows.map Grid.ofRows
private theorem box27686_26_gram555_run32_eq : (box27686_26_gram555_run0.bind (run row27686Orientation.signs 8 0x75a3a17321737132a371537121303210)) = box27686_26_gram555_run32 := by decide +kernel

private theorem box27686_26_gram555_run : box27686_26_gram553_right.bind (run row27686Orientation.signs 40 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a32173713253712130321075a32173321021735371213032102173923021303210957475a354a1213043a7217397313270) = box27686_26_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a32173713253712130321075a32173321021735371213032102173923021303210957475a354a1213043a7217397313270 box27686_26_gram555_run0_eq (box27686_26_gram555_run32_eq)

private def box27686_26_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram555_run32 0 0 1 10 (135849844360513) false).map Grid.toRows)
private def box27686_26_gram555_left : Option (Grid 12) := box27686_26_gram555_leftRows.map Grid.ofRows
private theorem box27686_26_gram555_left_eq : splitChild? row27686Orientation.signs box27686_26_gram555_run32 0 0 1 10 (135849844360513) false = box27686_26_gram555_left := by decide +kernel

private def box27686_26_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram555_run32 0 0 1 10 (135849844360513) true).map Grid.toRows)
private def box27686_26_gram555_right : Option (Grid 12) := box27686_26_gram555_rightRows.map Grid.ofRows
private theorem box27686_26_gram555_right_eq : splitChild? row27686Orientation.signs box27686_26_gram555_run32 0 0 1 10 (135849844360513) true = box27686_26_gram555_right := by decide +kernel

private def box27686_26_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram555_left.bind (run row27686Orientation.signs 6 0x213063203210217321303210))).map Grid.toRows)
private def box27686_26_gram556_run0 : Option (Grid 12) := box27686_26_gram556_run0Rows.map Grid.ofRows
private theorem box27686_26_gram556_run0_eq : (box27686_26_gram555_left.bind (run row27686Orientation.signs 6 0x213063203210217321303210)) = box27686_26_gram556_run0 := by decide +kernel

private theorem box27686_26_gram556_run : box27686_26_gram555_left.bind (run row27686Orientation.signs 6 0x213063203210217321303210) = box27686_26_gram556_run0 :=
  box27686_26_gram556_run0_eq

private def box27686_26_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram556_run0 0 0 1 7 (-65839596202971) false).map Grid.toRows)
private def box27686_26_gram556_left : Option (Grid 12) := box27686_26_gram556_leftRows.map Grid.ofRows
private theorem box27686_26_gram556_left_eq : splitChild? row27686Orientation.signs box27686_26_gram556_run0 0 0 1 7 (-65839596202971) false = box27686_26_gram556_left := by decide +kernel

private def box27686_26_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram556_run0 0 0 1 7 (-65839596202971) true).map Grid.toRows)
private def box27686_26_gram556_right : Option (Grid 12) := box27686_26_gram556_rightRows.map Grid.ofRows
private theorem box27686_26_gram556_right_eq : splitChild? row27686Orientation.signs box27686_26_gram556_run0 0 0 1 7 (-65839596202971) true = box27686_26_gram556_right := by decide +kernel

private def box27686_26_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram556_left.bind (run row27686Orientation.signs 5 0x91404031914353714371))).map Grid.toRows)
private def box27686_26_gram557_run0 : Option (Grid 12) := box27686_26_gram557_run0Rows.map Grid.ofRows
private theorem box27686_26_gram557_run0_eq : (box27686_26_gram556_left.bind (run row27686Orientation.signs 5 0x91404031914353714371)) = box27686_26_gram557_run0 := by decide +kernel

private theorem box27686_26_gram557_run : box27686_26_gram556_left.bind (run row27686Orientation.signs 5 0x91404031914353714371) = box27686_26_gram557_run0 :=
  box27686_26_gram557_run0_eq

private def box27686_26_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram557_run0 0 0 3 7 (-36856578109975) false).map Grid.toRows)
private def box27686_26_gram557_left : Option (Grid 12) := box27686_26_gram557_leftRows.map Grid.ofRows
private theorem box27686_26_gram557_left_eq : splitChild? row27686Orientation.signs box27686_26_gram557_run0 0 0 3 7 (-36856578109975) false = box27686_26_gram557_left := by decide +kernel

private def box27686_26_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram557_run0 0 0 3 7 (-36856578109975) true).map Grid.toRows)
private def box27686_26_gram557_right : Option (Grid 12) := box27686_26_gram557_rightRows.map Grid.ofRows
private theorem box27686_26_gram557_right_eq : splitChild? row27686Orientation.signs box27686_26_gram557_run0 0 0 3 7 (-36856578109975) true = box27686_26_gram557_right := by decide +kernel

private def box27686_26_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram557_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_26_gram558_run0 : Option (Grid 12) := box27686_26_gram558_run0Rows.map Grid.ofRows
private theorem box27686_26_gram558_run0_eq : (box27686_26_gram557_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_26_gram558_run0 := by decide +kernel

private theorem box27686_26_gram558_run : box27686_26_gram557_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_26_gram558_run0 :=
  box27686_26_gram558_run0_eq

def box27686_26_gram558 : Tree 12 := .close 1 0x3174
private theorem box27686_26_gram558_checked : box27686_26_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram558_run (by decide +kernel)

private def box27686_26_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram557_right.bind (run row27686Orientation.signs 15 0x217321303210765363525273217353712130321075a32173a073a3717031))).map Grid.toRows)
private def box27686_26_gram559_run0 : Option (Grid 12) := box27686_26_gram559_run0Rows.map Grid.ofRows
private theorem box27686_26_gram559_run0_eq : (box27686_26_gram557_right.bind (run row27686Orientation.signs 15 0x217321303210765363525273217353712130321075a32173a073a3717031)) = box27686_26_gram559_run0 := by decide +kernel

private theorem box27686_26_gram559_run : box27686_26_gram557_right.bind (run row27686Orientation.signs 15 0x217321303210765363525273217353712130321075a32173a073a3717031) = box27686_26_gram559_run0 :=
  box27686_26_gram559_run0_eq

private def box27686_26_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram559_run0 0 0 1 10 (127039312176365) false).map Grid.toRows)
private def box27686_26_gram559_left : Option (Grid 12) := box27686_26_gram559_leftRows.map Grid.ofRows
private theorem box27686_26_gram559_left_eq : splitChild? row27686Orientation.signs box27686_26_gram559_run0 0 0 1 10 (127039312176365) false = box27686_26_gram559_left := by decide +kernel

private def box27686_26_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram559_run0 0 0 1 10 (127039312176365) true).map Grid.toRows)
private def box27686_26_gram559_right : Option (Grid 12) := box27686_26_gram559_rightRows.map Grid.ofRows
private theorem box27686_26_gram559_right_eq : splitChild? row27686Orientation.signs box27686_26_gram559_run0 0 0 1 10 (127039312176365) true = box27686_26_gram559_right := by decide +kernel

private def box27686_26_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram559_left.bind (run row27686Orientation.signs 21 0x9610607276216321615276325273635270325371a94021303210a9745273217375a1a471a03121303210))).map Grid.toRows)
private def box27686_26_gram560_run0 : Option (Grid 12) := box27686_26_gram560_run0Rows.map Grid.ofRows
private theorem box27686_26_gram560_run0_eq : (box27686_26_gram559_left.bind (run row27686Orientation.signs 21 0x9610607276216321615276325273635270325371a94021303210a9745273217375a1a471a03121303210)) = box27686_26_gram560_run0 := by decide +kernel

private theorem box27686_26_gram560_run : box27686_26_gram559_left.bind (run row27686Orientation.signs 21 0x9610607276216321615276325273635270325371a94021303210a9745273217375a1a471a03121303210) = box27686_26_gram560_run0 :=
  box27686_26_gram560_run0_eq

private def box27686_26_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram560_run0 0 0 1 7 (-73055351844164) false).map Grid.toRows)
private def box27686_26_gram560_left : Option (Grid 12) := box27686_26_gram560_leftRows.map Grid.ofRows
private theorem box27686_26_gram560_left_eq : splitChild? row27686Orientation.signs box27686_26_gram560_run0 0 0 1 7 (-73055351844164) false = box27686_26_gram560_left := by decide +kernel

private def box27686_26_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram560_run0 0 0 1 7 (-73055351844164) true).map Grid.toRows)
private def box27686_26_gram560_right : Option (Grid 12) := box27686_26_gram560_rightRows.map Grid.ofRows
private theorem box27686_26_gram560_right_eq : splitChild? row27686Orientation.signs box27686_26_gram560_run0 0 0 1 7 (-73055351844164) true = box27686_26_gram560_right := by decide +kernel

private def box27686_26_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram560_left.bind (run row27686Orientation.signs 23 0x6054649396526352605264a15021529664a5957492a39673a273a653954363525471a37153714371974197317621))).map Grid.toRows)
private def box27686_26_gram561_run0 : Option (Grid 12) := box27686_26_gram561_run0Rows.map Grid.ofRows
private theorem box27686_26_gram561_run0_eq : (box27686_26_gram560_left.bind (run row27686Orientation.signs 23 0x6054649396526352605264a15021529664a5957492a39673a273a653954363525471a37153714371974197317621)) = box27686_26_gram561_run0 := by decide +kernel

private theorem box27686_26_gram561_run : box27686_26_gram560_left.bind (run row27686Orientation.signs 23 0x6054649396526352605264a15021529664a5957492a39673a273a653954363525471a37153714371974197317621) = box27686_26_gram561_run0 :=
  box27686_26_gram561_run0_eq

def box27686_26_gram561 : Tree 12 := .close 23 0x6054649396526352605264a15021529664a5957492a39673a273a653954363525471a37153714371974197317621
private theorem box27686_26_gram561_checked : box27686_26_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram560_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram561_run (by decide +kernel)

private def box27686_26_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram560_right.bind (run row27686Orientation.signs 25 0x5493956396539562965263525296957496a392a3a2735273a65395436372635275a154a1a971a471a3715371437197317621))).map Grid.toRows)
private def box27686_26_gram562_run0 : Option (Grid 12) := box27686_26_gram562_run0Rows.map Grid.ofRows
private theorem box27686_26_gram562_run0_eq : (box27686_26_gram560_right.bind (run row27686Orientation.signs 25 0x5493956396539562965263525296957496a392a3a2735273a65395436372635275a154a1a971a471a3715371437197317621)) = box27686_26_gram562_run0 := by decide +kernel

private theorem box27686_26_gram562_run : box27686_26_gram560_right.bind (run row27686Orientation.signs 25 0x5493956396539562965263525296957496a392a3a2735273a65395436372635275a154a1a971a471a3715371437197317621) = box27686_26_gram562_run0 :=
  box27686_26_gram562_run0_eq

def box27686_26_gram562 : Tree 12 := .close 25 0x5493956396539562965263525296957496a392a3a2735273a65395436372635275a154a1a971a471a3715371437197317621
private theorem box27686_26_gram562_checked : box27686_26_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram560_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram562_run (by decide +kernel)

def box27686_26_gram560 : Tree 12 := .split 21 0x9610607276216321615276325273635270325371a94021303210a9745273217375a1a471a03121303210 1 7 (-73055351844164) box27686_26_gram561 box27686_26_gram562
private theorem box27686_26_gram560_checked : box27686_26_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram559_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram560_run box27686_26_gram560_left_eq box27686_26_gram560_right_eq box27686_26_gram561_checked box27686_26_gram562_checked

private def box27686_26_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram559_right.bind (run row27686Orientation.signs 32 0x5296957496a392a3a693a9539753956263529741a621a940961061a5957492a390a3a693a2735273607263526052703254715371a03176216321a94021309610321061a5a974527321735073a6536072763275a1a471a371a0313210))).map Grid.toRows)
private def box27686_26_gram563_run0 : Option (Grid 12) := box27686_26_gram563_run0Rows.map Grid.ofRows
private theorem box27686_26_gram563_run0_eq : (box27686_26_gram559_right.bind (run row27686Orientation.signs 32 0x5296957496a392a3a693a9539753956263529741a621a940961061a5957492a390a3a693a2735273607263526052703254715371a03176216321a94021309610321061a5a974527321735073a6536072763275a1a471a371a0313210)) = box27686_26_gram563_run0 := by decide +kernel

private def box27686_26_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram563_run0.bind (run row27686Orientation.signs 14 0x5296957496a392a3a693a9539753956263529741a621a940961061a5))).map Grid.toRows)
private def box27686_26_gram563_run32 : Option (Grid 12) := box27686_26_gram563_run32Rows.map Grid.ofRows
private theorem box27686_26_gram563_run32_eq : (box27686_26_gram563_run0.bind (run row27686Orientation.signs 14 0x5296957496a392a3a693a9539753956263529741a621a940961061a5)) = box27686_26_gram563_run32 := by decide +kernel

private theorem box27686_26_gram563_run : box27686_26_gram559_right.bind (run row27686Orientation.signs 46 0x5296957496a392a3a693a9539753956263529741a621a940961061a5957492a390a3a693a2735273607263526052703254715371a03176216321a94021309610321061a5a974527321735073a6536072763275a1a471a371a0313210) = box27686_26_gram563_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x5296957496a392a3a693a9539753956263529741a621a940961061a5957492a390a3a693a2735273607263526052703254715371a03176216321a94021309610321061a5a974527321735073a6536072763275a1a471a371a0313210 box27686_26_gram563_run0_eq (box27686_26_gram563_run32_eq)

def box27686_26_gram563 : Tree 12 := .close 46 0x5296957496a392a3a693a9539753956263529741a621a940961061a5957492a390a3a693a2735273607263526052703254715371a03176216321a94021309610321061a5a974527321735073a6536072763275a1a471a371a0313210
private theorem box27686_26_gram563_checked : box27686_26_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram559_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram563_run (by decide +kernel)

def box27686_26_gram559 : Tree 12 := .split 15 0x217321303210765363525273217353712130321075a32173a073a3717031 1 10 (127039312176365) box27686_26_gram560 box27686_26_gram563
private theorem box27686_26_gram559_checked : box27686_26_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram557_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram559_run box27686_26_gram559_left_eq box27686_26_gram559_right_eq box27686_26_gram560_checked box27686_26_gram563_checked

def box27686_26_gram557 : Tree 12 := .split 5 0x91404031914353714371 3 7 (-36856578109975) box27686_26_gram558 box27686_26_gram559
private theorem box27686_26_gram557_checked : box27686_26_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram556_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram557_run box27686_26_gram557_left_eq box27686_26_gram557_right_eq box27686_26_gram558_checked box27686_26_gram559_checked

private def box27686_26_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram556_right.bind (run row27686Orientation.signs 10 0x7021217021307120321021737032327170317321))).map Grid.toRows)
private def box27686_26_gram564_run0 : Option (Grid 12) := box27686_26_gram564_run0Rows.map Grid.ofRows
private theorem box27686_26_gram564_run0_eq : (box27686_26_gram556_right.bind (run row27686Orientation.signs 10 0x7021217021307120321021737032327170317321)) = box27686_26_gram564_run0 := by decide +kernel

private theorem box27686_26_gram564_run : box27686_26_gram556_right.bind (run row27686Orientation.signs 10 0x7021217021307120321021737032327170317321) = box27686_26_gram564_run0 :=
  box27686_26_gram564_run0_eq

def box27686_26_gram564 : Tree 12 := .close 10 0x7021217021307120321021737032327170317321
private theorem box27686_26_gram564_checked : box27686_26_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram556_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram564_run (by decide +kernel)

def box27686_26_gram556 : Tree 12 := .split 6 0x213063203210217321303210 1 7 (-65839596202971) box27686_26_gram557 box27686_26_gram564
private theorem box27686_26_gram556_checked : box27686_26_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram555_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram556_run box27686_26_gram556_left_eq box27686_26_gram556_right_eq box27686_26_gram557_checked box27686_26_gram564_checked

private def box27686_26_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram555_right.bind (run row27686Orientation.signs 32 0x9265957496a392a352a3a693a273a953975395629652635254715371a621632192a0a9409610321061a5957475a392a352a390a3a2732173a073a9539753a653a943954391436352605273a1a4715471a37153714371a0317031502121306320321052a371a3a2735273a173217375a173a1a371537121303210))).map Grid.toRows)
private def box27686_26_gram565_run0 : Option (Grid 12) := box27686_26_gram565_run0Rows.map Grid.ofRows
private theorem box27686_26_gram565_run0_eq : (box27686_26_gram555_right.bind (run row27686Orientation.signs 32 0x9265957496a392a352a3a693a273a953975395629652635254715371a621632192a0a9409610321061a5957475a392a352a390a3a2732173a073a9539753a653a943954391436352605273a1a4715471a37153714371a0317031502121306320321052a371a3a2735273a173217375a173a1a371537121303210)) = box27686_26_gram565_run0 := by decide +kernel

private def box27686_26_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram565_run0.bind (run row27686Orientation.signs 29 0x9265957496a392a352a3a693a273a953975395629652635254715371a621632192a0a9409610321061a5957475a392a352a390a3a2732173a073))).map Grid.toRows)
private def box27686_26_gram565_run32 : Option (Grid 12) := box27686_26_gram565_run32Rows.map Grid.ofRows
private theorem box27686_26_gram565_run32_eq : (box27686_26_gram565_run0.bind (run row27686Orientation.signs 29 0x9265957496a392a352a3a693a273a953975395629652635254715371a621632192a0a9409610321061a5957475a392a352a390a3a2732173a073)) = box27686_26_gram565_run32 := by decide +kernel

private theorem box27686_26_gram565_run : box27686_26_gram555_right.bind (run row27686Orientation.signs 61 0x9265957496a392a352a3a693a273a953975395629652635254715371a621632192a0a9409610321061a5957475a392a352a390a3a2732173a073a9539753a653a943954391436352605273a1a4715471a37153714371a0317031502121306320321052a371a3a2735273a173217375a173a1a371537121303210) = box27686_26_gram565_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x9265957496a392a352a3a693a273a953975395629652635254715371a621632192a0a9409610321061a5957475a392a352a390a3a2732173a073a9539753a653a943954391436352605273a1a4715471a37153714371a0317031502121306320321052a371a3a2735273a173217375a173a1a371537121303210 box27686_26_gram565_run0_eq (box27686_26_gram565_run32_eq)

def box27686_26_gram565 : Tree 12 := .close 61 0x9265957496a392a352a3a693a273a953975395629652635254715371a621632192a0a9409610321061a5957475a392a352a390a3a2732173a073a9539753a653a943954391436352605273a1a4715471a37153714371a0317031502121306320321052a371a3a2735273a173217375a173a1a371537121303210
private theorem box27686_26_gram565_checked : box27686_26_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram555_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram565_run (by decide +kernel)

def box27686_26_gram555 : Tree 12 := .split 40 0x75a3a17321737132a37153712130321075a321737132a37153712130321075a32173713253712130321075a32173321021735371213032102173923021303210957475a354a1213043a7217397313270 1 10 (135849844360513) box27686_26_gram556 box27686_26_gram565
private theorem box27686_26_gram555_checked : box27686_26_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram553_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram555_run box27686_26_gram555_left_eq box27686_26_gram555_right_eq box27686_26_gram556_checked box27686_26_gram565_checked

def box27686_26_gram553 : Tree 12 := .split 4 0x7032a471a3717031 3 7 (-50643487233730) box27686_26_gram554 box27686_26_gram555
theorem box27686_26_gram553_checked : box27686_26_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram521_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram553_run box27686_26_gram553_left_eq box27686_26_gram553_right_eq box27686_26_gram554_checked box27686_26_gram555_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
