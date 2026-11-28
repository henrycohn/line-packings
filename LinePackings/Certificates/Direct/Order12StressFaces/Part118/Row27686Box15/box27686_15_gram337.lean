module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram336_left.bind (run row27686Orientation.signs 11 0x21735031213032102173537121303210217375a12130))).map Grid.toRows)
private def box27686_15_gram337_run0 : Option (Grid 12) := box27686_15_gram337_run0Rows.map Grid.ofRows
private theorem box27686_15_gram337_run0_eq : (box27686_15_gram336_left.bind (run row27686Orientation.signs 11 0x21735031213032102173537121303210217375a12130)) = box27686_15_gram337_run0 := by decide +kernel

private theorem box27686_15_gram337_run : box27686_15_gram336_left.bind (run row27686Orientation.signs 11 0x21735031213032102173537121303210217375a12130) = box27686_15_gram337_run0 :=
  box27686_15_gram337_run0_eq

private def box27686_15_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram337_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram337_left : Option (Grid 12) := box27686_15_gram337_leftRows.map Grid.ofRows
private theorem box27686_15_gram337_left_eq : splitChild? row27686Orientation.signs box27686_15_gram337_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram337_left := by decide +kernel

private def box27686_15_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram337_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram337_right : Option (Grid 12) := box27686_15_gram337_rightRows.map Grid.ofRows
private theorem box27686_15_gram337_right_eq : splitChild? row27686Orientation.signs box27686_15_gram337_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram337_right := by decide +kernel

private def box27686_15_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram337_left.bind (run row27686Orientation.signs 23 0x217321303210217321303210914021306320321021736052503140312130321075a3527321739143537143713210))).map Grid.toRows)
private def box27686_15_gram338_run0 : Option (Grid 12) := box27686_15_gram338_run0Rows.map Grid.ofRows
private theorem box27686_15_gram338_run0_eq : (box27686_15_gram337_left.bind (run row27686Orientation.signs 23 0x217321303210217321303210914021306320321021736052503140312130321075a3527321739143537143713210)) = box27686_15_gram338_run0 := by decide +kernel

private theorem box27686_15_gram338_run : box27686_15_gram337_left.bind (run row27686Orientation.signs 23 0x217321303210217321303210914021306320321021736052503140312130321075a3527321739143537143713210) = box27686_15_gram338_run0 :=
  box27686_15_gram338_run0_eq

private def box27686_15_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram338_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram338_left : Option (Grid 12) := box27686_15_gram338_leftRows.map Grid.ofRows
private theorem box27686_15_gram338_left_eq : splitChild? row27686Orientation.signs box27686_15_gram338_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram338_left := by decide +kernel

private def box27686_15_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram338_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram338_right : Option (Grid 12) := box27686_15_gram338_rightRows.map Grid.ofRows
private theorem box27686_15_gram338_right_eq : splitChild? row27686Orientation.signs box27686_15_gram338_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram338_right := by decide +kernel

private def box27686_15_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram338_left.bind (run row27686Orientation.signs 23 0x763263716352321052739871403197402130321087a375a3a0739143904375a1a471a37153714371974197317031))).map Grid.toRows)
private def box27686_15_gram339_run0 : Option (Grid 12) := box27686_15_gram339_run0Rows.map Grid.ofRows
private theorem box27686_15_gram339_run0_eq : (box27686_15_gram338_left.bind (run row27686Orientation.signs 23 0x763263716352321052739871403197402130321087a375a3a0739143904375a1a471a37153714371974197317031)) = box27686_15_gram339_run0 := by decide +kernel

private theorem box27686_15_gram339_run : box27686_15_gram338_left.bind (run row27686Orientation.signs 23 0x763263716352321052739871403197402130321087a375a3a0739143904375a1a471a37153714371974197317031) = box27686_15_gram339_run0 :=
  box27686_15_gram339_run0_eq

private def box27686_15_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram339_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram339_left : Option (Grid 12) := box27686_15_gram339_leftRows.map Grid.ofRows
private theorem box27686_15_gram339_left_eq : splitChild? row27686Orientation.signs box27686_15_gram339_run0 0 0 1 10 (125781897624851) false = box27686_15_gram339_left := by decide +kernel

private def box27686_15_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram339_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram339_right : Option (Grid 12) := box27686_15_gram339_rightRows.map Grid.ofRows
private theorem box27686_15_gram339_right_eq : splitChild? row27686Orientation.signs box27686_15_gram339_run0 0 0 1 10 (125781897624851) true = box27686_15_gram339_right := by decide +kernel

private def box27686_15_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram339_left.bind (run row27686Orientation.signs 27 0x529696a592a3a693a9839573527396729562635296a15371a341a94061a5a67597a392a3a983a2735273a65375a1a971a471a371a041))).map Grid.toRows)
private def box27686_15_gram340_run0 : Option (Grid 12) := box27686_15_gram340_run0Rows.map Grid.ofRows
private theorem box27686_15_gram340_run0_eq : (box27686_15_gram339_left.bind (run row27686Orientation.signs 27 0x529696a592a3a693a9839573527396729562635296a15371a341a94061a5a67597a392a3a983a2735273a65375a1a971a471a371a041)) = box27686_15_gram340_run0 := by decide +kernel

private theorem box27686_15_gram340_run : box27686_15_gram339_left.bind (run row27686Orientation.signs 27 0x529696a592a3a693a9839573527396729562635296a15371a341a94061a5a67597a392a3a983a2735273a65375a1a971a471a371a041) = box27686_15_gram340_run0 :=
  box27686_15_gram340_run0_eq

def box27686_15_gram340 : Tree 12 := .close 27 0x529696a592a3a693a9839573527396729562635296a15371a341a94061a5a67597a392a3a983a2735273a65375a1a971a471a371a041
private theorem box27686_15_gram340_checked : box27686_15_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram339_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram340_run (by decide +kernel)

private def box27686_15_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram339_right.bind (run row27686Orientation.signs 20 0x529696a5a67592a3a693a940961061a5a9839573a273a65363526052a341a041527375a1a471a371))).map Grid.toRows)
private def box27686_15_gram341_run0 : Option (Grid 12) := box27686_15_gram341_run0Rows.map Grid.ofRows
private theorem box27686_15_gram341_run0_eq : (box27686_15_gram339_right.bind (run row27686Orientation.signs 20 0x529696a5a67592a3a693a940961061a5a9839573a273a65363526052a341a041527375a1a471a371)) = box27686_15_gram341_run0 := by decide +kernel

private theorem box27686_15_gram341_run : box27686_15_gram339_right.bind (run row27686Orientation.signs 20 0x529696a5a67592a3a693a940961061a5a9839573a273a65363526052a341a041527375a1a471a371) = box27686_15_gram341_run0 :=
  box27686_15_gram341_run0_eq

def box27686_15_gram341 : Tree 12 := .close 20 0x529696a5a67592a3a693a940961061a5a9839573a273a65363526052a341a041527375a1a471a371
private theorem box27686_15_gram341_checked : box27686_15_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram339_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram341_run (by decide +kernel)

def box27686_15_gram339 : Tree 12 := .split 23 0x763263716352321052739871403197402130321087a375a3a0739143904375a1a471a37153714371974197317031 1 10 (125781897624851) box27686_15_gram340 box27686_15_gram341
private theorem box27686_15_gram339_checked : box27686_15_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram338_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram339_run box27686_15_gram339_left_eq box27686_15_gram339_right_eq box27686_15_gram340_checked box27686_15_gram341_checked

private def box27686_15_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram338_right.bind (run row27686Orientation.signs 32 0x96b898b69873967363726352763286217621632197402130321086b961a59873827352732173967276327032987197319231a6216321974091402130321075a392a3a273217376539043635261527032537197414031a9402130321087a352732173a07391439043703287a175a1a471a371537143717031632121303210))).map Grid.toRows)
private def box27686_15_gram342_run0 : Option (Grid 12) := box27686_15_gram342_run0Rows.map Grid.ofRows
private theorem box27686_15_gram342_run0_eq : (box27686_15_gram338_right.bind (run row27686Orientation.signs 32 0x96b898b69873967363726352763286217621632197402130321086b961a59873827352732173967276327032987197319231a6216321974091402130321075a392a3a273217376539043635261527032537197414031a9402130321087a352732173a07391439043703287a175a1a471a371537143717031632121303210)) = box27686_15_gram342_run0 := by decide +kernel

private def box27686_15_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram342_run0.bind (run row27686Orientation.signs 31 0x96b898b69873967363726352763286217621632197402130321086b961a59873827352732173967276327032987197319231a62163219740914021303210))).map Grid.toRows)
private def box27686_15_gram342_run32 : Option (Grid 12) := box27686_15_gram342_run32Rows.map Grid.ofRows
private theorem box27686_15_gram342_run32_eq : (box27686_15_gram342_run0.bind (run row27686Orientation.signs 31 0x96b898b69873967363726352763286217621632197402130321086b961a59873827352732173967276327032987197319231a62163219740914021303210)) = box27686_15_gram342_run32 := by decide +kernel

private theorem box27686_15_gram342_run : box27686_15_gram338_right.bind (run row27686Orientation.signs 63 0x96b898b69873967363726352763286217621632197402130321086b961a59873827352732173967276327032987197319231a6216321974091402130321075a392a3a273217376539043635261527032537197414031a9402130321087a352732173a07391439043703287a175a1a471a371537143717031632121303210) = box27686_15_gram342_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x96b898b69873967363726352763286217621632197402130321086b961a59873827352732173967276327032987197319231a6216321974091402130321075a392a3a273217376539043635261527032537197414031a9402130321087a352732173a07391439043703287a175a1a471a371537143717031632121303210 box27686_15_gram342_run0_eq (box27686_15_gram342_run32_eq)

def box27686_15_gram342 : Tree 12 := .close 63 0x96b898b69873967363726352763286217621632197402130321086b961a59873827352732173967276327032987197319231a6216321974091402130321075a392a3a273217376539043635261527032537197414031a9402130321087a352732173a07391439043703287a175a1a471a371537143717031632121303210
private theorem box27686_15_gram342_checked : box27686_15_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram338_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram342_run (by decide +kernel)

def box27686_15_gram338 : Tree 12 := .split 23 0x217321303210217321303210914021306320321021736052503140312130321075a3527321739143537143713210 1 7 (-79518198899638) box27686_15_gram339 box27686_15_gram342
private theorem box27686_15_gram338_checked : box27686_15_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram337_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram338_run box27686_15_gram338_left_eq box27686_15_gram338_right_eq box27686_15_gram339_checked box27686_15_gram342_checked

private def box27686_15_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram337_right.bind (run row27686Orientation.signs 18 0x217321303210217321306320321021736052213032105273217321303210217321303210))).map Grid.toRows)
private def box27686_15_gram343_run0 : Option (Grid 12) := box27686_15_gram343_run0Rows.map Grid.ofRows
private theorem box27686_15_gram343_run0_eq : (box27686_15_gram337_right.bind (run row27686Orientation.signs 18 0x217321303210217321306320321021736052213032105273217321303210217321303210)) = box27686_15_gram343_run0 := by decide +kernel

private theorem box27686_15_gram343_run : box27686_15_gram337_right.bind (run row27686Orientation.signs 18 0x217321303210217321306320321021736052213032105273217321303210217321303210) = box27686_15_gram343_run0 :=
  box27686_15_gram343_run0_eq

private def box27686_15_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram343_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram343_left : Option (Grid 12) := box27686_15_gram343_leftRows.map Grid.ofRows
private theorem box27686_15_gram343_left_eq : splitChild? row27686Orientation.signs box27686_15_gram343_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram343_left := by decide +kernel

private def box27686_15_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram343_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram343_right : Option (Grid 12) := box27686_15_gram343_rightRows.map Grid.ofRows
private theorem box27686_15_gram343_right_eq : splitChild? row27686Orientation.signs box27686_15_gram343_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram343_right := by decide +kernel

private def box27686_15_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram343_left.bind (run row27686Orientation.signs 32 0x76328741849363529840321084935273217398402130321084932173809197415031a940984091402130321021738073809184715371a0419831843140312130321087a375a384932173a073914375a1a471a3714371703121303210))).map Grid.toRows)
private def box27686_15_gram344_run0 : Option (Grid 12) := box27686_15_gram344_run0Rows.map Grid.ofRows
private theorem box27686_15_gram344_run0_eq : (box27686_15_gram343_left.bind (run row27686Orientation.signs 32 0x76328741849363529840321084935273217398402130321084932173809197415031a940984091402130321021738073809184715371a0419831843140312130321087a375a384932173a073914375a1a471a3714371703121303210)) = box27686_15_gram344_run0 := by decide +kernel

private def box27686_15_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram344_run0.bind (run row27686Orientation.signs 14 0x76328741849363529840321084935273217398402130321084932173))).map Grid.toRows)
private def box27686_15_gram344_run32 : Option (Grid 12) := box27686_15_gram344_run32Rows.map Grid.ofRows
private theorem box27686_15_gram344_run32_eq : (box27686_15_gram344_run0.bind (run row27686Orientation.signs 14 0x76328741849363529840321084935273217398402130321084932173)) = box27686_15_gram344_run32 := by decide +kernel

private theorem box27686_15_gram344_run : box27686_15_gram343_left.bind (run row27686Orientation.signs 46 0x76328741849363529840321084935273217398402130321084932173809197415031a940984091402130321021738073809184715371a0419831843140312130321087a375a384932173a073914375a1a471a3714371703121303210) = box27686_15_gram344_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x76328741849363529840321084935273217398402130321084932173809197415031a940984091402130321021738073809184715371a0419831843140312130321087a375a384932173a073914375a1a471a3714371703121303210 box27686_15_gram344_run0_eq (box27686_15_gram344_run32_eq)

private def box27686_15_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram344_run32 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram344_left : Option (Grid 12) := box27686_15_gram344_leftRows.map Grid.ofRows
private theorem box27686_15_gram344_left_eq : splitChild? row27686Orientation.signs box27686_15_gram344_run32 0 0 1 10 (125781897624851) false = box27686_15_gram344_left := by decide +kernel

private def box27686_15_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram344_run32 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram344_right : Option (Grid 12) := box27686_15_gram344_rightRows.map Grid.ofRows
private theorem box27686_15_gram344_right_eq : splitChild? row27686Orientation.signs box27686_15_gram344_run32 0 0 1 10 (125781897624851) true = box27686_15_gram344_right := by decide +kernel

private def box27686_15_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram344_left.bind (run row27686Orientation.signs 32 0x965363829672637295628691769196818261862161909140961086b963b996b8b39886a561a59574917498a392a382a390a397839873857382738173a6536352605296a18571547153718741a0415041a940974084a761a5a675917497a387a390a3a983a27352738173a073a65387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram345_run0 : Option (Grid 12) := box27686_15_gram345_run0Rows.map Grid.ofRows
private theorem box27686_15_gram345_run0_eq : (box27686_15_gram344_left.bind (run row27686Orientation.signs 32 0x965363829672637295628691769196818261862161909140961086b963b996b8b39886a561a59574917498a392a382a390a397839873857382738173a6536352605296a18571547153718741a0415041a940974084a761a5a675917497a387a390a3a983a27352738173a073a65387a175a1a471a371)) = box27686_15_gram345_run0 := by decide +kernel

private def box27686_15_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram345_run0.bind (run row27686Orientation.signs 27 0x965363829672637295628691769196818261862161909140961086b963b996b8b39886a561a59574917498a392a382a390a397839873))).map Grid.toRows)
private def box27686_15_gram345_run32 : Option (Grid 12) := box27686_15_gram345_run32Rows.map Grid.ofRows
private theorem box27686_15_gram345_run32_eq : (box27686_15_gram345_run0.bind (run row27686Orientation.signs 27 0x965363829672637295628691769196818261862161909140961086b963b996b8b39886a561a59574917498a392a382a390a397839873)) = box27686_15_gram345_run32 := by decide +kernel

private theorem box27686_15_gram345_run : box27686_15_gram344_left.bind (run row27686Orientation.signs 59 0x965363829672637295628691769196818261862161909140961086b963b996b8b39886a561a59574917498a392a382a390a397839873857382738173a6536352605296a18571547153718741a0415041a940974084a761a5a675917497a387a390a3a983a27352738173a073a65387a175a1a471a371) = box27686_15_gram345_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x965363829672637295628691769196818261862161909140961086b963b996b8b39886a561a59574917498a392a382a390a397839873857382738173a6536352605296a18571547153718741a0415041a940974084a761a5a675917497a387a390a3a983a27352738173a073a65387a175a1a471a371 box27686_15_gram345_run0_eq (box27686_15_gram345_run32_eq)

def box27686_15_gram345 : Tree 12 := .close 59 0x965363829672637295628691769196818261862161909140961086b963b996b8b39886a561a59574917498a392a382a390a397839873857382738173a6536352605296a18571547153718741a0415041a940974084a761a5a675917497a387a390a3a983a27352738173a073a65387a175a1a471a371
private theorem box27686_15_gram345_checked : box27686_15_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram344_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram345_run (by decide +kernel)

private def box27686_15_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram344_right.bind (run row27686Orientation.signs 29 0xa965a693956296b863718621a94086b9a67592a3961061a59873957382738173a65363526052974087a390a3a983a2735273507375a1a371a041))).map Grid.toRows)
private def box27686_15_gram346_run0 : Option (Grid 12) := box27686_15_gram346_run0Rows.map Grid.ofRows
private theorem box27686_15_gram346_run0_eq : (box27686_15_gram344_right.bind (run row27686Orientation.signs 29 0xa965a693956296b863718621a94086b9a67592a3961061a59873957382738173a65363526052974087a390a3a983a2735273507375a1a371a041)) = box27686_15_gram346_run0 := by decide +kernel

private theorem box27686_15_gram346_run : box27686_15_gram344_right.bind (run row27686Orientation.signs 29 0xa965a693956296b863718621a94086b9a67592a3961061a59873957382738173a65363526052974087a390a3a983a2735273507375a1a371a041) = box27686_15_gram346_run0 :=
  box27686_15_gram346_run0_eq

def box27686_15_gram346 : Tree 12 := .close 29 0xa965a693956296b863718621a94086b9a67592a3961061a59873957382738173a65363526052974087a390a3a983a2735273507375a1a371a041
private theorem box27686_15_gram346_checked : box27686_15_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram344_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram346_run (by decide +kernel)

def box27686_15_gram344 : Tree 12 := .split 46 0x76328741849363529840321084935273217398402130321084932173809197415031a940984091402130321021738073809184715371a0419831843140312130321087a375a384932173a073914375a1a471a3714371703121303210 1 10 (125781897624851) box27686_15_gram345 box27686_15_gram346
private theorem box27686_15_gram344_checked : box27686_15_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram343_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram344_run box27686_15_gram344_left_eq box27686_15_gram344_right_eq box27686_15_gram345_checked box27686_15_gram346_checked

private def box27686_15_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram343_right.bind (run row27686Orientation.signs 32 0x2173a07380732130321061a58493217376a276327032a62198402130321061a58493a27321738073635270328091974197315031a621984091402130321061a58493a273527321738073a6536352847153719831843140312130321087a375a352732173914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_15_gram347_run0 : Option (Grid 12) := box27686_15_gram347_run0Rows.map Grid.ofRows
private theorem box27686_15_gram347_run0_eq : (box27686_15_gram343_right.bind (run row27686Orientation.signs 32 0x2173a07380732130321061a58493217376a276327032a62198402130321061a58493a27321738073635270328091974197315031a621984091402130321061a58493a273527321738073a6536352847153719831843140312130321087a375a352732173914387a175a1a471a371537143717031)) = box27686_15_gram347_run0 := by decide +kernel

private def box27686_15_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram347_run0.bind (run row27686Orientation.signs 26 0x2173a07380732130321061a58493217376a276327032a62198402130321061a58493a27321738073635270328091974197315031))).map Grid.toRows)
private def box27686_15_gram347_run32 : Option (Grid 12) := box27686_15_gram347_run32Rows.map Grid.ofRows
private theorem box27686_15_gram347_run32_eq : (box27686_15_gram347_run0.bind (run row27686Orientation.signs 26 0x2173a07380732130321061a58493217376a276327032a62198402130321061a58493a27321738073635270328091974197315031)) = box27686_15_gram347_run32 := by decide +kernel

private theorem box27686_15_gram347_run : box27686_15_gram343_right.bind (run row27686Orientation.signs 58 0x2173a07380732130321061a58493217376a276327032a62198402130321061a58493a27321738073635270328091974197315031a621984091402130321061a58493a273527321738073a6536352847153719831843140312130321087a375a352732173914387a175a1a471a371537143717031) = box27686_15_gram347_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x2173a07380732130321061a58493217376a276327032a62198402130321061a58493a27321738073635270328091974197315031a621984091402130321061a58493a273527321738073a6536352847153719831843140312130321087a375a352732173914387a175a1a471a371537143717031 box27686_15_gram347_run0_eq (box27686_15_gram347_run32_eq)

private def box27686_15_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram347_run32 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram347_left : Option (Grid 12) := box27686_15_gram347_leftRows.map Grid.ofRows
private theorem box27686_15_gram347_left_eq : splitChild? row27686Orientation.signs box27686_15_gram347_run32 0 0 1 10 (125781897624851) false = box27686_15_gram347_left := by decide +kernel

private def box27686_15_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram347_run32 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram347_right : Option (Grid 12) := box27686_15_gram347_rightRows.map Grid.ofRows
private theorem box27686_15_gram347_right_eq : splitChild? row27686Orientation.signs box27686_15_gram347_run32 0 0 1 10 (125781897624851) true = box27686_15_gram347_right := by decide +kernel

private def box27686_15_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram347_left.bind (run row27686Orientation.signs 32 0x409898b696a586a5a693a983987385738073954363729562635285718471547153719741a621a94098409140321086b961a587a375a392a390a380a3a983a2735273a07387a175a19671a471a371a6217621a940984021303210))).map Grid.toRows)
private def box27686_15_gram348_run0 : Option (Grid 12) := box27686_15_gram348_run0Rows.map Grid.ofRows
private theorem box27686_15_gram348_run0_eq : (box27686_15_gram347_left.bind (run row27686Orientation.signs 32 0x409898b696a586a5a693a983987385738073954363729562635285718471547153719741a621a94098409140321086b961a587a375a392a390a380a3a983a2735273a07387a175a19671a471a371a6217621a940984021303210)) = box27686_15_gram348_run0 := by decide +kernel

private def box27686_15_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram348_run0.bind (run row27686Orientation.signs 13 0x409898b696a586a5a693a9839873857380739543637295626352))).map Grid.toRows)
private def box27686_15_gram348_run32 : Option (Grid 12) := box27686_15_gram348_run32Rows.map Grid.ofRows
private theorem box27686_15_gram348_run32_eq : (box27686_15_gram348_run0.bind (run row27686Orientation.signs 13 0x409898b696a586a5a693a9839873857380739543637295626352)) = box27686_15_gram348_run32 := by decide +kernel

private theorem box27686_15_gram348_run : box27686_15_gram347_left.bind (run row27686Orientation.signs 45 0x409898b696a586a5a693a983987385738073954363729562635285718471547153719741a621a94098409140321086b961a587a375a392a390a380a3a983a2735273a07387a175a19671a471a371a6217621a940984021303210) = box27686_15_gram348_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b696a586a5a693a983987385738073954363729562635285718471547153719741a621a94098409140321086b961a587a375a392a390a380a3a983a2735273a07387a175a19671a471a371a6217621a940984021303210 box27686_15_gram348_run0_eq (box27686_15_gram348_run32_eq)

def box27686_15_gram348 : Tree 12 := .close 45 0x409898b696a586a5a693a983987385738073954363729562635285718471547153719741a621a94098409140321086b961a587a375a392a390a380a3a983a2735273a07387a175a19671a471a371a6217621a940984021303210
private theorem box27686_15_gram348_checked : box27686_15_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram347_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram348_run (by decide +kernel)

private def box27686_15_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram347_right.bind (run row27686Orientation.signs 32 0xa9659574a693a953975395629261a6216321a940961061a592a3a693a983a27395436352605296715471a04176216321a940321061a55273507375a1a471a371a041))).map Grid.toRows)
private def box27686_15_gram349_run0 : Option (Grid 12) := box27686_15_gram349_run0Rows.map Grid.ofRows
private theorem box27686_15_gram349_run0_eq : (box27686_15_gram347_right.bind (run row27686Orientation.signs 32 0xa9659574a693a953975395629261a6216321a940961061a592a3a693a983a27395436352605296715471a04176216321a940321061a55273507375a1a471a371a041)) = box27686_15_gram349_run0 := by decide +kernel

private def box27686_15_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram349_run0.bind (run row27686Orientation.signs 1 0xa965))).map Grid.toRows)
private def box27686_15_gram349_run32 : Option (Grid 12) := box27686_15_gram349_run32Rows.map Grid.ofRows
private theorem box27686_15_gram349_run32_eq : (box27686_15_gram349_run0.bind (run row27686Orientation.signs 1 0xa965)) = box27686_15_gram349_run32 := by decide +kernel

private theorem box27686_15_gram349_run : box27686_15_gram347_right.bind (run row27686Orientation.signs 33 0xa9659574a693a953975395629261a6216321a940961061a592a3a693a983a27395436352605296715471a04176216321a940321061a55273507375a1a471a371a041) = box27686_15_gram349_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa9659574a693a953975395629261a6216321a940961061a592a3a693a983a27395436352605296715471a04176216321a940321061a55273507375a1a471a371a041 box27686_15_gram349_run0_eq (box27686_15_gram349_run32_eq)

def box27686_15_gram349 : Tree 12 := .close 33 0xa9659574a693a953975395629261a6216321a940961061a592a3a693a983a27395436352605296715471a04176216321a940321061a55273507375a1a471a371a041
private theorem box27686_15_gram349_checked : box27686_15_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram347_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram349_run (by decide +kernel)

def box27686_15_gram347 : Tree 12 := .split 58 0x2173a07380732130321061a58493217376a276327032a62198402130321061a58493a27321738073635270328091974197315031a621984091402130321061a58493a273527321738073a6536352847153719831843140312130321087a375a352732173914387a175a1a471a371537143717031 1 10 (125781897624851) box27686_15_gram348 box27686_15_gram349
private theorem box27686_15_gram347_checked : box27686_15_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram343_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram347_run box27686_15_gram347_left_eq box27686_15_gram347_right_eq box27686_15_gram348_checked box27686_15_gram349_checked

def box27686_15_gram343 : Tree 12 := .split 18 0x217321303210217321306320321021736052213032105273217321303210217321303210 1 7 (-79518198899638) box27686_15_gram344 box27686_15_gram347
private theorem box27686_15_gram343_checked : box27686_15_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram337_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram343_run box27686_15_gram343_left_eq box27686_15_gram343_right_eq box27686_15_gram344_checked box27686_15_gram347_checked

def box27686_15_gram337 : Tree 12 := .split 11 0x21735031213032102173537121303210217375a12130 3 7 (-20338269811481) box27686_15_gram338 box27686_15_gram343
theorem box27686_15_gram337_checked : box27686_15_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram336_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram337_run box27686_15_gram337_left_eq box27686_15_gram337_right_eq box27686_15_gram338_checked box27686_15_gram343_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
