module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram563_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_28_gram603_run0 : Option (Grid 12) := box27686_28_gram603_run0Rows.map Grid.ofRows
private theorem box27686_28_gram603_run0_eq : (box27686_28_gram563_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_28_gram603_run0 := by decide +kernel

private theorem box27686_28_gram603_run : box27686_28_gram563_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_28_gram603_run0 :=
  box27686_28_gram603_run0_eq

private def box27686_28_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram603_run0 0 0 3 7 (-49237297931367) false).map Grid.toRows)
private def box27686_28_gram603_left : Option (Grid 12) := box27686_28_gram603_leftRows.map Grid.ofRows
private theorem box27686_28_gram603_left_eq : splitChild? row27686Orientation.signs box27686_28_gram603_run0 0 0 3 7 (-49237297931367) false = box27686_28_gram603_left := by decide +kernel

private def box27686_28_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram603_run0 0 0 3 7 (-49237297931367) true).map Grid.toRows)
private def box27686_28_gram603_right : Option (Grid 12) := box27686_28_gram603_rightRows.map Grid.ofRows
private theorem box27686_28_gram603_right_eq : splitChild? row27686Orientation.signs box27686_28_gram603_run0 0 0 3 7 (-49237297931367) true = box27686_28_gram603_right := by decide +kernel

private def box27686_28_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram603_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371))).map Grid.toRows)
private def box27686_28_gram604_run0 : Option (Grid 12) := box27686_28_gram604_run0Rows.map Grid.ofRows
private theorem box27686_28_gram604_run0_eq : (box27686_28_gram603_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371)) = box27686_28_gram604_run0 := by decide +kernel

private theorem box27686_28_gram604_run : box27686_28_gram603_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371) = box27686_28_gram604_run0 :=
  box27686_28_gram604_run0_eq

def box27686_28_gram604 : Tree 12 := .close 4 0x734143a771a3a371
private theorem box27686_28_gram604_checked : box27686_28_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram603_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram604_run (by decide +kernel)

private def box27686_28_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram603_right.bind (run row27686Orientation.signs 32 0x75a3a1732173713253712130321075a321737132a37153712130321021737132213032102173213032102173213032102173923021303210217321303210217375a132702130703270313270))).map Grid.toRows)
private def box27686_28_gram605_run0 : Option (Grid 12) := box27686_28_gram605_run0Rows.map Grid.ofRows
private theorem box27686_28_gram605_run0_eq : (box27686_28_gram603_right.bind (run row27686Orientation.signs 32 0x75a3a1732173713253712130321075a321737132a37153712130321021737132213032102173213032102173213032102173923021303210217321303210217375a132702130703270313270)) = box27686_28_gram605_run0 := by decide +kernel

private def box27686_28_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram605_run0.bind (run row27686Orientation.signs 6 0x75a3a1732173713253712130))).map Grid.toRows)
private def box27686_28_gram605_run32 : Option (Grid 12) := box27686_28_gram605_run32Rows.map Grid.ofRows
private theorem box27686_28_gram605_run32_eq : (box27686_28_gram605_run0.bind (run row27686Orientation.signs 6 0x75a3a1732173713253712130)) = box27686_28_gram605_run32 := by decide +kernel

private theorem box27686_28_gram605_run : box27686_28_gram603_right.bind (run row27686Orientation.signs 38 0x75a3a1732173713253712130321075a321737132a37153712130321021737132213032102173213032102173213032102173923021303210217321303210217375a132702130703270313270) = box27686_28_gram605_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x75a3a1732173713253712130321075a321737132a37153712130321021737132213032102173213032102173213032102173923021303210217321303210217375a132702130703270313270 box27686_28_gram605_run0_eq (box27686_28_gram605_run32_eq)

private def box27686_28_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram605_run32 0 0 1 10 (136411348614611) false).map Grid.toRows)
private def box27686_28_gram605_left : Option (Grid 12) := box27686_28_gram605_leftRows.map Grid.ofRows
private theorem box27686_28_gram605_left_eq : splitChild? row27686Orientation.signs box27686_28_gram605_run32 0 0 1 10 (136411348614611) false = box27686_28_gram605_left := by decide +kernel

private def box27686_28_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram605_run32 0 0 1 10 (136411348614611) true).map Grid.toRows)
private def box27686_28_gram605_right : Option (Grid 12) := box27686_28_gram605_rightRows.map Grid.ofRows
private theorem box27686_28_gram605_right_eq : splitChild? row27686Orientation.signs box27686_28_gram605_run32 0 0 1 10 (136411348614611) true = box27686_28_gram605_right := by decide +kernel

private def box27686_28_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram605_left.bind (run row27686Orientation.signs 2 0x437554a1))).map Grid.toRows)
private def box27686_28_gram606_run0 : Option (Grid 12) := box27686_28_gram606_run0Rows.map Grid.ofRows
private theorem box27686_28_gram606_run0_eq : (box27686_28_gram605_left.bind (run row27686Orientation.signs 2 0x437554a1)) = box27686_28_gram606_run0 := by decide +kernel

private theorem box27686_28_gram606_run : box27686_28_gram605_left.bind (run row27686Orientation.signs 2 0x437554a1) = box27686_28_gram606_run0 :=
  box27686_28_gram606_run0_eq

private def box27686_28_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram606_run0 0 0 1 7 (-64579616628754) false).map Grid.toRows)
private def box27686_28_gram606_left : Option (Grid 12) := box27686_28_gram606_leftRows.map Grid.ofRows
private theorem box27686_28_gram606_left_eq : splitChild? row27686Orientation.signs box27686_28_gram606_run0 0 0 1 7 (-64579616628754) false = box27686_28_gram606_left := by decide +kernel

private def box27686_28_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram606_run0 0 0 1 7 (-64579616628754) true).map Grid.toRows)
private def box27686_28_gram606_right : Option (Grid 12) := box27686_28_gram606_rightRows.map Grid.ofRows
private theorem box27686_28_gram606_right_eq : splitChild? row27686Orientation.signs box27686_28_gram606_run0 0 0 1 7 (-64579616628754) true = box27686_28_gram606_right := by decide +kernel

private def box27686_28_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram606_left.bind (run row27686Orientation.signs 4 0x9140403143716320))).map Grid.toRows)
private def box27686_28_gram607_run0 : Option (Grid 12) := box27686_28_gram607_run0Rows.map Grid.ofRows
private theorem box27686_28_gram607_run0_eq : (box27686_28_gram606_left.bind (run row27686Orientation.signs 4 0x9140403143716320)) = box27686_28_gram607_run0 := by decide +kernel

private theorem box27686_28_gram607_run : box27686_28_gram606_left.bind (run row27686Orientation.signs 4 0x9140403143716320) = box27686_28_gram607_run0 :=
  box27686_28_gram607_run0_eq

private def box27686_28_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram607_run0 0 0 3 7 (-37664449088306) false).map Grid.toRows)
private def box27686_28_gram607_left : Option (Grid 12) := box27686_28_gram607_leftRows.map Grid.ofRows
private theorem box27686_28_gram607_left_eq : splitChild? row27686Orientation.signs box27686_28_gram607_run0 0 0 3 7 (-37664449088306) false = box27686_28_gram607_left := by decide +kernel

private def box27686_28_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram607_run0 0 0 3 7 (-37664449088306) true).map Grid.toRows)
private def box27686_28_gram607_right : Option (Grid 12) := box27686_28_gram607_rightRows.map Grid.ofRows
private theorem box27686_28_gram607_right_eq : splitChild? row27686Orientation.signs box27686_28_gram607_run0 0 0 3 7 (-37664449088306) true = box27686_28_gram607_right := by decide +kernel

private def box27686_28_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram607_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_28_gram608_run0 : Option (Grid 12) := box27686_28_gram608_run0Rows.map Grid.ofRows
private theorem box27686_28_gram608_run0_eq : (box27686_28_gram607_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_28_gram608_run0 := by decide +kernel

private theorem box27686_28_gram608_run : box27686_28_gram607_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_28_gram608_run0 :=
  box27686_28_gram608_run0_eq

def box27686_28_gram608 : Tree 12 := .close 1 0x3174
private theorem box27686_28_gram608_checked : box27686_28_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram607_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram608_run (by decide +kernel)

private def box27686_28_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram607_right.bind (run row27686Orientation.signs 6 0x2173213032102173a0737031))).map Grid.toRows)
private def box27686_28_gram609_run0 : Option (Grid 12) := box27686_28_gram609_run0Rows.map Grid.ofRows
private theorem box27686_28_gram609_run0_eq : (box27686_28_gram607_right.bind (run row27686Orientation.signs 6 0x2173213032102173a0737031)) = box27686_28_gram609_run0 := by decide +kernel

private theorem box27686_28_gram609_run : box27686_28_gram607_right.bind (run row27686Orientation.signs 6 0x2173213032102173a0737031) = box27686_28_gram609_run0 :=
  box27686_28_gram609_run0_eq

private def box27686_28_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram609_run0 0 0 1 10 (127686440819242) false).map Grid.toRows)
private def box27686_28_gram609_left : Option (Grid 12) := box27686_28_gram609_leftRows.map Grid.ofRows
private theorem box27686_28_gram609_left_eq : splitChild? row27686Orientation.signs box27686_28_gram609_run0 0 0 1 10 (127686440819242) false = box27686_28_gram609_left := by decide +kernel

private def box27686_28_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram609_run0 0 0 1 10 (127686440819242) true).map Grid.toRows)
private def box27686_28_gram609_right : Option (Grid 12) := box27686_28_gram609_rightRows.map Grid.ofRows
private theorem box27686_28_gram609_right_eq : splitChild? row27686Orientation.signs box27686_28_gram609_run0 0 0 1 10 (127686440819242) true = box27686_28_gram609_right := by decide +kernel

private def box27686_28_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram609_left.bind (run row27686Orientation.signs 13 0x32102173213032105273217321303210217375a1a03121303210))).map Grid.toRows)
private def box27686_28_gram610_run0 : Option (Grid 12) := box27686_28_gram610_run0Rows.map Grid.ofRows
private theorem box27686_28_gram610_run0_eq : (box27686_28_gram609_left.bind (run row27686Orientation.signs 13 0x32102173213032105273217321303210217375a1a03121303210)) = box27686_28_gram610_run0 := by decide +kernel

private theorem box27686_28_gram610_run : box27686_28_gram609_left.bind (run row27686Orientation.signs 13 0x32102173213032105273217321303210217375a1a03121303210) = box27686_28_gram610_run0 :=
  box27686_28_gram610_run0_eq

private def box27686_28_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram610_run0 0 0 1 7 (-73245712264773) false).map Grid.toRows)
private def box27686_28_gram610_left : Option (Grid 12) := box27686_28_gram610_leftRows.map Grid.ofRows
private theorem box27686_28_gram610_left_eq : splitChild? row27686Orientation.signs box27686_28_gram610_run0 0 0 1 7 (-73245712264773) false = box27686_28_gram610_left := by decide +kernel

private def box27686_28_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram610_run0 0 0 1 7 (-73245712264773) true).map Grid.toRows)
private def box27686_28_gram610_right : Option (Grid 12) := box27686_28_gram610_rightRows.map Grid.ofRows
private theorem box27686_28_gram610_right_eq : splitChild? row27686Orientation.signs box27686_28_gram610_run0 0 0 1 7 (-73245712264773) true = box27686_28_gram610_right := by decide +kernel

private def box27686_28_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram610_left.bind (run row27686Orientation.signs 32 0x219696a561a5a9659265957496a3a693a9539753a6539562965263527532529695629652961061a5957492a3a6939731a94091405273954390436352605296a154715371a941a0415031403161a5a6759574a2735273a6539143635275a1a4715471a37153714371))).map Grid.toRows)
private def box27686_28_gram611_run0 : Option (Grid 12) := box27686_28_gram611_run0Rows.map Grid.ofRows
private theorem box27686_28_gram611_run0_eq : (box27686_28_gram610_left.bind (run row27686Orientation.signs 32 0x219696a561a5a9659265957496a3a693a9539753a6539562965263527532529695629652961061a5957492a3a6939731a94091405273954390436352605296a154715371a941a0415031403161a5a6759574a2735273a6539143635275a1a4715471a37153714371)) = box27686_28_gram611_run0 := by decide +kernel

private def box27686_28_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram611_run0.bind (run row27686Orientation.signs 20 0x219696a561a5a9659265957496a3a693a9539753a6539562965263527532529695629652961061a5))).map Grid.toRows)
private def box27686_28_gram611_run32 : Option (Grid 12) := box27686_28_gram611_run32Rows.map Grid.ofRows
private theorem box27686_28_gram611_run32_eq : (box27686_28_gram611_run0.bind (run row27686Orientation.signs 20 0x219696a561a5a9659265957496a3a693a9539753a6539562965263527532529695629652961061a5)) = box27686_28_gram611_run32 := by decide +kernel

private theorem box27686_28_gram611_run : box27686_28_gram610_left.bind (run row27686Orientation.signs 52 0x219696a561a5a9659265957496a3a693a9539753a6539562965263527532529695629652961061a5957492a3a6939731a94091405273954390436352605296a154715371a941a0415031403161a5a6759574a2735273a6539143635275a1a4715471a37153714371) = box27686_28_gram611_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x219696a561a5a9659265957496a3a693a9539753a6539562965263527532529695629652961061a5957492a3a6939731a94091405273954390436352605296a154715371a941a0415031403161a5a6759574a2735273a6539143635275a1a4715471a37153714371 box27686_28_gram611_run0_eq (box27686_28_gram611_run32_eq)

def box27686_28_gram611 : Tree 12 := .close 52 0x219696a561a5a9659265957496a3a693a9539753a6539562965263527532529695629652961061a5957492a3a6939731a94091405273954390436352605296a154715371a941a0415031403161a5a6759574a2735273a6539143635275a1a4715471a37153714371
private theorem box27686_28_gram611_checked : box27686_28_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram610_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram611_run (by decide +kernel)

private def box27686_28_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram610_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a6935273a9539753956296526352a621a94096103210957492a390a3a27352732173954361526052547153719741a0315021a94021303210a974957452732173a073914375a1a471a371437197317031))).map Grid.toRows)
private def box27686_28_gram612_run0 : Option (Grid 12) := box27686_28_gram612_run0Rows.map Grid.ofRows
private theorem box27686_28_gram612_run0_eq : (box27686_28_gram610_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a6935273a9539753956296526352a621a94096103210957492a390a3a27352732173954361526052547153719741a0315021a94021303210a974957452732173a073914375a1a471a371437197317031)) = box27686_28_gram612_run0 := by decide +kernel

private def box27686_28_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram612_run0.bind (run row27686Orientation.signs 12 0x529696a5957492a3a6935273a9539753956296526352a621))).map Grid.toRows)
private def box27686_28_gram612_run32 : Option (Grid 12) := box27686_28_gram612_run32Rows.map Grid.ofRows
private theorem box27686_28_gram612_run32_eq : (box27686_28_gram612_run0.bind (run row27686Orientation.signs 12 0x529696a5957492a3a6935273a9539753956296526352a621)) = box27686_28_gram612_run32 := by decide +kernel

private theorem box27686_28_gram612_run : box27686_28_gram610_right.bind (run row27686Orientation.signs 44 0x529696a5957492a3a6935273a9539753956296526352a621a94096103210957492a390a3a27352732173954361526052547153719741a0315021a94021303210a974957452732173a073914375a1a471a371437197317031) = box27686_28_gram612_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x529696a5957492a3a6935273a9539753956296526352a621a94096103210957492a390a3a27352732173954361526052547153719741a0315021a94021303210a974957452732173a073914375a1a471a371437197317031 box27686_28_gram612_run0_eq (box27686_28_gram612_run32_eq)

def box27686_28_gram612 : Tree 12 := .close 44 0x529696a5957492a3a6935273a9539753956296526352a621a94096103210957492a390a3a27352732173954361526052547153719741a0315021a94021303210a974957452732173a073914375a1a471a371437197317031
private theorem box27686_28_gram612_checked : box27686_28_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram610_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram612_run (by decide +kernel)

def box27686_28_gram610 : Tree 12 := .split 13 0x32102173213032105273217321303210217375a1a03121303210 1 7 (-73245712264773) box27686_28_gram611 box27686_28_gram612
private theorem box27686_28_gram610_checked : box27686_28_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram609_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram610_run box27686_28_gram610_left_eq box27686_28_gram610_right_eq box27686_28_gram611_checked box27686_28_gram612_checked

private def box27686_28_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram609_right.bind (run row27686Orientation.signs 25 0xa9409140957490a39731a94090a3a94090a3527360525371a031a9403210a97452732173507375a1a471a371a03121303210))).map Grid.toRows)
private def box27686_28_gram613_run0 : Option (Grid 12) := box27686_28_gram613_run0Rows.map Grid.ofRows
private theorem box27686_28_gram613_run0_eq : (box27686_28_gram609_right.bind (run row27686Orientation.signs 25 0xa9409140957490a39731a94090a3a94090a3527360525371a031a9403210a97452732173507375a1a471a371a03121303210)) = box27686_28_gram613_run0 := by decide +kernel

private theorem box27686_28_gram613_run : box27686_28_gram609_right.bind (run row27686Orientation.signs 25 0xa9409140957490a39731a94090a3a94090a3527360525371a031a9403210a97452732173507375a1a471a371a03121303210) = box27686_28_gram613_run0 :=
  box27686_28_gram613_run0_eq

private def box27686_28_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram613_run0 0 0 1 7 (-73245712264773) false).map Grid.toRows)
private def box27686_28_gram613_left : Option (Grid 12) := box27686_28_gram613_leftRows.map Grid.ofRows
private theorem box27686_28_gram613_left_eq : splitChild? row27686Orientation.signs box27686_28_gram613_run0 0 0 1 7 (-73245712264773) false = box27686_28_gram613_left := by decide +kernel

private def box27686_28_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram613_run0 0 0 1 7 (-73245712264773) true).map Grid.toRows)
private def box27686_28_gram613_right : Option (Grid 12) := box27686_28_gram613_rightRows.map Grid.ofRows
private theorem box27686_28_gram613_right_eq : splitChild? row27686Orientation.signs box27686_28_gram613_run0 0 0 1 7 (-73245712264773) true = box27686_28_gram613_right := by decide +kernel

private def box27686_28_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram613_left.bind (run row27686Orientation.signs 31 0x529696a592a3a693a95395439562965263525471a621a940961061a5957492a3a2735273a073a65395439143635275a1a4715471a3715371437197417031))).map Grid.toRows)
private def box27686_28_gram614_run0 : Option (Grid 12) := box27686_28_gram614_run0Rows.map Grid.ofRows
private theorem box27686_28_gram614_run0_eq : (box27686_28_gram613_left.bind (run row27686Orientation.signs 31 0x529696a592a3a693a95395439562965263525471a621a940961061a5957492a3a2735273a073a65395439143635275a1a4715471a3715371437197417031)) = box27686_28_gram614_run0 := by decide +kernel

private theorem box27686_28_gram614_run : box27686_28_gram613_left.bind (run row27686Orientation.signs 31 0x529696a592a3a693a95395439562965263525471a621a940961061a5957492a3a2735273a073a65395439143635275a1a4715471a3715371437197417031) = box27686_28_gram614_run0 :=
  box27686_28_gram614_run0_eq

def box27686_28_gram614 : Tree 12 := .close 31 0x529696a592a3a693a95395439562965263525471a621a940961061a5957492a3a2735273a073a65395439143635275a1a4715471a3715371437197417031
private theorem box27686_28_gram614_checked : box27686_28_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram613_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram614_run (by decide +kernel)

private def box27686_28_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram613_right.bind (run row27686Orientation.signs 32 0x9265957496a392a3a6935273a953975395629652635254715371a6216321a94021309610321061a5957492a3a27352732173a65395439143635275a154a1a4715471a37153714371))).map Grid.toRows)
private def box27686_28_gram615_run0 : Option (Grid 12) := box27686_28_gram615_run0Rows.map Grid.ofRows
private theorem box27686_28_gram615_run0_eq : (box27686_28_gram613_right.bind (run row27686Orientation.signs 32 0x9265957496a392a3a6935273a953975395629652635254715371a6216321a94021309610321061a5957492a3a27352732173a65395439143635275a154a1a4715471a37153714371)) = box27686_28_gram615_run0 := by decide +kernel

private def box27686_28_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram615_run0.bind (run row27686Orientation.signs 4 0x9265957496a392a3))).map Grid.toRows)
private def box27686_28_gram615_run32 : Option (Grid 12) := box27686_28_gram615_run32Rows.map Grid.ofRows
private theorem box27686_28_gram615_run32_eq : (box27686_28_gram615_run0.bind (run row27686Orientation.signs 4 0x9265957496a392a3)) = box27686_28_gram615_run32 := by decide +kernel

private theorem box27686_28_gram615_run : box27686_28_gram613_right.bind (run row27686Orientation.signs 36 0x9265957496a392a3a6935273a953975395629652635254715371a6216321a94021309610321061a5957492a3a27352732173a65395439143635275a154a1a4715471a37153714371) = box27686_28_gram615_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9265957496a392a3a6935273a953975395629652635254715371a6216321a94021309610321061a5957492a3a27352732173a65395439143635275a154a1a4715471a37153714371 box27686_28_gram615_run0_eq (box27686_28_gram615_run32_eq)

def box27686_28_gram615 : Tree 12 := .close 36 0x9265957496a392a3a6935273a953975395629652635254715371a6216321a94021309610321061a5957492a3a27352732173a65395439143635275a154a1a4715471a37153714371
private theorem box27686_28_gram615_checked : box27686_28_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram613_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram615_run (by decide +kernel)

def box27686_28_gram613 : Tree 12 := .split 25 0xa9409140957490a39731a94090a3a94090a3527360525371a031a9403210a97452732173507375a1a471a371a03121303210 1 7 (-73245712264773) box27686_28_gram614 box27686_28_gram615
private theorem box27686_28_gram613_checked : box27686_28_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram609_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram613_run box27686_28_gram613_left_eq box27686_28_gram613_right_eq box27686_28_gram614_checked box27686_28_gram615_checked

def box27686_28_gram609 : Tree 12 := .split 6 0x2173213032102173a0737031 1 10 (127686440819242) box27686_28_gram610 box27686_28_gram613
private theorem box27686_28_gram609_checked : box27686_28_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram607_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram609_run box27686_28_gram609_left_eq box27686_28_gram609_right_eq box27686_28_gram610_checked box27686_28_gram613_checked

def box27686_28_gram607 : Tree 12 := .split 4 0x9140403143716320 3 7 (-37664449088306) box27686_28_gram608 box27686_28_gram609
private theorem box27686_28_gram607_checked : box27686_28_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram606_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram607_run box27686_28_gram607_left_eq box27686_28_gram607_right_eq box27686_28_gram608_checked box27686_28_gram609_checked

private def box27686_28_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram606_right.bind (run row27686Orientation.signs 5 0x73212130321021737321))).map Grid.toRows)
private def box27686_28_gram616_run0 : Option (Grid 12) := box27686_28_gram616_run0Rows.map Grid.ofRows
private theorem box27686_28_gram616_run0_eq : (box27686_28_gram606_right.bind (run row27686Orientation.signs 5 0x73212130321021737321)) = box27686_28_gram616_run0 := by decide +kernel

private theorem box27686_28_gram616_run : box27686_28_gram606_right.bind (run row27686Orientation.signs 5 0x73212130321021737321) = box27686_28_gram616_run0 :=
  box27686_28_gram616_run0_eq

def box27686_28_gram616 : Tree 12 := .close 5 0x73212130321021737321
private theorem box27686_28_gram616_checked : box27686_28_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram606_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram616_run (by decide +kernel)

def box27686_28_gram606 : Tree 12 := .split 2 0x437554a1 1 7 (-64579616628754) box27686_28_gram607 box27686_28_gram616
private theorem box27686_28_gram606_checked : box27686_28_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram606_run box27686_28_gram606_left_eq box27686_28_gram606_right_eq box27686_28_gram607_checked box27686_28_gram616_checked

private def box27686_28_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram605_right.bind (run row27686Orientation.signs 32 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371537197414231a0317031a621632192a032a06450a940914021306310321042a740a764a575a392a352a390a350a3a2735273a1732173a0735073a953a943954391436152605273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210))).map Grid.toRows)
private def box27686_28_gram617_run0 : Option (Grid 12) := box27686_28_gram617_run0Rows.map Grid.ofRows
private theorem box27686_28_gram617_run0_eq : (box27686_28_gram605_right.bind (run row27686Orientation.signs 32 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371537197414231a0317031a621632192a032a06450a940914021306310321042a740a764a575a392a352a390a350a3a2735273a1732173a0735073a953a943954391436152605273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210)) = box27686_28_gram617_run0 := by decide +kernel

private def box27686_28_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram617_run0.bind (run row27686Orientation.signs 32 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371537197414231a0317031a621632192a032a06450a940914021306310321042a740a764a575a392a352a390a350a3a2735273a1732173a0735073a953a9439543))).map Grid.toRows)
private def box27686_28_gram617_run32 : Option (Grid 12) := box27686_28_gram617_run32Rows.map Grid.ofRows
private theorem box27686_28_gram617_run32_eq : (box27686_28_gram617_run0.bind (run row27686Orientation.signs 32 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371537197414231a0317031a621632192a032a06450a940914021306310321042a740a764a575a392a352a390a350a3a2735273a1732173a0735073a953a9439543)) = box27686_28_gram617_run32 := by decide +kernel

private def box27686_28_gram617_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram617_run32.bind (run row27686Orientation.signs 18 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371))).map Grid.toRows)
private def box27686_28_gram617_run64 : Option (Grid 12) := box27686_28_gram617_run64Rows.map Grid.ofRows
private theorem box27686_28_gram617_run64_eq : (box27686_28_gram617_run32.bind (run row27686Orientation.signs 18 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371)) = box27686_28_gram617_run64 := by decide +kernel

private theorem box27686_28_gram617_run : box27686_28_gram605_right.bind (run row27686Orientation.signs 82 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371537197414231a0317031a621632192a032a06450a940914021306310321042a740a764a575a392a352a390a350a3a2735273a1732173a0735073a953a943954391436152605273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210) = box27686_28_gram617_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371537197414231a0317031a621632192a032a06450a940914021306310321042a740a764a575a392a352a390a350a3a2735273a1732173a0735073a953a943954391436152605273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210 box27686_28_gram617_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371537197414231a0317031a621632192a032a06450a940914021306310321042a740a764a575a392a352a390a350a3a2735273a1732173a0735073a953a9439543 box27686_28_gram617_run32_eq (box27686_28_gram617_run64_eq))

def box27686_28_gram617 : Tree 12 := .close 82 0x753232a0529696a5957475a392a3a693a273a07395436352964264a173a1a4715471a371537197414231a0317031a621632192a032a06450a940914021306310321042a740a764a575a392a352a390a350a3a2735273a1732173a0735073a953a943954391436152605273a1a4715471a37153714371a03170315021213032104375957475a352a371a3a2735273a1732173713275a154a173a1a3715371973121303210
private theorem box27686_28_gram617_checked : box27686_28_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram605_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram617_run (by decide +kernel)

def box27686_28_gram605 : Tree 12 := .split 38 0x75a3a1732173713253712130321075a321737132a37153712130321021737132213032102173213032102173213032102173923021303210217321303210217375a132702130703270313270 1 10 (136411348614611) box27686_28_gram606 box27686_28_gram617
private theorem box27686_28_gram605_checked : box27686_28_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram603_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram605_run box27686_28_gram605_left_eq box27686_28_gram605_right_eq box27686_28_gram606_checked box27686_28_gram617_checked

def box27686_28_gram603 : Tree 12 := .split 1 0xa471 3 7 (-49237297931367) box27686_28_gram604 box27686_28_gram605
theorem box27686_28_gram603_checked : box27686_28_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram563_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram603_run box27686_28_gram603_left_eq box27686_28_gram603_right_eq box27686_28_gram604_checked box27686_28_gram605_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
