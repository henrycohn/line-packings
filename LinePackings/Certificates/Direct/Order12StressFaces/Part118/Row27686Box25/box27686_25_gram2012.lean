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
private def box27686_25_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2011_left.bind (run row27686Orientation.signs 15 0x61a5a653765363523210527321736372321043a775a32173a37153712130))).map Grid.toRows)
private def box27686_25_gram2012_run0 : Option (Grid 12) := box27686_25_gram2012_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2012_run0_eq : (box27686_25_gram2011_left.bind (run row27686Orientation.signs 15 0x61a5a653765363523210527321736372321043a775a32173a37153712130)) = box27686_25_gram2012_run0 := by decide +kernel

private theorem box27686_25_gram2012_run : box27686_25_gram2011_left.bind (run row27686Orientation.signs 15 0x61a5a653765363523210527321736372321043a775a32173a37153712130) = box27686_25_gram2012_run0 :=
  box27686_25_gram2012_run0_eq

private def box27686_25_gram2012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2012_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram2012_left : Option (Grid 12) := box27686_25_gram2012_leftRows.map Grid.ofRows
private theorem box27686_25_gram2012_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2012_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram2012_left := by decide +kernel

private def box27686_25_gram2012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2012_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram2012_right : Option (Grid 12) := box27686_25_gram2012_rightRows.map Grid.ofRows
private theorem box27686_25_gram2012_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2012_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram2012_right := by decide +kernel

private def box27686_25_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2012_left.bind (run row27686Orientation.signs 15 0x2173762132a09140a2732173403132a0a273a073a072a371637143717031))).map Grid.toRows)
private def box27686_25_gram2013_run0 : Option (Grid 12) := box27686_25_gram2013_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2013_run0_eq : (box27686_25_gram2012_left.bind (run row27686Orientation.signs 15 0x2173762132a09140a2732173403132a0a273a073a072a371637143717031)) = box27686_25_gram2013_run0 := by decide +kernel

private theorem box27686_25_gram2013_run : box27686_25_gram2012_left.bind (run row27686Orientation.signs 15 0x2173762132a09140a2732173403132a0a273a073a072a371637143717031) = box27686_25_gram2013_run0 :=
  box27686_25_gram2013_run0_eq

private def box27686_25_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2013_run0 0 0 1 10 (150816105435593) false).map Grid.toRows)
private def box27686_25_gram2013_left : Option (Grid 12) := box27686_25_gram2013_leftRows.map Grid.ofRows
private theorem box27686_25_gram2013_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2013_run0 0 0 1 10 (150816105435593) false = box27686_25_gram2013_left := by decide +kernel

private def box27686_25_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2013_run0 0 0 1 10 (150816105435593) true).map Grid.toRows)
private def box27686_25_gram2013_right : Option (Grid 12) := box27686_25_gram2013_rightRows.map Grid.ofRows
private theorem box27686_25_gram2013_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2013_run0 0 0 1 10 (150816105435593) true = box27686_25_gram2013_right := by decide +kernel

private def box27686_25_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2013_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_25_gram2014_run0 : Option (Grid 12) := box27686_25_gram2014_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2014_run0_eq : (box27686_25_gram2013_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram2014_run0 := by decide +kernel

private theorem box27686_25_gram2014_run : box27686_25_gram2013_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram2014_run0 :=
  box27686_25_gram2014_run0_eq

private def box27686_25_gram2014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2014_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram2014_left : Option (Grid 12) := box27686_25_gram2014_leftRows.map Grid.ofRows
private theorem box27686_25_gram2014_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2014_run0 0 0 3 7 (49200994107061) false = box27686_25_gram2014_left := by decide +kernel

private def box27686_25_gram2014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2014_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram2014_right : Option (Grid 12) := box27686_25_gram2014_rightRows.map Grid.ofRows
private theorem box27686_25_gram2014_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2014_run0 0 0 3 7 (49200994107061) true = box27686_25_gram2014_right := by decide +kernel

private def box27686_25_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2014_left.bind (run row27686Orientation.signs 32 0x862161a5a621217382a132a0914061a575a390a38573a27382738173217387a1537132a0a94090a3a273817387a14031a62132a0a940957487a375a3a273a0739143a072a3715371437197317031))).map Grid.toRows)
private def box27686_25_gram2015_run0 : Option (Grid 12) := box27686_25_gram2015_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2015_run0_eq : (box27686_25_gram2014_left.bind (run row27686Orientation.signs 32 0x862161a5a621217382a132a0914061a575a390a38573a27382738173217387a1537132a0a94090a3a273817387a14031a62132a0a940957487a375a3a273a0739143a072a3715371437197317031)) = box27686_25_gram2015_run0 := by decide +kernel

private def box27686_25_gram2015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2015_run0.bind (run row27686Orientation.signs 7 0x862161a5a621217382a132a09140))).map Grid.toRows)
private def box27686_25_gram2015_run32 : Option (Grid 12) := box27686_25_gram2015_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2015_run32_eq : (box27686_25_gram2015_run0.bind (run row27686Orientation.signs 7 0x862161a5a621217382a132a09140)) = box27686_25_gram2015_run32 := by decide +kernel

private theorem box27686_25_gram2015_run : box27686_25_gram2014_left.bind (run row27686Orientation.signs 39 0x862161a5a621217382a132a0914061a575a390a38573a27382738173217387a1537132a0a94090a3a273817387a14031a62132a0a940957487a375a3a273a0739143a072a3715371437197317031) = box27686_25_gram2015_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x862161a5a621217382a132a0914061a575a390a38573a27382738173217387a1537132a0a94090a3a273817387a14031a62132a0a940957487a375a3a273a0739143a072a3715371437197317031 box27686_25_gram2015_run0_eq (box27686_25_gram2015_run32_eq)

private def box27686_25_gram2015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2015_run32 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram2015_left : Option (Grid 12) := box27686_25_gram2015_leftRows.map Grid.ofRows
private theorem box27686_25_gram2015_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2015_run32 0 0 1 7 (-44146443623975) false = box27686_25_gram2015_left := by decide +kernel

private def box27686_25_gram2015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2015_run32 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram2015_right : Option (Grid 12) := box27686_25_gram2015_rightRows.map Grid.ofRows
private theorem box27686_25_gram2015_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2015_run32 0 0 1 7 (-44146443623975) true = box27686_25_gram2015_right := by decide +kernel

private def box27686_25_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2015_left.bind (run row27686Orientation.signs 20 0x63b996b8b39898b696719731862186b998b621739853954391439671547163715371437197317621))).map Grid.toRows)
private def box27686_25_gram2016_run0 : Option (Grid 12) := box27686_25_gram2016_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2016_run0_eq : (box27686_25_gram2015_left.bind (run row27686Orientation.signs 20 0x63b996b8b39898b696719731862186b998b621739853954391439671547163715371437197317621)) = box27686_25_gram2016_run0 := by decide +kernel

private theorem box27686_25_gram2016_run : box27686_25_gram2015_left.bind (run row27686Orientation.signs 20 0x63b996b8b39898b696719731862186b998b621739853954391439671547163715371437197317621) = box27686_25_gram2016_run0 :=
  box27686_25_gram2016_run0_eq

def box27686_25_gram2016 : Tree 12 := .close 20 0x63b996b8b39898b696719731862186b998b621739853954391439671547163715371437197317621
private theorem box27686_25_gram2016_checked : box27686_25_gram2016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2015_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2016_run (by decide +kernel)

private def box27686_25_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2015_right.bind (run row27686Orientation.signs 32 0x632132a063b996b8b39898b6617575a3a2732173a07398539543967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621))).map Grid.toRows)
private def box27686_25_gram2017_run0 : Option (Grid 12) := box27686_25_gram2017_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2017_run0_eq : (box27686_25_gram2015_right.bind (run row27686Orientation.signs 32 0x632132a063b996b8b39898b6617575a3a2732173a07398539543967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621)) = box27686_25_gram2017_run0 := by decide +kernel

private def box27686_25_gram2017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2017_run0.bind (run row27686Orientation.signs 13 0x632132a063b996b8b39898b6617575a3a2732173a07398539543))).map Grid.toRows)
private def box27686_25_gram2017_run32 : Option (Grid 12) := box27686_25_gram2017_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2017_run32_eq : (box27686_25_gram2017_run0.bind (run row27686Orientation.signs 13 0x632132a063b996b8b39898b6617575a3a2732173a07398539543)) = box27686_25_gram2017_run32 := by decide +kernel

private theorem box27686_25_gram2017_run : box27686_25_gram2015_right.bind (run row27686Orientation.signs 45 0x632132a063b996b8b39898b6617575a3a2732173a07398539543967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621) = box27686_25_gram2017_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x632132a063b996b8b39898b6617575a3a2732173a07398539543967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621 box27686_25_gram2017_run0_eq (box27686_25_gram2017_run32_eq)

def box27686_25_gram2017 : Tree 12 := .close 45 0x632132a063b996b8b39898b6617575a3a2732173a07398539543967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621
private theorem box27686_25_gram2017_checked : box27686_25_gram2017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2015_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2017_run (by decide +kernel)

def box27686_25_gram2015 : Tree 12 := .split 39 0x862161a5a621217382a132a0914061a575a390a38573a27382738173217387a1537132a0a94090a3a273817387a14031a62132a0a940957487a375a3a273a0739143a072a3715371437197317031 1 7 (-44146443623975) box27686_25_gram2016 box27686_25_gram2017
private theorem box27686_25_gram2015_checked : box27686_25_gram2015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2014_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2015_run box27686_25_gram2015_left_eq box27686_25_gram2015_right_eq box27686_25_gram2016_checked box27686_25_gram2017_checked

private def box27686_25_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2014_right.bind (run row27686Orientation.signs 32 0x862132a0914061a5a62190a38573a27382738173217332a0a940a273a07387a182a17051403132a06175957487a3a2732173a07350739143a072a3715371437197317031))).map Grid.toRows)
private def box27686_25_gram2018_run0 : Option (Grid 12) := box27686_25_gram2018_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2018_run0_eq : (box27686_25_gram2014_right.bind (run row27686Orientation.signs 32 0x862132a0914061a5a62190a38573a27382738173217332a0a940a273a07387a182a17051403132a06175957487a3a2732173a07350739143a072a3715371437197317031)) = box27686_25_gram2018_run0 := by decide +kernel

private def box27686_25_gram2018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2018_run0.bind (run row27686Orientation.signs 2 0x862132a0))).map Grid.toRows)
private def box27686_25_gram2018_run32 : Option (Grid 12) := box27686_25_gram2018_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2018_run32_eq : (box27686_25_gram2018_run0.bind (run row27686Orientation.signs 2 0x862132a0)) = box27686_25_gram2018_run32 := by decide +kernel

private theorem box27686_25_gram2018_run : box27686_25_gram2014_right.bind (run row27686Orientation.signs 34 0x862132a0914061a5a62190a38573a27382738173217332a0a940a273a07387a182a17051403132a06175957487a3a2732173a07350739143a072a3715371437197317031) = box27686_25_gram2018_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862132a0914061a5a62190a38573a27382738173217332a0a940a273a07387a182a17051403132a06175957487a3a2732173a07350739143a072a3715371437197317031 box27686_25_gram2018_run0_eq (box27686_25_gram2018_run32_eq)

private def box27686_25_gram2018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2018_run32 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram2018_left : Option (Grid 12) := box27686_25_gram2018_leftRows.map Grid.ofRows
private theorem box27686_25_gram2018_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2018_run32 0 0 1 7 (-44146443623975) false = box27686_25_gram2018_left := by decide +kernel

private def box27686_25_gram2018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2018_run32 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram2018_right : Option (Grid 12) := box27686_25_gram2018_rightRows.map Grid.ofRows
private theorem box27686_25_gram2018_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2018_run32 0 0 1 7 (-44146443623975) true = box27686_25_gram2018_right := by decide +kernel

private def box27686_25_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2018_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b66375967197318621762186b998b6217398539543914375a1967154715371437197317621))).map Grid.toRows)
private def box27686_25_gram2019_run0 : Option (Grid 12) := box27686_25_gram2019_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2019_run0_eq : (box27686_25_gram2018_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b66375967197318621762186b998b6217398539543914375a1967154715371437197317621)) = box27686_25_gram2019_run0 := by decide +kernel

private theorem box27686_25_gram2019_run : box27686_25_gram2018_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b66375967197318621762186b998b6217398539543914375a1967154715371437197317621) = box27686_25_gram2019_run0 :=
  box27686_25_gram2019_run0_eq

def box27686_25_gram2019 : Tree 12 := .close 22 0x63b996b8b39898b66375967197318621762186b998b6217398539543914375a1967154715371437197317621
private theorem box27686_25_gram2019_checked : box27686_25_gram2019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2018_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2019_run (by decide +kernel)

private def box27686_25_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2018_right.bind (run row27686Orientation.signs 32 0x76535362763263715371762132a063b996b8b39898b6617575a3a27352732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621))).map Grid.toRows)
private def box27686_25_gram2020_run0 : Option (Grid 12) := box27686_25_gram2020_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2020_run0_eq : (box27686_25_gram2018_right.bind (run row27686Orientation.signs 32 0x76535362763263715371762132a063b996b8b39898b6617575a3a27352732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621)) = box27686_25_gram2020_run0 := by decide +kernel

private def box27686_25_gram2020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2020_run0.bind (run row27686Orientation.signs 20 0x76535362763263715371762132a063b996b8b39898b6617575a3a27352732173a07398539543a372))).map Grid.toRows)
private def box27686_25_gram2020_run32 : Option (Grid 12) := box27686_25_gram2020_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2020_run32_eq : (box27686_25_gram2020_run0.bind (run row27686Orientation.signs 20 0x76535362763263715371762132a063b996b8b39898b6617575a3a27352732173a07398539543a372)) = box27686_25_gram2020_run32 := by decide +kernel

private theorem box27686_25_gram2020_run : box27686_25_gram2018_right.bind (run row27686Orientation.signs 52 0x76535362763263715371762132a063b996b8b39898b6617575a3a27352732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621) = box27686_25_gram2020_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x76535362763263715371762132a063b996b8b39898b6617575a3a27352732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621 box27686_25_gram2020_run0_eq (box27686_25_gram2020_run32_eq)

def box27686_25_gram2020 : Tree 12 := .close 52 0x76535362763263715371762132a063b996b8b39898b6617575a3a27352732173a07398539543a372967154715371705197318621762132a086b998b6617575a38573a27381732173a0735073985395439143a07287a175a196715471a37153714371973170317621
private theorem box27686_25_gram2020_checked : box27686_25_gram2020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2018_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2020_run (by decide +kernel)

def box27686_25_gram2018 : Tree 12 := .split 34 0x862132a0914061a5a62190a38573a27382738173217332a0a940a273a07387a182a17051403132a06175957487a3a2732173a07350739143a072a3715371437197317031 1 7 (-44146443623975) box27686_25_gram2019 box27686_25_gram2020
private theorem box27686_25_gram2018_checked : box27686_25_gram2018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2014_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2018_run box27686_25_gram2018_left_eq box27686_25_gram2018_right_eq box27686_25_gram2019_checked box27686_25_gram2020_checked

def box27686_25_gram2014 : Tree 12 := .split 1 0x75a1 3 7 (49200994107061) box27686_25_gram2015 box27686_25_gram2018
private theorem box27686_25_gram2014_checked : box27686_25_gram2014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2013_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2014_run box27686_25_gram2014_left_eq box27686_25_gram2014_right_eq box27686_25_gram2015_checked box27686_25_gram2018_checked

private def box27686_25_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2013_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273b781b5715371a6218621632132a0a940984086b963b921a798b661a596a390a3b193a2738273217381a2a6218621632132a0a940984084a781a721a76175b794b384b18497a375a391a390a380a3a27382732173914387a15371a0314031762132a0a94084a743a781a721a7617587a375a3b783a27387a180a1a471a371a031))).map Grid.toRows)
private def box27686_25_gram2021_run0 : Option (Grid 12) := box27686_25_gram2021_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2021_run0_eq : (box27686_25_gram2013_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273b781b5715371a6218621632132a0a940984086b963b921a798b661a596a390a3b193a2738273217381a2a6218621632132a0a940984084a781a721a76175b794b384b18497a375a391a390a380a3a27382732173914387a15371a0314031762132a0a94084a743a781a721a7617587a375a3b783a27387a180a1a471a371a031)) = box27686_25_gram2021_run0 := by decide +kernel

private def box27686_25_gram2021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2021_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273b781b5715371a6218621632132a0a940984086b963b921a798b661a596a390a3b193a2738273217381a2a6218621632132a0a940984084a781a721a76175b794))).map Grid.toRows)
private def box27686_25_gram2021_run32 : Option (Grid 12) := box27686_25_gram2021_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2021_run32_eq : (box27686_25_gram2021_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273b781b5715371a6218621632132a0a940984086b963b921a798b661a596a390a3b193a2738273217381a2a6218621632132a0a940984084a781a721a76175b794)) = box27686_25_gram2021_run32 := by decide +kernel

private def box27686_25_gram2021_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2021_run32.bind (run row27686Orientation.signs 27 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273))).map Grid.toRows)
private def box27686_25_gram2021_run64 : Option (Grid 12) := box27686_25_gram2021_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2021_run64_eq : (box27686_25_gram2021_run32.bind (run row27686Orientation.signs 27 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273)) = box27686_25_gram2021_run64 := by decide +kernel

private theorem box27686_25_gram2021_run : box27686_25_gram2013_right.bind (run row27686Orientation.signs 91 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273b781b5715371a6218621632132a0a940984086b963b921a798b661a596a390a3b193a2738273217381a2a6218621632132a0a940984084a781a721a76175b794b384b18497a375a391a390a380a3a27382732173914387a15371a0314031762132a0a94084a743a781a721a7617587a375a3b783a27387a180a1a471a371a031) = box27686_25_gram2021_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273b781b5715371a6218621632132a0a940984086b963b921a798b661a596a390a3b193a2738273217381a2a6218621632132a0a940984084a781a721a76175b794b384b18497a375a391a390a380a3a27382732173914387a15371a0314031762132a0a94084a743a781a721a7617587a375a3b783a27387a180a1a471a371a031 box27686_25_gram2021_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273b781b5715371a6218621632132a0a940984086b963b921a798b661a596a390a3b193a2738273217381a2a6218621632132a0a940984084a781a721a76175b794 box27686_25_gram2021_run32_eq (box27686_25_gram2021_run64_eq))

def box27686_25_gram2021 : Tree 12 := .close 91 0x61b8b19898b681b6b17661a596a3b193a653a6327632b78186216321984086b963b996b898b661a5b375b17596a375a391a390a38273b781b5715371a6218621632132a0a940984086b963b921a798b661a596a390a3b193a2738273217381a2a6218621632132a0a940984084a781a721a76175b794b384b18497a375a391a390a380a3a27382732173914387a15371a0314031762132a0a94084a743a781a721a7617587a375a3b783a27387a180a1a471a371a031
private theorem box27686_25_gram2021_checked : box27686_25_gram2021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2013_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2021_run (by decide +kernel)

def box27686_25_gram2013 : Tree 12 := .split 15 0x2173762132a09140a2732173403132a0a273a073a072a371637143717031 1 10 (150816105435593) box27686_25_gram2014 box27686_25_gram2021
private theorem box27686_25_gram2013_checked : box27686_25_gram2013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2012_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2013_run box27686_25_gram2013_left_eq box27686_25_gram2013_right_eq box27686_25_gram2014_checked box27686_25_gram2021_checked

private def box27686_25_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2012_right.bind (run row27686Orientation.signs 32 0x967153719731762132a0a940213042a721a761759574a17475a3a27382739143a0314031762132a09740213043a787a3a2732173a072a4715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram2022_run0 : Option (Grid 12) := box27686_25_gram2022_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2022_run0_eq : (box27686_25_gram2012_right.bind (run row27686Orientation.signs 32 0x967153719731762132a0a940213042a721a761759574a17475a3a27382739143a0314031762132a09740213043a787a3a2732173a072a4715471a371537143717031)) = box27686_25_gram2022_run0 := by decide +kernel

private def box27686_25_gram2022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2022_run0.bind (run row27686Orientation.signs 1 0x9671))).map Grid.toRows)
private def box27686_25_gram2022_run32 : Option (Grid 12) := box27686_25_gram2022_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2022_run32_eq : (box27686_25_gram2022_run0.bind (run row27686Orientation.signs 1 0x9671)) = box27686_25_gram2022_run32 := by decide +kernel

private theorem box27686_25_gram2022_run : box27686_25_gram2012_right.bind (run row27686Orientation.signs 33 0x967153719731762132a0a940213042a721a761759574a17475a3a27382739143a0314031762132a09740213043a787a3a2732173a072a4715471a371537143717031) = box27686_25_gram2022_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x967153719731762132a0a940213042a721a761759574a17475a3a27382739143a0314031762132a09740213043a787a3a2732173a072a4715471a371537143717031 box27686_25_gram2022_run0_eq (box27686_25_gram2022_run32_eq)

private def box27686_25_gram2022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2022_run32 0 0 1 10 (147652229494704) false).map Grid.toRows)
private def box27686_25_gram2022_left : Option (Grid 12) := box27686_25_gram2022_leftRows.map Grid.ofRows
private theorem box27686_25_gram2022_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2022_run32 0 0 1 10 (147652229494704) false = box27686_25_gram2022_left := by decide +kernel

private def box27686_25_gram2022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2022_run32 0 0 1 10 (147652229494704) true).map Grid.toRows)
private def box27686_25_gram2022_right : Option (Grid 12) := box27686_25_gram2022_rightRows.map Grid.ofRows
private theorem box27686_25_gram2022_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2022_run32 0 0 1 10 (147652229494704) true = box27686_25_gram2022_right := by decide +kernel

private def box27686_25_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2022_left.bind (run row27686Orientation.signs 24 0xb193a27332a084a7b16287a1213021a76175b794b384a273817387a1534132a084a78173954387a175a154a1a471a031))).map Grid.toRows)
private def box27686_25_gram2023_run0 : Option (Grid 12) := box27686_25_gram2023_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2023_run0_eq : (box27686_25_gram2022_left.bind (run row27686Orientation.signs 24 0xb193a27332a084a7b16287a1213021a76175b794b384a273817387a1534132a084a78173954387a175a154a1a471a031)) = box27686_25_gram2023_run0 := by decide +kernel

private theorem box27686_25_gram2023_run : box27686_25_gram2022_left.bind (run row27686Orientation.signs 24 0xb193a27332a084a7b16287a1213021a76175b794b384a273817387a1534132a084a78173954387a175a154a1a471a031) = box27686_25_gram2023_run0 :=
  box27686_25_gram2023_run0_eq

private def box27686_25_gram2023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2023_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram2023_left : Option (Grid 12) := box27686_25_gram2023_leftRows.map Grid.ofRows
private theorem box27686_25_gram2023_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2023_run0 0 0 3 7 (49200994107061) false = box27686_25_gram2023_left := by decide +kernel

private def box27686_25_gram2023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2023_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram2023_right : Option (Grid 12) := box27686_25_gram2023_rightRows.map Grid.ofRows
private theorem box27686_25_gram2023_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2023_run0 0 0 3 7 (49200994107061) true = box27686_25_gram2023_right := by decide +kernel

private def box27686_25_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2023_left.bind (run row27686Orientation.signs 32 0xb76276b1b781b281b761b176b1756175b79475a3b193827381739753914382a1b781b5715371762143a7b794b384957487a375a3817321739753b781a37153719731))).map Grid.toRows)
private def box27686_25_gram2024_run0 : Option (Grid 12) := box27686_25_gram2024_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2024_run0_eq : (box27686_25_gram2023_left.bind (run row27686Orientation.signs 32 0xb76276b1b781b281b761b176b1756175b79475a3b193827381739753914382a1b781b5715371762143a7b794b384957487a375a3817321739753b781a37153719731)) = box27686_25_gram2024_run0 := by decide +kernel

private def box27686_25_gram2024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2024_run0.bind (run row27686Orientation.signs 1 0xb762))).map Grid.toRows)
private def box27686_25_gram2024_run32 : Option (Grid 12) := box27686_25_gram2024_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2024_run32_eq : (box27686_25_gram2024_run0.bind (run row27686Orientation.signs 1 0xb762)) = box27686_25_gram2024_run32 := by decide +kernel

private theorem box27686_25_gram2024_run : box27686_25_gram2023_left.bind (run row27686Orientation.signs 33 0xb76276b1b781b281b761b176b1756175b79475a3b193827381739753914382a1b781b5715371762143a7b794b384957487a375a3817321739753b781a37153719731) = box27686_25_gram2024_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb76276b1b781b281b761b176b1756175b79475a3b193827381739753914382a1b781b5715371762143a7b794b384957487a375a3817321739753b781a37153719731 box27686_25_gram2024_run0_eq (box27686_25_gram2024_run32_eq)

def box27686_25_gram2024 : Tree 12 := .close 33 0xb76276b1b781b281b761b176b1756175b79475a3b193827381739753914382a1b781b5715371762143a7b794b384957487a375a3817321739753b781a37153719731
private theorem box27686_25_gram2024_checked : box27686_25_gram2024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2023_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2024_run (by decide +kernel)

private def box27686_25_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2023_right.bind (run row27686Orientation.signs 32 0xb76276b1b781b281b761762121a7b176b1756175b79487a375a3b193a2738273817321739143a37287a182a1b781b571537153419731762132a043a721a76175b38487a375a3b493b193a273817321739143a372a072b781a37143717031))).map Grid.toRows)
private def box27686_25_gram2025_run0 : Option (Grid 12) := box27686_25_gram2025_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2025_run0_eq : (box27686_25_gram2023_right.bind (run row27686Orientation.signs 32 0xb76276b1b781b281b761762121a7b176b1756175b79487a375a3b193a2738273817321739143a37287a182a1b781b571537153419731762132a043a721a76175b38487a375a3b493b193a273817321739143a372a072b781a37143717031)) = box27686_25_gram2025_run0 := by decide +kernel

private def box27686_25_gram2025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2025_run0.bind (run row27686Orientation.signs 15 0xb76276b1b781b281b761762121a7b176b1756175b79487a375a3b193a273))).map Grid.toRows)
private def box27686_25_gram2025_run32 : Option (Grid 12) := box27686_25_gram2025_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2025_run32_eq : (box27686_25_gram2025_run0.bind (run row27686Orientation.signs 15 0xb76276b1b781b281b761762121a7b176b1756175b79487a375a3b193a273)) = box27686_25_gram2025_run32 := by decide +kernel

private theorem box27686_25_gram2025_run : box27686_25_gram2023_right.bind (run row27686Orientation.signs 47 0xb76276b1b781b281b761762121a7b176b1756175b79487a375a3b193a2738273817321739143a37287a182a1b781b571537153419731762132a043a721a76175b38487a375a3b493b193a273817321739143a372a072b781a37143717031) = box27686_25_gram2025_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb76276b1b781b281b761762121a7b176b1756175b79487a375a3b193a2738273817321739143a37287a182a1b781b571537153419731762132a043a721a76175b38487a375a3b493b193a273817321739143a372a072b781a37143717031 box27686_25_gram2025_run0_eq (box27686_25_gram2025_run32_eq)

def box27686_25_gram2025 : Tree 12 := .close 47 0xb76276b1b781b281b761762121a7b176b1756175b79487a375a3b193a2738273817321739143a37287a182a1b781b571537153419731762132a043a721a76175b38487a375a3b493b193a273817321739143a372a072b781a37143717031
private theorem box27686_25_gram2025_checked : box27686_25_gram2025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2023_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2025_run (by decide +kernel)

def box27686_25_gram2023 : Tree 12 := .split 24 0xb193a27332a084a7b16287a1213021a76175b794b384a273817387a1534132a084a78173954387a175a154a1a471a031 3 7 (49200994107061) box27686_25_gram2024 box27686_25_gram2025
private theorem box27686_25_gram2023_checked : box27686_25_gram2023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2022_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2023_run box27686_25_gram2023_left_eq box27686_25_gram2023_right_eq box27686_25_gram2024_checked box27686_25_gram2025_checked

private def box27686_25_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2022_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b19397539143b162a63276328621632132a063b943a781a721a796756175b384957487a395a375a321a3b783a2739753954384a287a154a182a142a1a471a371a031))).map Grid.toRows)
private def box27686_25_gram2026_run0 : Option (Grid 12) := box27686_25_gram2026_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2026_run0_eq : (box27686_25_gram2022_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b19397539143b162a63276328621632132a063b943a781a721a796756175b384957487a395a375a321a3b783a2739753954384a287a154a182a142a1a471a371a031)) = box27686_25_gram2026_run0 := by decide +kernel

private def box27686_25_gram2026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2026_run0.bind (run row27686Orientation.signs 5 0x81b6b17661a5b794b193))).map Grid.toRows)
private def box27686_25_gram2026_run32 : Option (Grid 12) := box27686_25_gram2026_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2026_run32_eq : (box27686_25_gram2026_run0.bind (run row27686Orientation.signs 5 0x81b6b17661a5b794b193)) = box27686_25_gram2026_run32 := by decide +kernel

private theorem box27686_25_gram2026_run : box27686_25_gram2022_right.bind (run row27686Orientation.signs 37 0x81b6b17661a5b794b19397539143b162a63276328621632132a063b943a781a721a796756175b384957487a395a375a321a3b783a2739753954384a287a154a182a142a1a471a371a031) = box27686_25_gram2026_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81b6b17661a5b794b19397539143b162a63276328621632132a063b943a781a721a796756175b384957487a395a375a321a3b783a2739753954384a287a154a182a142a1a471a371a031 box27686_25_gram2026_run0_eq (box27686_25_gram2026_run32_eq)

def box27686_25_gram2026 : Tree 12 := .close 37 0x81b6b17661a5b794b19397539143b162a63276328621632132a063b943a781a721a796756175b384957487a395a375a321a3b783a2739753954384a287a154a182a142a1a471a371a031
private theorem box27686_25_gram2026_checked : box27686_25_gram2026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2022_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2026_run (by decide +kernel)

def box27686_25_gram2022 : Tree 12 := .split 33 0x967153719731762132a0a940213042a721a761759574a17475a3a27382739143a0314031762132a09740213043a787a3a2732173a072a4715471a371537143717031 1 10 (147652229494704) box27686_25_gram2023 box27686_25_gram2026
private theorem box27686_25_gram2022_checked : box27686_25_gram2022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2012_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2022_run box27686_25_gram2022_left_eq box27686_25_gram2022_right_eq box27686_25_gram2023_checked box27686_25_gram2026_checked

def box27686_25_gram2012 : Tree 12 := .split 15 0x61a5a653765363523210527321736372321043a775a32173a37153712130 1 7 (-38475957199676) box27686_25_gram2013 box27686_25_gram2022
theorem box27686_25_gram2012_checked : box27686_25_gram2012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2011_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2012_run box27686_25_gram2012_left_eq box27686_25_gram2012_right_eq box27686_25_gram2013_checked box27686_25_gram2022_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
