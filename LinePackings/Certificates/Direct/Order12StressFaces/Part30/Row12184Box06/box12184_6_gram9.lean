module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.Bounds

/-! # Gram checks for row 12184 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_6_gram9_run : box12184_6_gram8_left.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram8_left :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram8_left

private def box12184_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram8_left 0 0 0 5 (159796477886776) false).map Grid.toRows)
private def box12184_6_gram9_left : Option (Grid 12) := box12184_6_gram9_leftRows.map Grid.ofRows
private theorem box12184_6_gram9_left_eq : splitChild? row12184Orientation.signs box12184_6_gram8_left 0 0 0 5 (159796477886776) false = box12184_6_gram9_left := by decide +kernel

private def box12184_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram8_left 0 0 0 5 (159796477886776) true).map Grid.toRows)
private def box12184_6_gram9_right : Option (Grid 12) := box12184_6_gram9_rightRows.map Grid.ofRows
private theorem box12184_6_gram9_right_eq : splitChild? row12184Orientation.signs box12184_6_gram8_left 0 0 0 5 (159796477886776) true = box12184_6_gram9_right := by decide +kernel

private theorem box12184_6_gram10_run : box12184_6_gram9_left.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram9_left :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram9_left

private def box12184_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram9_left 0 0 0 7 (69984104083915) false).map Grid.toRows)
private def box12184_6_gram10_left : Option (Grid 12) := box12184_6_gram10_leftRows.map Grid.ofRows
private theorem box12184_6_gram10_left_eq : splitChild? row12184Orientation.signs box12184_6_gram9_left 0 0 0 7 (69984104083915) false = box12184_6_gram10_left := by decide +kernel

private def box12184_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram9_left 0 0 0 7 (69984104083915) true).map Grid.toRows)
private def box12184_6_gram10_right : Option (Grid 12) := box12184_6_gram10_rightRows.map Grid.ofRows
private theorem box12184_6_gram10_right_eq : splitChild? row12184Orientation.signs box12184_6_gram9_left 0 0 0 7 (69984104083915) true = box12184_6_gram10_right := by decide +kernel

private def box12184_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram10_left.bind (run row12184Orientation.signs 7 0x53b7b387538787b587a585708730))).map Grid.toRows)
private def box12184_6_gram11_run0 : Option (Grid 12) := box12184_6_gram11_run0Rows.map Grid.ofRows
private theorem box12184_6_gram11_run0_eq : (box12184_6_gram10_left.bind (run row12184Orientation.signs 7 0x53b7b387538787b587a585708730)) = box12184_6_gram11_run0 := by decide +kernel

private theorem box12184_6_gram11_run : box12184_6_gram10_left.bind (run row12184Orientation.signs 7 0x53b7b387538787b587a585708730) = box12184_6_gram11_run0 :=
  box12184_6_gram11_run0_eq

def box12184_6_gram11 : Tree 12 := .close 7 0x53b7b387538787b587a585708730
private theorem box12184_6_gram11_checked : box12184_6_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram11_run (by decide +kernel)

private def box12184_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram10_right.bind (run row12184Orientation.signs 13 0x2170723032102170723032102170723032102170725087307130))).map Grid.toRows)
private def box12184_6_gram12_run0 : Option (Grid 12) := box12184_6_gram12_run0Rows.map Grid.ofRows
private theorem box12184_6_gram12_run0_eq : (box12184_6_gram10_right.bind (run row12184Orientation.signs 13 0x2170723032102170723032102170723032102170725087307130)) = box12184_6_gram12_run0 := by decide +kernel

private theorem box12184_6_gram12_run : box12184_6_gram10_right.bind (run row12184Orientation.signs 13 0x2170723032102170723032102170723032102170725087307130) = box12184_6_gram12_run0 :=
  box12184_6_gram12_run0_eq

private def box12184_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram12_run0 0 0 0 5 (136507749586643) false).map Grid.toRows)
private def box12184_6_gram12_left : Option (Grid 12) := box12184_6_gram12_leftRows.map Grid.ofRows
private theorem box12184_6_gram12_left_eq : splitChild? row12184Orientation.signs box12184_6_gram12_run0 0 0 0 5 (136507749586643) false = box12184_6_gram12_left := by decide +kernel

private def box12184_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram12_run0 0 0 0 5 (136507749586643) true).map Grid.toRows)
private def box12184_6_gram12_right : Option (Grid 12) := box12184_6_gram12_rightRows.map Grid.ofRows
private theorem box12184_6_gram12_right_eq : splitChild? row12184Orientation.signs box12184_6_gram12_run0 0 0 0 5 (136507749586643) true = box12184_6_gram12_right := by decide +kernel

private def box12184_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram12_left.bind (run row12184Orientation.signs 8 0x80b7b0a5a0757053a051517051205310))).map Grid.toRows)
private def box12184_6_gram13_run0 : Option (Grid 12) := box12184_6_gram13_run0Rows.map Grid.ofRows
private theorem box12184_6_gram13_run0_eq : (box12184_6_gram12_left.bind (run row12184Orientation.signs 8 0x80b7b0a5a0757053a051517051205310)) = box12184_6_gram13_run0 := by decide +kernel

private theorem box12184_6_gram13_run : box12184_6_gram12_left.bind (run row12184Orientation.signs 8 0x80b7b0a5a0757053a051517051205310) = box12184_6_gram13_run0 :=
  box12184_6_gram13_run0_eq

def box12184_6_gram13 : Tree 12 := .close 8 0x80b7b0a5a0757053a051517051205310
private theorem box12184_6_gram13_checked : box12184_6_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram13_run (by decide +kernel)

private def box12184_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram12_right.bind (run row12184Orientation.signs 12 0x532032102153325121505130531032105170217072505120))).map Grid.toRows)
private def box12184_6_gram14_run0 : Option (Grid 12) := box12184_6_gram14_run0Rows.map Grid.ofRows
private theorem box12184_6_gram14_run0_eq : (box12184_6_gram12_right.bind (run row12184Orientation.signs 12 0x532032102153325121505130531032105170217072505120)) = box12184_6_gram14_run0 := by decide +kernel

private theorem box12184_6_gram14_run : box12184_6_gram12_right.bind (run row12184Orientation.signs 12 0x532032102153325121505130531032105170217072505120) = box12184_6_gram14_run0 :=
  box12184_6_gram14_run0_eq

def box12184_6_gram14 : Tree 12 := .close 12 0x532032102153325121505130531032105170217072505120
private theorem box12184_6_gram14_checked : box12184_6_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram14_run (by decide +kernel)

def box12184_6_gram12 : Tree 12 := .split 13 0x2170723032102170723032102170723032102170725087307130 0 5 (136507749586643) box12184_6_gram13 box12184_6_gram14
private theorem box12184_6_gram12_checked : box12184_6_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram12_run box12184_6_gram12_left_eq box12184_6_gram12_right_eq box12184_6_gram13_checked box12184_6_gram14_checked

def box12184_6_gram10 : Tree 12 := .split 0 0x0 0 7 (69984104083915) box12184_6_gram11 box12184_6_gram12
private theorem box12184_6_gram10_checked : box12184_6_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram10_run box12184_6_gram10_left_eq box12184_6_gram10_right_eq box12184_6_gram11_checked box12184_6_gram12_checked

private def box12184_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram9_right.bind (run row12184Orientation.signs 2 0xa0525120))).map Grid.toRows)
private def box12184_6_gram15_run0 : Option (Grid 12) := box12184_6_gram15_run0Rows.map Grid.ofRows
private theorem box12184_6_gram15_run0_eq : (box12184_6_gram9_right.bind (run row12184Orientation.signs 2 0xa0525120)) = box12184_6_gram15_run0 := by decide +kernel

private theorem box12184_6_gram15_run : box12184_6_gram9_right.bind (run row12184Orientation.signs 2 0xa0525120) = box12184_6_gram15_run0 :=
  box12184_6_gram15_run0_eq

private def box12184_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram15_run0 0 0 0 7 (69984104083915) false).map Grid.toRows)
private def box12184_6_gram15_left : Option (Grid 12) := box12184_6_gram15_leftRows.map Grid.ofRows
private theorem box12184_6_gram15_left_eq : splitChild? row12184Orientation.signs box12184_6_gram15_run0 0 0 0 7 (69984104083915) false = box12184_6_gram15_left := by decide +kernel

private def box12184_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram15_run0 0 0 0 7 (69984104083915) true).map Grid.toRows)
private def box12184_6_gram15_right : Option (Grid 12) := box12184_6_gram15_rightRows.map Grid.ofRows
private theorem box12184_6_gram15_right_eq : splitChild? row12184Orientation.signs box12184_6_gram15_run0 0 0 0 7 (69984104083915) true = box12184_6_gram15_right := by decide +kernel

private def box12184_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram15_left.bind (run row12184Orientation.signs 17 0x875085b7508787b57085807587535320321085b785a7857032702170725087307230))).map Grid.toRows)
private def box12184_6_gram16_run0 : Option (Grid 12) := box12184_6_gram16_run0Rows.map Grid.ofRows
private theorem box12184_6_gram16_run0_eq : (box12184_6_gram15_left.bind (run row12184Orientation.signs 17 0x875085b7508787b57085807587535320321085b785a7857032702170725087307230)) = box12184_6_gram16_run0 := by decide +kernel

private theorem box12184_6_gram16_run : box12184_6_gram15_left.bind (run row12184Orientation.signs 17 0x875085b7508787b57085807587535320321085b785a7857032702170725087307230) = box12184_6_gram16_run0 :=
  box12184_6_gram16_run0_eq

def box12184_6_gram16 : Tree 12 := .close 17 0x875085b7508787b57085807587535320321085b785a7857032702170725087307230
private theorem box12184_6_gram16_checked : box12184_6_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram16_run (by decide +kernel)

private theorem box12184_6_gram17_run : box12184_6_gram15_right.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram15_right :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram15_right

private def box12184_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram15_right 0 0 0 5 (183085206186909) false).map Grid.toRows)
private def box12184_6_gram17_left : Option (Grid 12) := box12184_6_gram17_leftRows.map Grid.ofRows
private theorem box12184_6_gram17_left_eq : splitChild? row12184Orientation.signs box12184_6_gram15_right 0 0 0 5 (183085206186909) false = box12184_6_gram17_left := by decide +kernel

private def box12184_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram15_right 0 0 0 5 (183085206186909) true).map Grid.toRows)
private def box12184_6_gram17_right : Option (Grid 12) := box12184_6_gram17_rightRows.map Grid.ofRows
private theorem box12184_6_gram17_right_eq : splitChild? row12184Orientation.signs box12184_6_gram15_right 0 0 0 5 (183085206186909) true = box12184_6_gram17_right := by decide +kernel

private def box12184_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram17_left.bind (run row12184Orientation.signs 32 0x3210217661b461a4b183a183a671725164b061b0327021707130b375b175a1757083607240b17251403187b053705170217072507130b075b1837083b07387b08130612053b7b387b07570838173807387b0b075b0a5a075))).map Grid.toRows)
private def box12184_6_gram18_run0 : Option (Grid 12) := box12184_6_gram18_run0Rows.map Grid.ofRows
private theorem box12184_6_gram18_run0_eq : (box12184_6_gram17_left.bind (run row12184Orientation.signs 32 0x3210217661b461a4b183a183a671725164b061b0327021707130b375b175a1757083607240b17251403187b053705170217072507130b075b1837083b07387b08130612053b7b387b07570838173807387b0b075b0a5a075)) = box12184_6_gram18_run0 := by decide +kernel

private def box12184_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram18_run0.bind (run row12184Orientation.signs 12 0x3210217661b461a4b183a183a671725164b061b032702170))).map Grid.toRows)
private def box12184_6_gram18_run32 : Option (Grid 12) := box12184_6_gram18_run32Rows.map Grid.ofRows
private theorem box12184_6_gram18_run32_eq : (box12184_6_gram18_run0.bind (run row12184Orientation.signs 12 0x3210217661b461a4b183a183a671725164b061b032702170)) = box12184_6_gram18_run32 := by decide +kernel

private theorem box12184_6_gram18_run : box12184_6_gram17_left.bind (run row12184Orientation.signs 44 0x3210217661b461a4b183a183a671725164b061b0327021707130b375b175a1757083607240b17251403187b053705170217072507130b075b1837083b07387b08130612053b7b387b07570838173807387b0b075b0a5a075) = box12184_6_gram18_run32 :=
  run_from_eq row12184Orientation.signs 32 12 0x3210217661b461a4b183a183a671725164b061b0327021707130b375b175a1757083607240b17251403187b053705170217072507130b075b1837083b07387b08130612053b7b387b07570838173807387b0b075b0a5a075 box12184_6_gram18_run0_eq (box12184_6_gram18_run32_eq)

def box12184_6_gram18 : Tree 12 := .close 44 0x3210217661b461a4b183a183a671725164b061b0327021707130b375b175a1757083607240b17251403187b053705170217072507130b075b1837083b07387b08130612053b7b387b07570838173807387b0b075b0a5a075
private theorem box12184_6_gram18_checked : box12184_6_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram18_run (by decide +kernel)

private def box12184_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram17_right.bind (run row12184Orientation.signs 3 0x2170a0525120))).map Grid.toRows)
private def box12184_6_gram19_run0 : Option (Grid 12) := box12184_6_gram19_run0Rows.map Grid.ofRows
private theorem box12184_6_gram19_run0_eq : (box12184_6_gram17_right.bind (run row12184Orientation.signs 3 0x2170a0525120)) = box12184_6_gram19_run0 := by decide +kernel

private theorem box12184_6_gram19_run : box12184_6_gram17_right.bind (run row12184Orientation.signs 3 0x2170a0525120) = box12184_6_gram19_run0 :=
  box12184_6_gram19_run0_eq

private def box12184_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram19_run0 0 0 0 7 (92715742484436) false).map Grid.toRows)
private def box12184_6_gram19_left : Option (Grid 12) := box12184_6_gram19_leftRows.map Grid.ofRows
private theorem box12184_6_gram19_left_eq : splitChild? row12184Orientation.signs box12184_6_gram19_run0 0 0 0 7 (92715742484436) false = box12184_6_gram19_left := by decide +kernel

private def box12184_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram19_run0 0 0 0 7 (92715742484436) true).map Grid.toRows)
private def box12184_6_gram19_right : Option (Grid 12) := box12184_6_gram19_rightRows.map Grid.ofRows
private theorem box12184_6_gram19_right_eq : splitChild? row12184Orientation.signs box12184_6_gram19_run0 0 0 0 7 (92715742484436) true = box12184_6_gram19_right := by decide +kernel

private def box12184_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram19_left.bind (run row12184Orientation.signs 32 0x3210217661b461a4b183a63264b0a675b375b07563726072b071a2514031b32153213270217072305310321081b7b1a5b275a17572515170217072508730723071303210))).map Grid.toRows)
private def box12184_6_gram20_run0 : Option (Grid 12) := box12184_6_gram20_run0Rows.map Grid.ofRows
private theorem box12184_6_gram20_run0_eq : (box12184_6_gram19_left.bind (run row12184Orientation.signs 32 0x3210217661b461a4b183a63264b0a675b375b07563726072b071a2514031b32153213270217072305310321081b7b1a5b275a17572515170217072508730723071303210)) = box12184_6_gram20_run0 := by decide +kernel

private def box12184_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram20_run0.bind (run row12184Orientation.signs 2 0x32102176))).map Grid.toRows)
private def box12184_6_gram20_run32 : Option (Grid 12) := box12184_6_gram20_run32Rows.map Grid.ofRows
private theorem box12184_6_gram20_run32_eq : (box12184_6_gram20_run0.bind (run row12184Orientation.signs 2 0x32102176)) = box12184_6_gram20_run32 := by decide +kernel

private theorem box12184_6_gram20_run : box12184_6_gram19_left.bind (run row12184Orientation.signs 34 0x3210217661b461a4b183a63264b0a675b375b07563726072b071a2514031b32153213270217072305310321081b7b1a5b275a17572515170217072508730723071303210) = box12184_6_gram20_run32 :=
  run_from_eq row12184Orientation.signs 32 2 0x3210217661b461a4b183a63264b0a675b375b07563726072b071a2514031b32153213270217072305310321081b7b1a5b275a17572515170217072508730723071303210 box12184_6_gram20_run0_eq (box12184_6_gram20_run32_eq)

def box12184_6_gram20 : Tree 12 := .close 34 0x3210217661b461a4b183a63264b0a675b375b07563726072b071a2514031b32153213270217072305310321081b7b1a5b275a17572515170217072508730723071303210
private theorem box12184_6_gram20_checked : box12184_6_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram20_run (by decide +kernel)

private def box12184_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram19_right.bind (run row12184Orientation.signs 28 0x517021707230321051b740b1b170b183b3708170b387403187b0b075b0a5a075a052a250a0526052a250a052a250a0756152217072507130))).map Grid.toRows)
private def box12184_6_gram21_run0 : Option (Grid 12) := box12184_6_gram21_run0Rows.map Grid.ofRows
private theorem box12184_6_gram21_run0_eq : (box12184_6_gram19_right.bind (run row12184Orientation.signs 28 0x517021707230321051b740b1b170b183b3708170b387403187b0b075b0a5a075a052a250a0526052a250a052a250a0756152217072507130)) = box12184_6_gram21_run0 := by decide +kernel

private theorem box12184_6_gram21_run : box12184_6_gram19_right.bind (run row12184Orientation.signs 28 0x517021707230321051b740b1b170b183b3708170b387403187b0b075b0a5a075a052a250a0526052a250a052a250a0756152217072507130) = box12184_6_gram21_run0 :=
  box12184_6_gram21_run0_eq

private def box12184_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram21_run0 0 0 0 5 (194729570336976) false).map Grid.toRows)
private def box12184_6_gram21_left : Option (Grid 12) := box12184_6_gram21_leftRows.map Grid.ofRows
private theorem box12184_6_gram21_left_eq : splitChild? row12184Orientation.signs box12184_6_gram21_run0 0 0 0 5 (194729570336976) false = box12184_6_gram21_left := by decide +kernel

private def box12184_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram21_run0 0 0 0 5 (194729570336976) true).map Grid.toRows)
private def box12184_6_gram21_right : Option (Grid 12) := box12184_6_gram21_rightRows.map Grid.ofRows
private theorem box12184_6_gram21_right_eq : splitChild? row12184Orientation.signs box12184_6_gram21_run0 0 0 0 5 (194729570336976) true = box12184_6_gram21_right := by decide +kernel

private def box12184_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram21_left.bind (run row12184Orientation.signs 22 0x50626571607161b461a4b183a67164b0a675b375a175b0756072653272516370537032706170517072505310))).map Grid.toRows)
private def box12184_6_gram22_run0 : Option (Grid 12) := box12184_6_gram22_run0Rows.map Grid.ofRows
private theorem box12184_6_gram22_run0_eq : (box12184_6_gram21_left.bind (run row12184Orientation.signs 22 0x50626571607161b461a4b183a67164b0a675b375a175b0756072653272516370537032706170517072505310)) = box12184_6_gram22_run0 := by decide +kernel

private theorem box12184_6_gram22_run : box12184_6_gram21_left.bind (run row12184Orientation.signs 22 0x50626571607161b461a4b183a67164b0a675b375a175b0756072653272516370537032706170517072505310) = box12184_6_gram22_run0 :=
  box12184_6_gram22_run0_eq

def box12184_6_gram22 : Tree 12 := .close 22 0x50626571607161b461a4b183a67164b0a675b375a175b0756072653272516370537032706170517072505310
private theorem box12184_6_gram22_checked : box12184_6_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram22_run (by decide +kernel)

private def box12184_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram21_right.bind (run row12184Orientation.signs 32 0xa142a13232702170321042b642762176a2b572b5b2a5b675b275a2756572b2717261652164b0217061b46052b6717261652164b061b461a474b140b1a67164b06170a675b175a175b07560526532637032702170a2507250512053103210))).map Grid.toRows)
private def box12184_6_gram23_run0 : Option (Grid 12) := box12184_6_gram23_run0Rows.map Grid.ofRows
private theorem box12184_6_gram23_run0_eq : (box12184_6_gram21_right.bind (run row12184Orientation.signs 32 0xa142a13232702170321042b642762176a2b572b5b2a5b675b275a2756572b2717261652164b0217061b46052b6717261652164b061b461a474b140b1a67164b06170a675b175a175b07560526532637032702170a2507250512053103210)) = box12184_6_gram23_run0 := by decide +kernel

private def box12184_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram23_run0.bind (run row12184Orientation.signs 15 0xa142a13232702170321042b642762176a2b572b5b2a5b675b275a2756572))).map Grid.toRows)
private def box12184_6_gram23_run32 : Option (Grid 12) := box12184_6_gram23_run32Rows.map Grid.ofRows
private theorem box12184_6_gram23_run32_eq : (box12184_6_gram23_run0.bind (run row12184Orientation.signs 15 0xa142a13232702170321042b642762176a2b572b5b2a5b675b275a2756572)) = box12184_6_gram23_run32 := by decide +kernel

private theorem box12184_6_gram23_run : box12184_6_gram21_right.bind (run row12184Orientation.signs 47 0xa142a13232702170321042b642762176a2b572b5b2a5b675b275a2756572b2717261652164b0217061b46052b6717261652164b061b461a474b140b1a67164b06170a675b175a175b07560526532637032702170a2507250512053103210) = box12184_6_gram23_run32 :=
  run_from_eq row12184Orientation.signs 32 15 0xa142a13232702170321042b642762176a2b572b5b2a5b675b275a2756572b2717261652164b0217061b46052b6717261652164b061b461a474b140b1a67164b06170a675b175a175b07560526532637032702170a2507250512053103210 box12184_6_gram23_run0_eq (box12184_6_gram23_run32_eq)

def box12184_6_gram23 : Tree 12 := .close 47 0xa142a13232702170321042b642762176a2b572b5b2a5b675b275a2756572b2717261652164b0217061b46052b6717261652164b061b461a474b140b1a67164b06170a675b175a175b07560526532637032702170a2507250512053103210
private theorem box12184_6_gram23_checked : box12184_6_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram23_run (by decide +kernel)

def box12184_6_gram21 : Tree 12 := .split 28 0x517021707230321051b740b1b170b183b3708170b387403187b0b075b0a5a075a052a250a0526052a250a052a250a0756152217072507130 0 5 (194729570336976) box12184_6_gram22 box12184_6_gram23
private theorem box12184_6_gram21_checked : box12184_6_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram21_run box12184_6_gram21_left_eq box12184_6_gram21_right_eq box12184_6_gram22_checked box12184_6_gram23_checked

def box12184_6_gram19 : Tree 12 := .split 3 0x2170a0525120 0 7 (92715742484436) box12184_6_gram20 box12184_6_gram21
private theorem box12184_6_gram19_checked : box12184_6_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram19_run box12184_6_gram19_left_eq box12184_6_gram19_right_eq box12184_6_gram20_checked box12184_6_gram21_checked

def box12184_6_gram17 : Tree 12 := .split 0 0x0 0 5 (183085206186909) box12184_6_gram18 box12184_6_gram19
private theorem box12184_6_gram17_checked : box12184_6_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram17_run box12184_6_gram17_left_eq box12184_6_gram17_right_eq box12184_6_gram18_checked box12184_6_gram19_checked

def box12184_6_gram15 : Tree 12 := .split 2 0xa0525120 0 7 (69984104083915) box12184_6_gram16 box12184_6_gram17
private theorem box12184_6_gram15_checked : box12184_6_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram15_run box12184_6_gram15_left_eq box12184_6_gram15_right_eq box12184_6_gram16_checked box12184_6_gram17_checked

def box12184_6_gram9 : Tree 12 := .split 0 0x0 0 5 (159796477886776) box12184_6_gram10 box12184_6_gram15
theorem box12184_6_gram9_checked : box12184_6_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram9_run box12184_6_gram9_left_eq box12184_6_gram9_right_eq box12184_6_gram10_checked box12184_6_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
