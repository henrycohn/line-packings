module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.Bounds

/-! # Gram checks for row 12184 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_7_gram11_run : box12184_7_gram10_left.bind (run row12184Orientation.signs 0 0x0) = box12184_7_gram10_left :=
  run_from_zero row12184Orientation.signs 0 box12184_7_gram10_left

private def box12184_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram10_left 0 0 0 5 (160344178163677) false).map Grid.toRows)
private def box12184_7_gram11_left : Option (Grid 12) := box12184_7_gram11_leftRows.map Grid.ofRows
private theorem box12184_7_gram11_left_eq : splitChild? row12184Orientation.signs box12184_7_gram10_left 0 0 0 5 (160344178163677) false = box12184_7_gram11_left := by decide +kernel

private def box12184_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram10_left 0 0 0 5 (160344178163677) true).map Grid.toRows)
private def box12184_7_gram11_right : Option (Grid 12) := box12184_7_gram11_rightRows.map Grid.ofRows
private theorem box12184_7_gram11_right_eq : splitChild? row12184Orientation.signs box12184_7_gram10_left 0 0 0 5 (160344178163677) true = box12184_7_gram11_right := by decide +kernel

private theorem box12184_7_gram12_run : box12184_7_gram11_left.bind (run row12184Orientation.signs 0 0x0) = box12184_7_gram11_left :=
  run_from_zero row12184Orientation.signs 0 box12184_7_gram11_left

private def box12184_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram11_left 0 0 0 7 (70838004121503) false).map Grid.toRows)
private def box12184_7_gram12_left : Option (Grid 12) := box12184_7_gram12_leftRows.map Grid.ofRows
private theorem box12184_7_gram12_left_eq : splitChild? row12184Orientation.signs box12184_7_gram11_left 0 0 0 7 (70838004121503) false = box12184_7_gram12_left := by decide +kernel

private def box12184_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram11_left 0 0 0 7 (70838004121503) true).map Grid.toRows)
private def box12184_7_gram12_right : Option (Grid 12) := box12184_7_gram12_rightRows.map Grid.ofRows
private theorem box12184_7_gram12_right_eq : splitChild? row12184Orientation.signs box12184_7_gram11_left 0 0 0 7 (70838004121503) true = box12184_7_gram12_right := by decide +kernel

private def box12184_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram12_left.bind (run row12184Orientation.signs 4 0x85b787a585708730))).map Grid.toRows)
private def box12184_7_gram13_run0 : Option (Grid 12) := box12184_7_gram13_run0Rows.map Grid.ofRows
private theorem box12184_7_gram13_run0_eq : (box12184_7_gram12_left.bind (run row12184Orientation.signs 4 0x85b787a585708730)) = box12184_7_gram13_run0 := by decide +kernel

private theorem box12184_7_gram13_run : box12184_7_gram12_left.bind (run row12184Orientation.signs 4 0x85b787a585708730) = box12184_7_gram13_run0 :=
  box12184_7_gram13_run0_eq

def box12184_7_gram13 : Tree 12 := .close 4 0x85b787a585708730
private theorem box12184_7_gram13_checked : box12184_7_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram13_run (by decide +kernel)

private def box12184_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram12_right.bind (run row12184Orientation.signs 7 0x5120217072303210217072508730))).map Grid.toRows)
private def box12184_7_gram14_run0 : Option (Grid 12) := box12184_7_gram14_run0Rows.map Grid.ofRows
private theorem box12184_7_gram14_run0_eq : (box12184_7_gram12_right.bind (run row12184Orientation.signs 7 0x5120217072303210217072508730)) = box12184_7_gram14_run0 := by decide +kernel

private theorem box12184_7_gram14_run : box12184_7_gram12_right.bind (run row12184Orientation.signs 7 0x5120217072303210217072508730) = box12184_7_gram14_run0 :=
  box12184_7_gram14_run0_eq

private def box12184_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram14_run0 0 0 0 5 (137144582048527) false).map Grid.toRows)
private def box12184_7_gram14_left : Option (Grid 12) := box12184_7_gram14_leftRows.map Grid.ofRows
private theorem box12184_7_gram14_left_eq : splitChild? row12184Orientation.signs box12184_7_gram14_run0 0 0 0 5 (137144582048527) false = box12184_7_gram14_left := by decide +kernel

private def box12184_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram14_run0 0 0 0 5 (137144582048527) true).map Grid.toRows)
private def box12184_7_gram14_right : Option (Grid 12) := box12184_7_gram14_rightRows.map Grid.ofRows
private theorem box12184_7_gram14_right_eq : splitChild? row12184Orientation.signs box12184_7_gram14_run0 0 0 0 5 (137144582048527) true = box12184_7_gram14_right := by decide +kernel

private def box12184_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram14_left.bind (run row12184Orientation.signs 9 0x70b880b7b0a5a0757053a051517051205310))).map Grid.toRows)
private def box12184_7_gram15_run0 : Option (Grid 12) := box12184_7_gram15_run0Rows.map Grid.ofRows
private theorem box12184_7_gram15_run0_eq : (box12184_7_gram14_left.bind (run row12184Orientation.signs 9 0x70b880b7b0a5a0757053a051517051205310)) = box12184_7_gram15_run0 := by decide +kernel

private theorem box12184_7_gram15_run : box12184_7_gram14_left.bind (run row12184Orientation.signs 9 0x70b880b7b0a5a0757053a051517051205310) = box12184_7_gram15_run0 :=
  box12184_7_gram15_run0_eq

def box12184_7_gram15 : Tree 12 := .close 9 0x70b880b7b0a5a0757053a051517051205310
private theorem box12184_7_gram15_checked : box12184_7_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram15_run (by decide +kernel)

private def box12184_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram14_right.bind (run row12184Orientation.signs 11 0x87b0873080b7b075705353705320b0a5a05232707250))).map Grid.toRows)
private def box12184_7_gram16_run0 : Option (Grid 12) := box12184_7_gram16_run0Rows.map Grid.ofRows
private theorem box12184_7_gram16_run0_eq : (box12184_7_gram14_right.bind (run row12184Orientation.signs 11 0x87b0873080b7b075705353705320b0a5a05232707250)) = box12184_7_gram16_run0 := by decide +kernel

private theorem box12184_7_gram16_run : box12184_7_gram14_right.bind (run row12184Orientation.signs 11 0x87b0873080b7b075705353705320b0a5a05232707250) = box12184_7_gram16_run0 :=
  box12184_7_gram16_run0_eq

def box12184_7_gram16 : Tree 12 := .close 11 0x87b0873080b7b075705353705320b0a5a05232707250
private theorem box12184_7_gram16_checked : box12184_7_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram16_run (by decide +kernel)

def box12184_7_gram14 : Tree 12 := .split 7 0x5120217072303210217072508730 0 5 (137144582048527) box12184_7_gram15 box12184_7_gram16
private theorem box12184_7_gram14_checked : box12184_7_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram14_run box12184_7_gram14_left_eq box12184_7_gram14_right_eq box12184_7_gram15_checked box12184_7_gram16_checked

def box12184_7_gram12 : Tree 12 := .split 0 0x0 0 7 (70838004121503) box12184_7_gram13 box12184_7_gram14
private theorem box12184_7_gram12_checked : box12184_7_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram12_run box12184_7_gram12_left_eq box12184_7_gram12_right_eq box12184_7_gram13_checked box12184_7_gram14_checked

private def box12184_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram11_right.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_7_gram17_run0 : Option (Grid 12) := box12184_7_gram17_run0Rows.map Grid.ofRows
private theorem box12184_7_gram17_run0_eq : (box12184_7_gram11_right.bind (run row12184Orientation.signs 1 0xa052)) = box12184_7_gram17_run0 := by decide +kernel

private theorem box12184_7_gram17_run : box12184_7_gram11_right.bind (run row12184Orientation.signs 1 0xa052) = box12184_7_gram17_run0 :=
  box12184_7_gram17_run0_eq

private def box12184_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram17_run0 0 0 0 7 (70838004121503) false).map Grid.toRows)
private def box12184_7_gram17_left : Option (Grid 12) := box12184_7_gram17_leftRows.map Grid.ofRows
private theorem box12184_7_gram17_left_eq : splitChild? row12184Orientation.signs box12184_7_gram17_run0 0 0 0 7 (70838004121503) false = box12184_7_gram17_left := by decide +kernel

private def box12184_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram17_run0 0 0 0 7 (70838004121503) true).map Grid.toRows)
private def box12184_7_gram17_right : Option (Grid 12) := box12184_7_gram17_rightRows.map Grid.ofRows
private theorem box12184_7_gram17_right_eq : splitChild? row12184Orientation.signs box12184_7_gram17_run0 0 0 0 7 (70838004121503) true = box12184_7_gram17_right := by decide +kernel

private def box12184_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram17_left.bind (run row12184Orientation.signs 9 0x75808570875085b787b585b785a785708730))).map Grid.toRows)
private def box12184_7_gram18_run0 : Option (Grid 12) := box12184_7_gram18_run0Rows.map Grid.ofRows
private theorem box12184_7_gram18_run0_eq : (box12184_7_gram17_left.bind (run row12184Orientation.signs 9 0x75808570875085b787b585b785a785708730)) = box12184_7_gram18_run0 := by decide +kernel

private theorem box12184_7_gram18_run : box12184_7_gram17_left.bind (run row12184Orientation.signs 9 0x75808570875085b787b585b785a785708730) = box12184_7_gram18_run0 :=
  box12184_7_gram18_run0_eq

def box12184_7_gram18 : Tree 12 := .close 9 0x75808570875085b787b585b785a785708730
private theorem box12184_7_gram18_checked : box12184_7_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram18_run (by decide +kernel)

private theorem box12184_7_gram19_run : box12184_7_gram17_right.bind (run row12184Orientation.signs 0 0x0) = box12184_7_gram17_right :=
  run_from_zero row12184Orientation.signs 0 box12184_7_gram17_right

private def box12184_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram17_right 0 0 0 5 (183543774278826) false).map Grid.toRows)
private def box12184_7_gram19_left : Option (Grid 12) := box12184_7_gram19_leftRows.map Grid.ofRows
private theorem box12184_7_gram19_left_eq : splitChild? row12184Orientation.signs box12184_7_gram17_right 0 0 0 5 (183543774278826) false = box12184_7_gram19_left := by decide +kernel

private def box12184_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram17_right 0 0 0 5 (183543774278826) true).map Grid.toRows)
private def box12184_7_gram19_right : Option (Grid 12) := box12184_7_gram19_rightRows.map Grid.ofRows
private theorem box12184_7_gram19_right_eq : splitChild? row12184Orientation.signs box12184_7_gram17_right 0 0 0 5 (183543774278826) true = box12184_7_gram19_right := by decide +kernel

private def box12184_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram19_left.bind (run row12184Orientation.signs 32 0x71207210217661b461a4b183a671725164b0617051702170713051b7a675b375b183a1837083607240b1725187b05370b17051702170713072ba51b7b375b0757083b07387b061b05370b170a2505387b075a075b1837083b07387b0857072508730813071306120b387b07570838173807387b02170b075b0a5a075))).map Grid.toRows)
private def box12184_7_gram20_run0 : Option (Grid 12) := box12184_7_gram20_run0Rows.map Grid.ofRows
private theorem box12184_7_gram20_run0_eq : (box12184_7_gram19_left.bind (run row12184Orientation.signs 32 0x71207210217661b461a4b183a671725164b0617051702170713051b7a675b375b183a1837083607240b1725187b05370b17051702170713072ba51b7b375b0757083b07387b061b05370b170a2505387b075a075b1837083b07387b0857072508730813071306120b387b07570838173807387b02170b075b0a5a075)) = box12184_7_gram20_run0 := by decide +kernel

private def box12184_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram20_run0.bind (run row12184Orientation.signs 30 0x71207210217661b461a4b183a671725164b0617051702170713051b7a675b375b183a1837083607240b1725187b05370b17051702170713072ba51b7))).map Grid.toRows)
private def box12184_7_gram20_run32 : Option (Grid 12) := box12184_7_gram20_run32Rows.map Grid.ofRows
private theorem box12184_7_gram20_run32_eq : (box12184_7_gram20_run0.bind (run row12184Orientation.signs 30 0x71207210217661b461a4b183a671725164b0617051702170713051b7a675b375b183a1837083607240b1725187b05370b17051702170713072ba51b7)) = box12184_7_gram20_run32 := by decide +kernel

private theorem box12184_7_gram20_run : box12184_7_gram19_left.bind (run row12184Orientation.signs 62 0x71207210217661b461a4b183a671725164b0617051702170713051b7a675b375b183a1837083607240b1725187b05370b17051702170713072ba51b7b375b0757083b07387b061b05370b170a2505387b075a075b1837083b07387b0857072508730813071306120b387b07570838173807387b02170b075b0a5a075) = box12184_7_gram20_run32 :=
  run_from_eq row12184Orientation.signs 32 30 0x71207210217661b461a4b183a671725164b0617051702170713051b7a675b375b183a1837083607240b1725187b05370b17051702170713072ba51b7b375b0757083b07387b061b05370b170a2505387b075a075b1837083b07387b0857072508730813071306120b387b07570838173807387b02170b075b0a5a075 box12184_7_gram20_run0_eq (box12184_7_gram20_run32_eq)

def box12184_7_gram20 : Tree 12 := .close 62 0x71207210217661b461a4b183a671725164b0617051702170713051b7a675b375b183a1837083607240b1725187b05370b17051702170713072ba51b7b375b0757083b07387b061b05370b170a2505387b075a075b1837083b07387b0857072508730813071306120b387b07570838173807387b02170b075b0a5a075
private theorem box12184_7_gram20_checked : box12184_7_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram20_run (by decide +kernel)

private def box12184_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram19_right.bind (run row12184Orientation.signs 3 0x217060525120))).map Grid.toRows)
private def box12184_7_gram21_run0 : Option (Grid 12) := box12184_7_gram21_run0Rows.map Grid.ofRows
private theorem box12184_7_gram21_run0_eq : (box12184_7_gram19_right.bind (run row12184Orientation.signs 3 0x217060525120)) = box12184_7_gram21_run0 := by decide +kernel

private theorem box12184_7_gram21_run : box12184_7_gram19_right.bind (run row12184Orientation.signs 3 0x217060525120) = box12184_7_gram21_run0 :=
  box12184_7_gram21_run0_eq

private def box12184_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram21_run0 0 0 0 7 (93488898500248) false).map Grid.toRows)
private def box12184_7_gram21_left : Option (Grid 12) := box12184_7_gram21_leftRows.map Grid.ofRows
private theorem box12184_7_gram21_left_eq : splitChild? row12184Orientation.signs box12184_7_gram21_run0 0 0 0 7 (93488898500248) false = box12184_7_gram21_left := by decide +kernel

private def box12184_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram21_run0 0 0 0 7 (93488898500248) true).map Grid.toRows)
private def box12184_7_gram21_right : Option (Grid 12) := box12184_7_gram21_rightRows.map Grid.ofRows
private theorem box12184_7_gram21_right_eq : splitChild? row12184Orientation.signs box12184_7_gram21_run0 0 0 0 7 (93488898500248) true = box12184_7_gram21_right := by decide +kernel

private def box12184_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram21_left.bind (run row12184Orientation.signs 32 0x705272617251217072307130321061b461a4b1837083a67187b064b0a675b375b07561726072b0714031b3215321217072305310321081b7b1a5b275a1754371725151702170725087307230713061203210))).map Grid.toRows)
private def box12184_7_gram22_run0 : Option (Grid 12) := box12184_7_gram22_run0Rows.map Grid.ofRows
private theorem box12184_7_gram22_run0_eq : (box12184_7_gram21_left.bind (run row12184Orientation.signs 32 0x705272617251217072307130321061b461a4b1837083a67187b064b0a675b375b07561726072b0714031b3215321217072305310321081b7b1a5b275a1754371725151702170725087307230713061203210)) = box12184_7_gram22_run0 := by decide +kernel

private def box12184_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram22_run0.bind (run row12184Orientation.signs 9 0x705272617251217072307130321061b461a4))).map Grid.toRows)
private def box12184_7_gram22_run32 : Option (Grid 12) := box12184_7_gram22_run32Rows.map Grid.ofRows
private theorem box12184_7_gram22_run32_eq : (box12184_7_gram22_run0.bind (run row12184Orientation.signs 9 0x705272617251217072307130321061b461a4)) = box12184_7_gram22_run32 := by decide +kernel

private theorem box12184_7_gram22_run : box12184_7_gram21_left.bind (run row12184Orientation.signs 41 0x705272617251217072307130321061b461a4b1837083a67187b064b0a675b375b07561726072b0714031b3215321217072305310321081b7b1a5b275a1754371725151702170725087307230713061203210) = box12184_7_gram22_run32 :=
  run_from_eq row12184Orientation.signs 32 9 0x705272617251217072307130321061b461a4b1837083a67187b064b0a675b375b07561726072b0714031b3215321217072305310321081b7b1a5b275a1754371725151702170725087307230713061203210 box12184_7_gram22_run0_eq (box12184_7_gram22_run32_eq)

def box12184_7_gram22 : Tree 12 := .close 41 0x705272617251217072307130321061b461a4b1837083a67187b064b0a675b375b07561726072b0714031b3215321217072305310321081b7b1a5b275a1754371725151702170725087307230713061203210
private theorem box12184_7_gram22_checked : box12184_7_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram22_run (by decide +kernel)

private def box12184_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram21_right.bind (run row12184Orientation.signs 2 0x71306120))).map Grid.toRows)
private def box12184_7_gram23_run0 : Option (Grid 12) := box12184_7_gram23_run0Rows.map Grid.ofRows
private theorem box12184_7_gram23_run0_eq : (box12184_7_gram21_right.bind (run row12184Orientation.signs 2 0x71306120)) = box12184_7_gram23_run0 := by decide +kernel

private theorem box12184_7_gram23_run : box12184_7_gram21_right.bind (run row12184Orientation.signs 2 0x71306120) = box12184_7_gram23_run0 :=
  box12184_7_gram23_run0_eq

private def box12184_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram23_run0 0 0 0 5 (195143572336401) false).map Grid.toRows)
private def box12184_7_gram23_left : Option (Grid 12) := box12184_7_gram23_leftRows.map Grid.ofRows
private theorem box12184_7_gram23_left_eq : splitChild? row12184Orientation.signs box12184_7_gram23_run0 0 0 0 5 (195143572336401) false = box12184_7_gram23_left := by decide +kernel

private def box12184_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram23_run0 0 0 0 5 (195143572336401) true).map Grid.toRows)
private def box12184_7_gram23_right : Option (Grid 12) := box12184_7_gram23_rightRows.map Grid.ofRows
private theorem box12184_7_gram23_right_eq : splitChild? row12184Orientation.signs box12184_7_gram23_run0 0 0 0 5 (195143572336401) true = box12184_7_gram23_right := by decide +kernel

private def box12184_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram23_left.bind (run row12184Orientation.signs 32 0x5164615454a365725172726164b0617021705410431040b6605240b1b671657160717261652161b461a4b183a67164b06170217081b7b375b175b07560b481736052653240a1637053103210b3a5b1a5b0a5a675a175a075a0527251537032705170217072505310))).map Grid.toRows)
private def box12184_7_gram24_run0 : Option (Grid 12) := box12184_7_gram24_run0Rows.map Grid.ofRows
private theorem box12184_7_gram24_run0_eq : (box12184_7_gram23_left.bind (run row12184Orientation.signs 32 0x5164615454a365725172726164b0617021705410431040b6605240b1b671657160717261652161b461a4b183a67164b06170217081b7b375b175b07560b481736052653240a1637053103210b3a5b1a5b0a5a675a175a075a0527251537032705170217072505310)) = box12184_7_gram24_run0 := by decide +kernel

private def box12184_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram24_run0.bind (run row12184Orientation.signs 20 0x5164615454a365725172726164b0617021705410431040b6605240b1b671657160717261652161b4))).map Grid.toRows)
private def box12184_7_gram24_run32 : Option (Grid 12) := box12184_7_gram24_run32Rows.map Grid.ofRows
private theorem box12184_7_gram24_run32_eq : (box12184_7_gram24_run0.bind (run row12184Orientation.signs 20 0x5164615454a365725172726164b0617021705410431040b6605240b1b671657160717261652161b4)) = box12184_7_gram24_run32 := by decide +kernel

private theorem box12184_7_gram24_run : box12184_7_gram23_left.bind (run row12184Orientation.signs 52 0x5164615454a365725172726164b0617021705410431040b6605240b1b671657160717261652161b461a4b183a67164b06170217081b7b375b175b07560b481736052653240a1637053103210b3a5b1a5b0a5a675a175a075a0527251537032705170217072505310) = box12184_7_gram24_run32 :=
  run_from_eq row12184Orientation.signs 32 20 0x5164615454a365725172726164b0617021705410431040b6605240b1b671657160717261652161b461a4b183a67164b06170217081b7b375b175b07560b481736052653240a1637053103210b3a5b1a5b0a5a675a175a075a0527251537032705170217072505310 box12184_7_gram24_run0_eq (box12184_7_gram24_run32_eq)

def box12184_7_gram24 : Tree 12 := .close 52 0x5164615454a365725172726164b0617021705410431040b6605240b1b671657160717261652161b461a4b183a67164b06170217081b7b375b175b07560b481736052653240a1637053103210b3a5b1a5b0a5a675a175a075a0527251537032705170217072505310
private theorem box12184_7_gram24_checked : box12184_7_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram24_run (by decide +kernel)

private def box12184_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram23_right.bind (run row12184Orientation.signs 32 0x217672b5b2a5b27561a4a672a172726164b0217072bab6a7a2b5b2a5a675b275a27561b46052b2717261a621652164b061702170a27572612170726161b461a46052653240b1a6b064b06370a1b7a6756375b175b0756052653240b140a16370a25053103210b1a5b0a5b175a175a0756075a0525170217072505120))).map Grid.toRows)
private def box12184_7_gram25_run0 : Option (Grid 12) := box12184_7_gram25_run0Rows.map Grid.ofRows
private theorem box12184_7_gram25_run0_eq : (box12184_7_gram23_right.bind (run row12184Orientation.signs 32 0x217672b5b2a5b27561a4a672a172726164b0217072bab6a7a2b5b2a5a675b275a27561b46052b2717261a621652164b061702170a27572612170726161b461a46052653240b1a6b064b06370a1b7a6756375b175b0756052653240b140a16370a25053103210b1a5b0a5b175a175a0756075a0525170217072505120)) = box12184_7_gram25_run0 := by decide +kernel

private def box12184_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram25_run0.bind (run row12184Orientation.signs 30 0x217672b5b2a5b27561a4a672a172726164b0217072bab6a7a2b5b2a5a675b275a27561b46052b2717261a621652164b061702170a275726121707261))).map Grid.toRows)
private def box12184_7_gram25_run32 : Option (Grid 12) := box12184_7_gram25_run32Rows.map Grid.ofRows
private theorem box12184_7_gram25_run32_eq : (box12184_7_gram25_run0.bind (run row12184Orientation.signs 30 0x217672b5b2a5b27561a4a672a172726164b0217072bab6a7a2b5b2a5a675b275a27561b46052b2717261a621652164b061702170a275726121707261)) = box12184_7_gram25_run32 := by decide +kernel

private theorem box12184_7_gram25_run : box12184_7_gram23_right.bind (run row12184Orientation.signs 62 0x217672b5b2a5b27561a4a672a172726164b0217072bab6a7a2b5b2a5a675b275a27561b46052b2717261a621652164b061702170a27572612170726161b461a46052653240b1a6b064b06370a1b7a6756375b175b0756052653240b140a16370a25053103210b1a5b0a5b175a175a0756075a0525170217072505120) = box12184_7_gram25_run32 :=
  run_from_eq row12184Orientation.signs 32 30 0x217672b5b2a5b27561a4a672a172726164b0217072bab6a7a2b5b2a5a675b275a27561b46052b2717261a621652164b061702170a27572612170726161b461a46052653240b1a6b064b06370a1b7a6756375b175b0756052653240b140a16370a25053103210b1a5b0a5b175a175a0756075a0525170217072505120 box12184_7_gram25_run0_eq (box12184_7_gram25_run32_eq)

def box12184_7_gram25 : Tree 12 := .close 62 0x217672b5b2a5b27561a4a672a172726164b0217072bab6a7a2b5b2a5a675b275a27561b46052b2717261a621652164b061702170a27572612170726161b461a46052653240b1a6b064b06370a1b7a6756375b175b0756052653240b140a16370a25053103210b1a5b0a5b175a175a0756075a0525170217072505120
private theorem box12184_7_gram25_checked : box12184_7_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram25_run (by decide +kernel)

def box12184_7_gram23 : Tree 12 := .split 2 0x71306120 0 5 (195143572336401) box12184_7_gram24 box12184_7_gram25
private theorem box12184_7_gram23_checked : box12184_7_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram23_run box12184_7_gram23_left_eq box12184_7_gram23_right_eq box12184_7_gram24_checked box12184_7_gram25_checked

def box12184_7_gram21 : Tree 12 := .split 3 0x217060525120 0 7 (93488898500248) box12184_7_gram22 box12184_7_gram23
private theorem box12184_7_gram21_checked : box12184_7_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram21_run box12184_7_gram21_left_eq box12184_7_gram21_right_eq box12184_7_gram22_checked box12184_7_gram23_checked

def box12184_7_gram19 : Tree 12 := .split 0 0x0 0 5 (183543774278826) box12184_7_gram20 box12184_7_gram21
private theorem box12184_7_gram19_checked : box12184_7_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram19_run box12184_7_gram19_left_eq box12184_7_gram19_right_eq box12184_7_gram20_checked box12184_7_gram21_checked

def box12184_7_gram17 : Tree 12 := .split 1 0xa052 0 7 (70838004121503) box12184_7_gram18 box12184_7_gram19
private theorem box12184_7_gram17_checked : box12184_7_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram17_run box12184_7_gram17_left_eq box12184_7_gram17_right_eq box12184_7_gram18_checked box12184_7_gram19_checked

def box12184_7_gram11 : Tree 12 := .split 0 0x0 0 5 (160344178163677) box12184_7_gram12 box12184_7_gram17
theorem box12184_7_gram11_checked : box12184_7_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram11_run box12184_7_gram11_left_eq box12184_7_gram11_right_eq box12184_7_gram12_checked box12184_7_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
