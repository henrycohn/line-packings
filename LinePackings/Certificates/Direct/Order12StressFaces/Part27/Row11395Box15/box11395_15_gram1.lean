module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box15.Bounds

/-! # Gram checks for row 11395 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11395_15_gram1_run : box11395_15_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_15_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_15_gram0_left

private def box11395_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram0_left 0 0 3 6 (8002309846043) false).map Grid.toRows)
private def box11395_15_gram1_left : Option (Grid 12) := box11395_15_gram1_leftRows.map Grid.ofRows
private theorem box11395_15_gram1_left_eq : splitChild? row11395Orientation.signs box11395_15_gram0_left 0 0 3 6 (8002309846043) false = box11395_15_gram1_left := by decide +kernel

private def box11395_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram0_left 0 0 3 6 (8002309846043) true).map Grid.toRows)
private def box11395_15_gram1_right : Option (Grid 12) := box11395_15_gram1_rightRows.map Grid.ofRows
private theorem box11395_15_gram1_right_eq : splitChild? row11395Orientation.signs box11395_15_gram0_left 0 0 3 6 (8002309846043) true = box11395_15_gram1_right := by decide +kernel

private def box11395_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram1_left.bind (run row11395Orientation.signs 6 0x327676538143653232767653))).map Grid.toRows)
private def box11395_15_gram2_run0 : Option (Grid 12) := box11395_15_gram2_run0Rows.map Grid.ofRows
private theorem box11395_15_gram2_run0_eq : (box11395_15_gram1_left.bind (run row11395Orientation.signs 6 0x327676538143653232767653)) = box11395_15_gram2_run0 := by decide +kernel

private theorem box11395_15_gram2_run : box11395_15_gram1_left.bind (run row11395Orientation.signs 6 0x327676538143653232767653) = box11395_15_gram2_run0 :=
  box11395_15_gram2_run0_eq

private def box11395_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram2_run0 0 0 3 6 (-25613781454523) false).map Grid.toRows)
private def box11395_15_gram2_left : Option (Grid 12) := box11395_15_gram2_leftRows.map Grid.ofRows
private theorem box11395_15_gram2_left_eq : splitChild? row11395Orientation.signs box11395_15_gram2_run0 0 0 3 6 (-25613781454523) false = box11395_15_gram2_left := by decide +kernel

private def box11395_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram2_run0 0 0 3 6 (-25613781454523) true).map Grid.toRows)
private def box11395_15_gram2_right : Option (Grid 12) := box11395_15_gram2_rightRows.map Grid.ofRows
private theorem box11395_15_gram2_right_eq : splitChild? row11395Orientation.signs box11395_15_gram2_run0 0 0 3 6 (-25613781454523) true = box11395_15_gram2_right := by decide +kernel

private def box11395_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram2_left.bind (run row11395Orientation.signs 32 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a2717461436160314031432140212130321064a996b892b893a8a49861a798a695a6b376b276b176a176a4757465a365a783a58386736573b2637163216386537653745364534253b3726372436196b861a77285a365a58386537653645382536372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032))).map Grid.toRows)
private def box11395_15_gram3_run0 : Option (Grid 12) := box11395_15_gram3_run0Rows.map Grid.ofRows
private theorem box11395_15_gram3_run0_eq : (box11395_15_gram2_left.bind (run row11395Orientation.signs 32 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a2717461436160314031432140212130321064a996b892b893a8a49861a798a695a6b376b276b176a176a4757465a365a783a58386736573b2637163216386537653745364534253b3726372436196b861a77285a365a58386537653645382536372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032)) = box11395_15_gram3_run0 := by decide +kernel

private def box11395_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram3_run0.bind (run row11395Orientation.signs 32 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a2717461436160314031432140212130321064a996b892b893a8a49861a798a695a6b376b276b176a176a4757465a365a783a58386736573b2637163216386537653745364534253b37263724361))).map Grid.toRows)
private def box11395_15_gram3_run32 : Option (Grid 12) := box11395_15_gram3_run32Rows.map Grid.ofRows
private theorem box11395_15_gram3_run32_eq : (box11395_15_gram3_run0.bind (run row11395Orientation.signs 32 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a2717461436160314031432140212130321064a996b892b893a8a49861a798a695a6b376b276b176a176a4757465a365a783a58386736573b2637163216386537653745364534253b37263724361)) = box11395_15_gram3_run32 := by decide +kernel

private def box11395_15_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram3_run32.bind (run row11395Orientation.signs 32 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a271746143616031403143214021))).map Grid.toRows)
private def box11395_15_gram3_run64 : Option (Grid 12) := box11395_15_gram3_run64Rows.map Grid.ofRows
private theorem box11395_15_gram3_run64_eq : (box11395_15_gram3_run32.bind (run row11395Orientation.signs 32 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a271746143616031403143214021)) = box11395_15_gram3_run64 := by decide +kernel

private theorem box11395_15_gram3_run : box11395_15_gram2_left.bind (run row11395Orientation.signs 96 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a2717461436160314031432140212130321064a996b892b893a8a49861a798a695a6b376b276b176a176a4757465a365a783a58386736573b2637163216386537653745364534253b3726372436196b861a77285a365a58386537653645382536372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032) = box11395_15_gram3_run64 :=
  run_from_eq row11395Orientation.signs 32 64 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a2717461436160314031432140212130321064a996b892b893a8a49861a798a695a6b376b276b176a176a4757465a365a783a58386736573b2637163216386537653745364534253b3726372436196b861a77285a365a58386537653645382536372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032 box11395_15_gram3_run0_eq (run_from_eq row11395Orientation.signs 32 32 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a2717461436160314031432140212130321064a996b892b893a8a49861a798a695a6b376b276b176a176a4757465a365a783a58386736573b2637163216386537653745364534253b37263724361 box11395_15_gram3_run32_eq (box11395_15_gram3_run64_eq))

def box11395_15_gram3 : Tree 12 := .close 96 0x932193502130321091b695a692a6a27672859274975491549054a58351632163745382534253506297326532b13261326032a2717461436160314031432140212130321064a996b892b893a8a49861a798a695a6b376b276b176a176a4757465a365a783a58386736573b2637163216386537653745364534253b3726372436196b861a77285a365a58386537653645382536372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032
private theorem box11395_15_gram3_checked : box11395_15_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram3_run (by decide +kernel)

private def box11395_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram2_right.bind (run row11395Orientation.signs 6 0x613032767653645265326032))).map Grid.toRows)
private def box11395_15_gram4_run0 : Option (Grid 12) := box11395_15_gram4_run0Rows.map Grid.ofRows
private theorem box11395_15_gram4_run0_eq : (box11395_15_gram2_right.bind (run row11395Orientation.signs 6 0x613032767653645265326032)) = box11395_15_gram4_run0 := by decide +kernel

private theorem box11395_15_gram4_run : box11395_15_gram2_right.bind (run row11395Orientation.signs 6 0x613032767653645265326032) = box11395_15_gram4_run0 :=
  box11395_15_gram4_run0_eq

private def box11395_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram4_run0 0 0 2 3 (62579895122232) false).map Grid.toRows)
private def box11395_15_gram4_left : Option (Grid 12) := box11395_15_gram4_leftRows.map Grid.ofRows
private theorem box11395_15_gram4_left_eq : splitChild? row11395Orientation.signs box11395_15_gram4_run0 0 0 2 3 (62579895122232) false = box11395_15_gram4_left := by decide +kernel

private def box11395_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram4_run0 0 0 2 3 (62579895122232) true).map Grid.toRows)
private def box11395_15_gram4_right : Option (Grid 12) := box11395_15_gram4_rightRows.map Grid.ofRows
private theorem box11395_15_gram4_right_eq : splitChild? row11395Orientation.signs box11395_15_gram4_run0 0 0 2 3 (62579895122232) true = box11395_15_gram4_right := by decide +kernel

private def box11395_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram4_left.bind (run row11395Orientation.signs 13 0x42104031a376a582a3724381a276728576538253653282712130))).map Grid.toRows)
private def box11395_15_gram5_run0 : Option (Grid 12) := box11395_15_gram5_run0Rows.map Grid.ofRows
private theorem box11395_15_gram5_run0_eq : (box11395_15_gram4_left.bind (run row11395Orientation.signs 13 0x42104031a376a582a3724381a276728576538253653282712130)) = box11395_15_gram5_run0 := by decide +kernel

private theorem box11395_15_gram5_run : box11395_15_gram4_left.bind (run row11395Orientation.signs 13 0x42104031a376a582a3724381a276728576538253653282712130) = box11395_15_gram5_run0 :=
  box11395_15_gram5_run0_eq

private def box11395_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram5_run0 0 0 3 6 (-8805735804240) false).map Grid.toRows)
private def box11395_15_gram5_left : Option (Grid 12) := box11395_15_gram5_leftRows.map Grid.ofRows
private theorem box11395_15_gram5_left_eq : splitChild? row11395Orientation.signs box11395_15_gram5_run0 0 0 3 6 (-8805735804240) false = box11395_15_gram5_left := by decide +kernel

private def box11395_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram5_run0 0 0 3 6 (-8805735804240) true).map Grid.toRows)
private def box11395_15_gram5_right : Option (Grid 12) := box11395_15_gram5_rightRows.map Grid.ofRows
private theorem box11395_15_gram5_right_eq : splitChild? row11395Orientation.signs box11395_15_gram5_run0 0 0 3 6 (-8805735804240) true = box11395_15_gram5_right := by decide +kernel

private def box11395_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram5_left.bind (run row11395Orientation.signs 32 0x403143a9a4759364a583406374536453436164a993a861a7a176a475a365a583716376537453645396436543436164a9a475a365a58374536453436164a993a861a793b6a475a365a58374536453b372a1724361a365a5837463b26371636453436161a7a365a58371636453b372436161a7a365a583a17261726432438196b8a2768163865376536453653261326032))).map Grid.toRows)
private def box11395_15_gram6_run0 : Option (Grid 12) := box11395_15_gram6_run0Rows.map Grid.ofRows
private theorem box11395_15_gram6_run0_eq : (box11395_15_gram5_left.bind (run row11395Orientation.signs 32 0x403143a9a4759364a583406374536453436164a993a861a7a176a475a365a583716376537453645396436543436164a9a475a365a58374536453436164a993a861a793b6a475a365a58374536453b372a1724361a365a5837463b26371636453436161a7a365a58371636453b372436161a7a365a583a17261726432438196b8a2768163865376536453653261326032)) = box11395_15_gram6_run0 := by decide +kernel

private def box11395_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram6_run0.bind (run row11395Orientation.signs 32 0x403143a9a4759364a583406374536453436164a993a861a7a176a475a365a583716376537453645396436543436164a9a475a365a58374536453436164a993a861a793b6a475a365a58374536453b372))).map Grid.toRows)
private def box11395_15_gram6_run32 : Option (Grid 12) := box11395_15_gram6_run32Rows.map Grid.ofRows
private theorem box11395_15_gram6_run32_eq : (box11395_15_gram6_run0.bind (run row11395Orientation.signs 32 0x403143a9a4759364a583406374536453436164a993a861a7a176a475a365a583716376537453645396436543436164a9a475a365a58374536453436164a993a861a793b6a475a365a58374536453b372)) = box11395_15_gram6_run32 := by decide +kernel

private def box11395_15_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram6_run32.bind (run row11395Orientation.signs 8 0x403143a9a4759364a583406374536453))).map Grid.toRows)
private def box11395_15_gram6_run64 : Option (Grid 12) := box11395_15_gram6_run64Rows.map Grid.ofRows
private theorem box11395_15_gram6_run64_eq : (box11395_15_gram6_run32.bind (run row11395Orientation.signs 8 0x403143a9a4759364a583406374536453)) = box11395_15_gram6_run64 := by decide +kernel

private theorem box11395_15_gram6_run : box11395_15_gram5_left.bind (run row11395Orientation.signs 72 0x403143a9a4759364a583406374536453436164a993a861a7a176a475a365a583716376537453645396436543436164a9a475a365a58374536453436164a993a861a793b6a475a365a58374536453b372a1724361a365a5837463b26371636453436161a7a365a58371636453b372436161a7a365a583a17261726432438196b8a2768163865376536453653261326032) = box11395_15_gram6_run64 :=
  run_from_eq row11395Orientation.signs 32 40 0x403143a9a4759364a583406374536453436164a993a861a7a176a475a365a583716376537453645396436543436164a9a475a365a58374536453436164a993a861a793b6a475a365a58374536453b372a1724361a365a5837463b26371636453436161a7a365a58371636453b372436161a7a365a583a17261726432438196b8a2768163865376536453653261326032 box11395_15_gram6_run0_eq (run_from_eq row11395Orientation.signs 32 8 0x403143a9a4759364a583406374536453436164a993a861a7a176a475a365a583716376537453645396436543436164a9a475a365a58374536453436164a993a861a793b6a475a365a58374536453b372 box11395_15_gram6_run32_eq (box11395_15_gram6_run64_eq))

def box11395_15_gram6 : Tree 12 := .close 72 0x403143a9a4759364a583406374536453436164a993a861a7a176a475a365a583716376537453645396436543436164a9a475a365a58374536453436164a993a861a793b6a475a365a58374536453b372a1724361a365a5837463b26371636453436161a7a365a58371636453b372436161a7a365a583a17261726432438196b8a2768163865376536453653261326032
private theorem box11395_15_gram6_checked : box11395_15_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram6_run (by decide +kernel)

private def box11395_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram5_right.bind (run row11395Orientation.signs 8 0x40314381a365a5838163865365326132))).map Grid.toRows)
private def box11395_15_gram7_run0 : Option (Grid 12) := box11395_15_gram7_run0Rows.map Grid.ofRows
private theorem box11395_15_gram7_run0_eq : (box11395_15_gram5_right.bind (run row11395Orientation.signs 8 0x40314381a365a5838163865365326132)) = box11395_15_gram7_run0 := by decide +kernel

private theorem box11395_15_gram7_run : box11395_15_gram5_right.bind (run row11395Orientation.signs 8 0x40314381a365a5838163865365326132) = box11395_15_gram7_run0 :=
  box11395_15_gram7_run0_eq

private def box11395_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram7_run0 0 0 2 3 (46228133537917) false).map Grid.toRows)
private def box11395_15_gram7_left : Option (Grid 12) := box11395_15_gram7_leftRows.map Grid.ofRows
private theorem box11395_15_gram7_left_eq : splitChild? row11395Orientation.signs box11395_15_gram7_run0 0 0 2 3 (46228133537917) false = box11395_15_gram7_left := by decide +kernel

private def box11395_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram7_run0 0 0 2 3 (46228133537917) true).map Grid.toRows)
private def box11395_15_gram7_right : Option (Grid 12) := box11395_15_gram7_rightRows.map Grid.ofRows
private theorem box11395_15_gram7_right_eq : splitChild? row11395Orientation.signs box11395_15_gram7_run0 0 0 2 3 (46228133537917) true = box11395_15_gram7_right := by decide +kernel

private def box11395_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram7_left.bind (run row11395Orientation.signs 32 0x2164615421544263516364534253436164b9b4a9a475a583b46374536453ba72b372a2714361748064b9a365a583b463b2636453b3724361403161a7a365a583b2636453b372a172713270324361645096b861a7a286b2767285a365a5838653765364538253a172506265326432713261326032503240212130))).map Grid.toRows)
private def box11395_15_gram8_run0 : Option (Grid 12) := box11395_15_gram8_run0Rows.map Grid.ofRows
private theorem box11395_15_gram8_run0_eq : (box11395_15_gram7_left.bind (run row11395Orientation.signs 32 0x2164615421544263516364534253436164b9b4a9a475a583b46374536453ba72b372a2714361748064b9a365a583b463b2636453b3724361403161a7a365a583b2636453b372a172713270324361645096b861a7a286b2767285a365a5838653765364538253a172506265326432713261326032503240212130)) = box11395_15_gram8_run0 := by decide +kernel

private def box11395_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram8_run0.bind (run row11395Orientation.signs 29 0x2164615421544263516364534253436164b9b4a9a475a583b46374536453ba72b372a2714361748064b9a365a583b463b2636453b37243614031))).map Grid.toRows)
private def box11395_15_gram8_run32 : Option (Grid 12) := box11395_15_gram8_run32Rows.map Grid.ofRows
private theorem box11395_15_gram8_run32_eq : (box11395_15_gram8_run0.bind (run row11395Orientation.signs 29 0x2164615421544263516364534253436164b9b4a9a475a583b46374536453ba72b372a2714361748064b9a365a583b463b2636453b37243614031)) = box11395_15_gram8_run32 := by decide +kernel

private theorem box11395_15_gram8_run : box11395_15_gram7_left.bind (run row11395Orientation.signs 61 0x2164615421544263516364534253436164b9b4a9a475a583b46374536453ba72b372a2714361748064b9a365a583b463b2636453b3724361403161a7a365a583b2636453b372a172713270324361645096b861a7a286b2767285a365a5838653765364538253a172506265326432713261326032503240212130) = box11395_15_gram8_run32 :=
  run_from_eq row11395Orientation.signs 32 29 0x2164615421544263516364534253436164b9b4a9a475a583b46374536453ba72b372a2714361748064b9a365a583b463b2636453b3724361403161a7a365a583b2636453b372a172713270324361645096b861a7a286b2767285a365a5838653765364538253a172506265326432713261326032503240212130 box11395_15_gram8_run0_eq (box11395_15_gram8_run32_eq)

def box11395_15_gram8 : Tree 12 := .close 61 0x2164615421544263516364534253436164b9b4a9a475a583b46374536453ba72b372a2714361748064b9a365a583b463b2636453b3724361403161a7a365a583b2636453b372a172713270324361645096b861a7a286b2767285a365a5838653765364538253a172506265326432713261326032503240212130
private theorem box11395_15_gram8_checked : box11395_15_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram8_run (by decide +kernel)

private def box11395_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_15_gram9_run0 : Option (Grid 12) := box11395_15_gram9_run0Rows.map Grid.ofRows
private theorem box11395_15_gram9_run0_eq : (box11395_15_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_15_gram9_run0 := by decide +kernel

private theorem box11395_15_gram9_run : box11395_15_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_15_gram9_run0 :=
  box11395_15_gram9_run0_eq

def box11395_15_gram9 : Tree 12 := .close 3 0x304140212130
private theorem box11395_15_gram9_checked : box11395_15_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram9_run (by decide +kernel)

def box11395_15_gram7 : Tree 12 := .split 8 0x40314381a365a5838163865365326132 2 3 (46228133537917) box11395_15_gram8 box11395_15_gram9
private theorem box11395_15_gram7_checked : box11395_15_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11395_15_gram7_run box11395_15_gram7_left_eq box11395_15_gram7_right_eq box11395_15_gram8_checked box11395_15_gram9_checked

def box11395_15_gram5 : Tree 12 := .split 13 0x42104031a376a582a3724381a276728576538253653282712130 3 6 (-8805735804240) box11395_15_gram6 box11395_15_gram7
private theorem box11395_15_gram5_checked : box11395_15_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram5_run box11395_15_gram5_left_eq box11395_15_gram5_right_eq box11395_15_gram6_checked box11395_15_gram7_checked

private def box11395_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram4_right.bind (run row11395Orientation.signs 4 0x4031432140212130))).map Grid.toRows)
private def box11395_15_gram10_run0 : Option (Grid 12) := box11395_15_gram10_run0Rows.map Grid.ofRows
private theorem box11395_15_gram10_run0_eq : (box11395_15_gram4_right.bind (run row11395Orientation.signs 4 0x4031432140212130)) = box11395_15_gram10_run0 := by decide +kernel

private theorem box11395_15_gram10_run : box11395_15_gram4_right.bind (run row11395Orientation.signs 4 0x4031432140212130) = box11395_15_gram10_run0 :=
  box11395_15_gram10_run0_eq

def box11395_15_gram10 : Tree 12 := .close 4 0x4031432140212130
private theorem box11395_15_gram10_checked : box11395_15_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram10_run (by decide +kernel)

def box11395_15_gram4 : Tree 12 := .split 6 0x613032767653645265326032 2 3 (62579895122232) box11395_15_gram5 box11395_15_gram10
private theorem box11395_15_gram4_checked : box11395_15_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11395_15_gram4_run box11395_15_gram4_left_eq box11395_15_gram4_right_eq box11395_15_gram5_checked box11395_15_gram10_checked

def box11395_15_gram2 : Tree 12 := .split 6 0x327676538143653232767653 3 6 (-25613781454523) box11395_15_gram3 box11395_15_gram4
private theorem box11395_15_gram2_checked : box11395_15_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram2_run box11395_15_gram2_left_eq box11395_15_gram2_right_eq box11395_15_gram3_checked box11395_15_gram4_checked

private def box11395_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram1_right.bind (run row11395Orientation.signs 13 0x4031432070814031432081434031432032414031213032412130))).map Grid.toRows)
private def box11395_15_gram11_run0 : Option (Grid 12) := box11395_15_gram11_run0Rows.map Grid.ofRows
private theorem box11395_15_gram11_run0_eq : (box11395_15_gram1_right.bind (run row11395Orientation.signs 13 0x4031432070814031432081434031432032414031213032412130)) = box11395_15_gram11_run0 := by decide +kernel

private theorem box11395_15_gram11_run : box11395_15_gram1_right.bind (run row11395Orientation.signs 13 0x4031432070814031432081434031432032414031213032412130) = box11395_15_gram11_run0 :=
  box11395_15_gram11_run0_eq

private def box11395_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram11_run0 0 0 2 3 (80107499390045) false).map Grid.toRows)
private def box11395_15_gram11_left : Option (Grid 12) := box11395_15_gram11_leftRows.map Grid.ofRows
private theorem box11395_15_gram11_left_eq : splitChild? row11395Orientation.signs box11395_15_gram11_run0 0 0 2 3 (80107499390045) false = box11395_15_gram11_left := by decide +kernel

private def box11395_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram11_run0 0 0 2 3 (80107499390045) true).map Grid.toRows)
private def box11395_15_gram11_right : Option (Grid 12) := box11395_15_gram11_rightRows.map Grid.ofRows
private theorem box11395_15_gram11_right_eq : splitChild? row11395Orientation.signs box11395_15_gram11_run0 0 0 2 3 (80107499390045) true = box11395_15_gram11_right := by decide +kernel

private def box11395_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram11_left.bind (run row11395Orientation.signs 3 0x421082712130))).map Grid.toRows)
private def box11395_15_gram12_run0 : Option (Grid 12) := box11395_15_gram12_run0Rows.map Grid.ofRows
private theorem box11395_15_gram12_run0_eq : (box11395_15_gram11_left.bind (run row11395Orientation.signs 3 0x421082712130)) = box11395_15_gram12_run0 := by decide +kernel

private theorem box11395_15_gram12_run : box11395_15_gram11_left.bind (run row11395Orientation.signs 3 0x421082712130) = box11395_15_gram12_run0 :=
  box11395_15_gram12_run0_eq

private def box11395_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram12_run0 0 0 3 6 (41618401146609) false).map Grid.toRows)
private def box11395_15_gram12_left : Option (Grid 12) := box11395_15_gram12_leftRows.map Grid.ofRows
private theorem box11395_15_gram12_left_eq : splitChild? row11395Orientation.signs box11395_15_gram12_run0 0 0 3 6 (41618401146609) false = box11395_15_gram12_left := by decide +kernel

private def box11395_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram12_run0 0 0 3 6 (41618401146609) true).map Grid.toRows)
private def box11395_15_gram12_right : Option (Grid 12) := box11395_15_gram12_rightRows.map Grid.ofRows
private theorem box11395_15_gram12_right_eq : splitChild? row11395Orientation.signs box11395_15_gram12_run0 0 0 3 6 (41618401146609) true = box11395_15_gram12_right := by decide +kernel

private def box11395_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram12_left.bind (run row11395Orientation.signs 2 0x64526532))).map Grid.toRows)
private def box11395_15_gram13_run0 : Option (Grid 12) := box11395_15_gram13_run0Rows.map Grid.ofRows
private theorem box11395_15_gram13_run0_eq : (box11395_15_gram12_left.bind (run row11395Orientation.signs 2 0x64526532)) = box11395_15_gram13_run0 := by decide +kernel

private theorem box11395_15_gram13_run : box11395_15_gram12_left.bind (run row11395Orientation.signs 2 0x64526532) = box11395_15_gram13_run0 :=
  box11395_15_gram13_run0_eq

private def box11395_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram13_run0 0 0 2 3 (54991935671823) false).map Grid.toRows)
private def box11395_15_gram13_left : Option (Grid 12) := box11395_15_gram13_leftRows.map Grid.ofRows
private theorem box11395_15_gram13_left_eq : splitChild? row11395Orientation.signs box11395_15_gram13_run0 0 0 2 3 (54991935671823) false = box11395_15_gram13_left := by decide +kernel

private def box11395_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram13_run0 0 0 2 3 (54991935671823) true).map Grid.toRows)
private def box11395_15_gram13_right : Option (Grid 12) := box11395_15_gram13_rightRows.map Grid.ofRows
private theorem box11395_15_gram13_right_eq : splitChild? row11395Orientation.signs box11395_15_gram13_run0 0 0 2 3 (54991935671823) true = box11395_15_gram13_right := by decide +kernel

private def box11395_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram13_left.bind (run row11395Orientation.signs 8 0x81707032b27672857653825365322130))).map Grid.toRows)
private def box11395_15_gram14_run0 : Option (Grid 12) := box11395_15_gram14_run0Rows.map Grid.ofRows
private theorem box11395_15_gram14_run0_eq : (box11395_15_gram13_left.bind (run row11395Orientation.signs 8 0x81707032b27672857653825365322130)) = box11395_15_gram14_run0 := by decide +kernel

private theorem box11395_15_gram14_run : box11395_15_gram13_left.bind (run row11395Orientation.signs 8 0x81707032b27672857653825365322130) = box11395_15_gram14_run0 :=
  box11395_15_gram14_run0_eq

private def box11395_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram14_run0 0 0 3 6 (24810355496326) false).map Grid.toRows)
private def box11395_15_gram14_left : Option (Grid 12) := box11395_15_gram14_leftRows.map Grid.ofRows
private theorem box11395_15_gram14_left_eq : splitChild? row11395Orientation.signs box11395_15_gram14_run0 0 0 3 6 (24810355496326) false = box11395_15_gram14_left := by decide +kernel

private def box11395_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram14_run0 0 0 3 6 (24810355496326) true).map Grid.toRows)
private def box11395_15_gram14_right : Option (Grid 12) := box11395_15_gram14_rightRows.map Grid.ofRows
private theorem box11395_15_gram14_right_eq : splitChild? row11395Orientation.signs box11395_15_gram14_run0 0 0 3 6 (24810355496326) true = box11395_15_gram14_right := by decide +kernel

private def box11395_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram14_left.bind (run row11395Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724381))).map Grid.toRows)
private def box11395_15_gram15_run0 : Option (Grid 12) := box11395_15_gram15_run0Rows.map Grid.ofRows
private theorem box11395_15_gram15_run0_eq : (box11395_15_gram14_left.bind (run row11395Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724381)) = box11395_15_gram15_run0 := by decide +kernel

private theorem box11395_15_gram15_run : box11395_15_gram14_left.bind (run row11395Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724381) = box11395_15_gram15_run0 :=
  box11395_15_gram15_run0_eq

private def box11395_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram15_run0 0 0 2 3 (42434153812712) false).map Grid.toRows)
private def box11395_15_gram15_left : Option (Grid 12) := box11395_15_gram15_leftRows.map Grid.ofRows
private theorem box11395_15_gram15_left_eq : splitChild? row11395Orientation.signs box11395_15_gram15_run0 0 0 2 3 (42434153812712) false = box11395_15_gram15_left := by decide +kernel

private def box11395_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram15_run0 0 0 2 3 (42434153812712) true).map Grid.toRows)
private def box11395_15_gram15_right : Option (Grid 12) := box11395_15_gram15_rightRows.map Grid.ofRows
private theorem box11395_15_gram15_right_eq : splitChild? row11395Orientation.signs box11395_15_gram15_run0 0 0 2 3 (42434153812712) true = box11395_15_gram15_right := by decide +kernel

private def box11395_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram15_left.bind (run row11395Orientation.signs 32 0x84a6a48664a5a475847586a4a583a453845374536453a54343217480a4b9a365b46364534253ba72b372403143214210ba86a586a2867285b26386538253b3726532403143212130))).map Grid.toRows)
private def box11395_15_gram16_run0 : Option (Grid 12) := box11395_15_gram16_run0Rows.map Grid.ofRows
private theorem box11395_15_gram16_run0_eq : (box11395_15_gram15_left.bind (run row11395Orientation.signs 32 0x84a6a48664a5a475847586a4a583a453845374536453a54343217480a4b9a365b46364534253ba72b372403143214210ba86a586a2867285b26386538253b3726532403143212130)) = box11395_15_gram16_run0 := by decide +kernel

private def box11395_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram16_run0.bind (run row11395Orientation.signs 4 0x84a6a48664a5a475))).map Grid.toRows)
private def box11395_15_gram16_run32 : Option (Grid 12) := box11395_15_gram16_run32Rows.map Grid.ofRows
private theorem box11395_15_gram16_run32_eq : (box11395_15_gram16_run0.bind (run row11395Orientation.signs 4 0x84a6a48664a5a475)) = box11395_15_gram16_run32 := by decide +kernel

private theorem box11395_15_gram16_run : box11395_15_gram15_left.bind (run row11395Orientation.signs 36 0x84a6a48664a5a475847586a4a583a453845374536453a54343217480a4b9a365b46364534253ba72b372403143214210ba86a586a2867285b26386538253b3726532403143212130) = box11395_15_gram16_run32 :=
  run_from_eq row11395Orientation.signs 32 4 0x84a6a48664a5a475847586a4a583a453845374536453a54343217480a4b9a365b46364534253ba72b372403143214210ba86a586a2867285b26386538253b3726532403143212130 box11395_15_gram16_run0_eq (box11395_15_gram16_run32_eq)

def box11395_15_gram16 : Tree 12 := .close 36 0x84a6a48664a5a475847586a4a583a453845374536453a54343217480a4b9a365b46364534253ba72b372403143214210ba86a586a2867285b26386538253b3726532403143212130
private theorem box11395_15_gram16_checked : box11395_15_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram16_run (by decide +kernel)

private def box11395_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_15_gram17_run0 : Option (Grid 12) := box11395_15_gram17_run0Rows.map Grid.ofRows
private theorem box11395_15_gram17_run0_eq : (box11395_15_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_15_gram17_run0 := by decide +kernel

private theorem box11395_15_gram17_run : box11395_15_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_15_gram17_run0 :=
  box11395_15_gram17_run0_eq

def box11395_15_gram17 : Tree 12 := .close 3 0x304140212130
private theorem box11395_15_gram17_checked : box11395_15_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram17_run (by decide +kernel)

def box11395_15_gram15 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724381 2 3 (42434153812712) box11395_15_gram16 box11395_15_gram17
private theorem box11395_15_gram15_checked : box11395_15_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram15_run box11395_15_gram15_left_eq box11395_15_gram15_right_eq box11395_15_gram16_checked box11395_15_gram17_checked

private def box11395_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram14_right.bind (run row11395Orientation.signs 7 0xb263b372b263b372b263b3724210))).map Grid.toRows)
private def box11395_15_gram18_run0 : Option (Grid 12) := box11395_15_gram18_run0Rows.map Grid.ofRows
private theorem box11395_15_gram18_run0_eq : (box11395_15_gram14_right.bind (run row11395Orientation.signs 7 0xb263b372b263b372b263b3724210)) = box11395_15_gram18_run0 := by decide +kernel

private theorem box11395_15_gram18_run : box11395_15_gram14_right.bind (run row11395Orientation.signs 7 0xb263b372b263b372b263b3724210) = box11395_15_gram18_run0 :=
  box11395_15_gram18_run0_eq

private def box11395_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram18_run0 0 0 2 3 (42434153812712) false).map Grid.toRows)
private def box11395_15_gram18_left : Option (Grid 12) := box11395_15_gram18_leftRows.map Grid.ofRows
private theorem box11395_15_gram18_left_eq : splitChild? row11395Orientation.signs box11395_15_gram18_run0 0 0 2 3 (42434153812712) false = box11395_15_gram18_left := by decide +kernel

private def box11395_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram18_run0 0 0 2 3 (42434153812712) true).map Grid.toRows)
private def box11395_15_gram18_right : Option (Grid 12) := box11395_15_gram18_rightRows.map Grid.ofRows
private theorem box11395_15_gram18_right_eq : splitChild? row11395Orientation.signs box11395_15_gram18_run0 0 0 2 3 (42434153812712) true = box11395_15_gram18_right := by decide +kernel

private def box11395_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram18_left.bind (run row11395Orientation.signs 29 0x64a88475745364534321a4b9b4534253ba72b3724321b48074804210a28672858073b563b263b06386538253b372653270326032403143212130))).map Grid.toRows)
private def box11395_15_gram19_run0 : Option (Grid 12) := box11395_15_gram19_run0Rows.map Grid.ofRows
private theorem box11395_15_gram19_run0_eq : (box11395_15_gram18_left.bind (run row11395Orientation.signs 29 0x64a88475745364534321a4b9b4534253ba72b3724321b48074804210a28672858073b563b263b06386538253b372653270326032403143212130)) = box11395_15_gram19_run0 := by decide +kernel

private theorem box11395_15_gram19_run : box11395_15_gram18_left.bind (run row11395Orientation.signs 29 0x64a88475745364534321a4b9b4534253ba72b3724321b48074804210a28672858073b563b263b06386538253b372653270326032403143212130) = box11395_15_gram19_run0 :=
  box11395_15_gram19_run0_eq

def box11395_15_gram19 : Tree 12 := .close 29 0x64a88475745364534321a4b9b4534253ba72b3724321b48074804210a28672858073b563b263b06386538253b372653270326032403143212130
private theorem box11395_15_gram19_checked : box11395_15_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram19_run (by decide +kernel)

private def box11395_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_15_gram20_run0 : Option (Grid 12) := box11395_15_gram20_run0Rows.map Grid.ofRows
private theorem box11395_15_gram20_run0_eq : (box11395_15_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_15_gram20_run0 := by decide +kernel

private theorem box11395_15_gram20_run : box11395_15_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_15_gram20_run0 :=
  box11395_15_gram20_run0_eq

def box11395_15_gram20 : Tree 12 := .close 3 0x304140212130
private theorem box11395_15_gram20_checked : box11395_15_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram20_run (by decide +kernel)

def box11395_15_gram18 : Tree 12 := .split 7 0xb263b372b263b372b263b3724210 2 3 (42434153812712) box11395_15_gram19 box11395_15_gram20
private theorem box11395_15_gram18_checked : box11395_15_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box11395_15_gram18_run box11395_15_gram18_left_eq box11395_15_gram18_right_eq box11395_15_gram19_checked box11395_15_gram20_checked

def box11395_15_gram14 : Tree 12 := .split 8 0x81707032b27672857653825365322130 3 6 (24810355496326) box11395_15_gram15 box11395_15_gram18
private theorem box11395_15_gram14_checked : box11395_15_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram14_run box11395_15_gram14_left_eq box11395_15_gram14_right_eq box11395_15_gram15_checked box11395_15_gram18_checked

private def box11395_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram13_right.bind (run row11395Orientation.signs 5 0x20414031432121304320))).map Grid.toRows)
private def box11395_15_gram21_run0 : Option (Grid 12) := box11395_15_gram21_run0Rows.map Grid.ofRows
private theorem box11395_15_gram21_run0_eq : (box11395_15_gram13_right.bind (run row11395Orientation.signs 5 0x20414031432121304320)) = box11395_15_gram21_run0 := by decide +kernel

private theorem box11395_15_gram21_run : box11395_15_gram13_right.bind (run row11395Orientation.signs 5 0x20414031432121304320) = box11395_15_gram21_run0 :=
  box11395_15_gram21_run0_eq

def box11395_15_gram21 : Tree 12 := .close 5 0x20414031432121304320
private theorem box11395_15_gram21_checked : box11395_15_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram21_run (by decide +kernel)

def box11395_15_gram13 : Tree 12 := .split 2 0x64526532 2 3 (54991935671823) box11395_15_gram14 box11395_15_gram21
private theorem box11395_15_gram13_checked : box11395_15_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram13_run box11395_15_gram13_left_eq box11395_15_gram13_right_eq box11395_15_gram14_checked box11395_15_gram21_checked

private theorem box11395_15_gram22_run : box11395_15_gram12_right.bind (run row11395Orientation.signs 0 0x0) = box11395_15_gram12_right :=
  run_from_zero row11395Orientation.signs 0 box11395_15_gram12_right

private def box11395_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram12_right 0 0 2 3 (54991935671823) false).map Grid.toRows)
private def box11395_15_gram22_left : Option (Grid 12) := box11395_15_gram22_leftRows.map Grid.ofRows
private theorem box11395_15_gram22_left_eq : splitChild? row11395Orientation.signs box11395_15_gram12_right 0 0 2 3 (54991935671823) false = box11395_15_gram22_left := by decide +kernel

private def box11395_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram12_right 0 0 2 3 (54991935671823) true).map Grid.toRows)
private def box11395_15_gram22_right : Option (Grid 12) := box11395_15_gram22_rightRows.map Grid.ofRows
private theorem box11395_15_gram22_right_eq : splitChild? row11395Orientation.signs box11395_15_gram12_right 0 0 2 3 (54991935671823) true = box11395_15_gram22_right := by decide +kernel

private def box11395_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram22_left.bind (run row11395Orientation.signs 10 0x42104031438181707032b2767285765382532130))).map Grid.toRows)
private def box11395_15_gram23_run0 : Option (Grid 12) := box11395_15_gram23_run0Rows.map Grid.ofRows
private theorem box11395_15_gram23_run0_eq : (box11395_15_gram22_left.bind (run row11395Orientation.signs 10 0x42104031438181707032b2767285765382532130)) = box11395_15_gram23_run0 := by decide +kernel

private theorem box11395_15_gram23_run : box11395_15_gram22_left.bind (run row11395Orientation.signs 10 0x42104031438181707032b2767285765382532130) = box11395_15_gram23_run0 :=
  box11395_15_gram23_run0_eq

private def box11395_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram23_run0 0 0 3 6 (58426446796892) false).map Grid.toRows)
private def box11395_15_gram23_left : Option (Grid 12) := box11395_15_gram23_leftRows.map Grid.ofRows
private theorem box11395_15_gram23_left_eq : splitChild? row11395Orientation.signs box11395_15_gram23_run0 0 0 3 6 (58426446796892) false = box11395_15_gram23_left := by decide +kernel

private def box11395_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram23_run0 0 0 3 6 (58426446796892) true).map Grid.toRows)
private def box11395_15_gram23_right : Option (Grid 12) := box11395_15_gram23_rightRows.map Grid.ofRows
private theorem box11395_15_gram23_right_eq : splitChild? row11395Orientation.signs box11395_15_gram23_run0 0 0 3 6 (58426446796892) true = box11395_15_gram23_right := by decide +kernel

private def box11395_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram23_left.bind (run row11395Orientation.signs 12 0xb263b372b084b263b372b263b372b263b372b263b372b072))).map Grid.toRows)
private def box11395_15_gram24_run0 : Option (Grid 12) := box11395_15_gram24_run0Rows.map Grid.ofRows
private theorem box11395_15_gram24_run0_eq : (box11395_15_gram23_left.bind (run row11395Orientation.signs 12 0xb263b372b084b263b372b263b372b263b372b263b372b072)) = box11395_15_gram24_run0 := by decide +kernel

private theorem box11395_15_gram24_run : box11395_15_gram23_left.bind (run row11395Orientation.signs 12 0xb263b372b084b263b372b263b372b263b372b263b372b072) = box11395_15_gram24_run0 :=
  box11395_15_gram24_run0_eq

private def box11395_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram24_run0 0 0 2 3 (42434153812712) false).map Grid.toRows)
private def box11395_15_gram24_left : Option (Grid 12) := box11395_15_gram24_leftRows.map Grid.ofRows
private theorem box11395_15_gram24_left_eq : splitChild? row11395Orientation.signs box11395_15_gram24_run0 0 0 2 3 (42434153812712) false = box11395_15_gram24_left := by decide +kernel

private def box11395_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram24_run0 0 0 2 3 (42434153812712) true).map Grid.toRows)
private def box11395_15_gram24_right : Option (Grid 12) := box11395_15_gram24_rightRows.map Grid.ofRows
private theorem box11395_15_gram24_right_eq : splitChild? row11395Orientation.signs box11395_15_gram24_run0 0 0 2 3 (42434153812712) true = box11395_15_gram24_right := by decide +kernel

private def box11395_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram24_left.bind (run row11395Orientation.signs 32 0xb4a9ba86b475a47586a464b3ba83745364324310a4b964b840b8b4758475a36580b3ba83b56374534253b872b372b072a36270324031432174804210a586a286ba767285b08480b3b263b063865376538253b3726532703260324031432140212130))).map Grid.toRows)
private def box11395_15_gram25_run0 : Option (Grid 12) := box11395_15_gram25_run0Rows.map Grid.ofRows
private theorem box11395_15_gram25_run0_eq : (box11395_15_gram24_left.bind (run row11395Orientation.signs 32 0xb4a9ba86b475a47586a464b3ba83745364324310a4b964b840b8b4758475a36580b3ba83b56374534253b872b372b072a36270324031432174804210a586a286ba767285b08480b3b263b063865376538253b3726532703260324031432140212130)) = box11395_15_gram25_run0 := by decide +kernel

private def box11395_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram25_run0.bind (run row11395Orientation.signs 17 0xb4a9ba86b475a47586a464b3ba83745364324310a4b964b840b8b4758475a36580b3))).map Grid.toRows)
private def box11395_15_gram25_run32 : Option (Grid 12) := box11395_15_gram25_run32Rows.map Grid.ofRows
private theorem box11395_15_gram25_run32_eq : (box11395_15_gram25_run0.bind (run row11395Orientation.signs 17 0xb4a9ba86b475a47586a464b3ba83745364324310a4b964b840b8b4758475a36580b3)) = box11395_15_gram25_run32 := by decide +kernel

private theorem box11395_15_gram25_run : box11395_15_gram24_left.bind (run row11395Orientation.signs 49 0xb4a9ba86b475a47586a464b3ba83745364324310a4b964b840b8b4758475a36580b3ba83b56374534253b872b372b072a36270324031432174804210a586a286ba767285b08480b3b263b063865376538253b3726532703260324031432140212130) = box11395_15_gram25_run32 :=
  run_from_eq row11395Orientation.signs 32 17 0xb4a9ba86b475a47586a464b3ba83745364324310a4b964b840b8b4758475a36580b3ba83b56374534253b872b372b072a36270324031432174804210a586a286ba767285b08480b3b263b063865376538253b3726532703260324031432140212130 box11395_15_gram25_run0_eq (box11395_15_gram25_run32_eq)

def box11395_15_gram25 : Tree 12 := .close 49 0xb4a9ba86b475a47586a464b3ba83745364324310a4b964b840b8b4758475a36580b3ba83b56374534253b872b372b072a36270324031432174804210a586a286ba767285b08480b3b263b063865376538253b3726532703260324031432140212130
private theorem box11395_15_gram25_checked : box11395_15_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram25_run (by decide +kernel)

private def box11395_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_15_gram26_run0 : Option (Grid 12) := box11395_15_gram26_run0Rows.map Grid.ofRows
private theorem box11395_15_gram26_run0_eq : (box11395_15_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_15_gram26_run0 := by decide +kernel

private theorem box11395_15_gram26_run : box11395_15_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_15_gram26_run0 :=
  box11395_15_gram26_run0_eq

def box11395_15_gram26 : Tree 12 := .close 3 0x304140212130
private theorem box11395_15_gram26_checked : box11395_15_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram26_run (by decide +kernel)

def box11395_15_gram24 : Tree 12 := .split 12 0xb263b372b084b263b372b263b372b263b372b263b372b072 2 3 (42434153812712) box11395_15_gram25 box11395_15_gram26
private theorem box11395_15_gram24_checked : box11395_15_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram24_run box11395_15_gram24_left_eq box11395_15_gram24_right_eq box11395_15_gram25_checked box11395_15_gram26_checked

private def box11395_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram23_right.bind (run row11395Orientation.signs 14 0xb084b263b372b263b372b263b372b263b372b263b372b263b372b072))).map Grid.toRows)
private def box11395_15_gram27_run0 : Option (Grid 12) := box11395_15_gram27_run0Rows.map Grid.ofRows
private theorem box11395_15_gram27_run0_eq : (box11395_15_gram23_right.bind (run row11395Orientation.signs 14 0xb084b263b372b263b372b263b372b263b372b263b372b263b372b072)) = box11395_15_gram27_run0 := by decide +kernel

private theorem box11395_15_gram27_run : box11395_15_gram23_right.bind (run row11395Orientation.signs 14 0xb084b263b372b263b372b263b372b263b372b263b372b263b372b072) = box11395_15_gram27_run0 :=
  box11395_15_gram27_run0_eq

private def box11395_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram27_run0 0 0 2 3 (42434153812712) false).map Grid.toRows)
private def box11395_15_gram27_left : Option (Grid 12) := box11395_15_gram27_leftRows.map Grid.ofRows
private theorem box11395_15_gram27_left_eq : splitChild? row11395Orientation.signs box11395_15_gram27_run0 0 0 2 3 (42434153812712) false = box11395_15_gram27_left := by decide +kernel

private def box11395_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_15_gram27_run0 0 0 2 3 (42434153812712) true).map Grid.toRows)
private def box11395_15_gram27_right : Option (Grid 12) := box11395_15_gram27_rightRows.map Grid.ofRows
private theorem box11395_15_gram27_right_eq : splitChild? row11395Orientation.signs box11395_15_gram27_run0 0 0 2 3 (42434153812712) true = box11395_15_gram27_right := by decide +kernel

private def box11395_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram27_left.bind (run row11395Orientation.signs 32 0x215442b351b3b573b563b263b372b3626532b13232b1b231432121b7b194b263425391b2b372b432b132431040b884759184b084b15480b3b26374534253924393b2b872b372b072b5327132703240314321b4807480421092b893b692b67285b08480b3b263b0638253b3725132703260324031432140212130))).map Grid.toRows)
private def box11395_15_gram28_run0 : Option (Grid 12) := box11395_15_gram28_run0Rows.map Grid.ofRows
private theorem box11395_15_gram28_run0_eq : (box11395_15_gram27_left.bind (run row11395Orientation.signs 32 0x215442b351b3b573b563b263b372b3626532b13232b1b231432121b7b194b263425391b2b372b432b132431040b884759184b084b15480b3b26374534253924393b2b872b372b072b5327132703240314321b4807480421092b893b692b67285b08480b3b263b0638253b3725132703260324031432140212130)) = box11395_15_gram28_run0 := by decide +kernel

private def box11395_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram28_run0.bind (run row11395Orientation.signs 29 0x215442b351b3b573b563b263b372b3626532b13232b1b231432121b7b194b263425391b2b372b432b132431040b884759184b084b15480b3b263))).map Grid.toRows)
private def box11395_15_gram28_run32 : Option (Grid 12) := box11395_15_gram28_run32Rows.map Grid.ofRows
private theorem box11395_15_gram28_run32_eq : (box11395_15_gram28_run0.bind (run row11395Orientation.signs 29 0x215442b351b3b573b563b263b372b3626532b13232b1b231432121b7b194b263425391b2b372b432b132431040b884759184b084b15480b3b263)) = box11395_15_gram28_run32 := by decide +kernel

private theorem box11395_15_gram28_run : box11395_15_gram27_left.bind (run row11395Orientation.signs 61 0x215442b351b3b573b563b263b372b3626532b13232b1b231432121b7b194b263425391b2b372b432b132431040b884759184b084b15480b3b26374534253924393b2b872b372b072b5327132703240314321b4807480421092b893b692b67285b08480b3b263b0638253b3725132703260324031432140212130) = box11395_15_gram28_run32 :=
  run_from_eq row11395Orientation.signs 32 29 0x215442b351b3b573b563b263b372b3626532b13232b1b231432121b7b194b263425391b2b372b432b132431040b884759184b084b15480b3b26374534253924393b2b872b372b072b5327132703240314321b4807480421092b893b692b67285b08480b3b263b0638253b3725132703260324031432140212130 box11395_15_gram28_run0_eq (box11395_15_gram28_run32_eq)

def box11395_15_gram28 : Tree 12 := .close 61 0x215442b351b3b573b563b263b372b3626532b13232b1b231432121b7b194b263425391b2b372b432b132431040b884759184b084b15480b3b26374534253924393b2b872b372b072b5327132703240314321b4807480421092b893b692b67285b08480b3b263b0638253b3725132703260324031432140212130
private theorem box11395_15_gram28_checked : box11395_15_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box11395_15_gram28_run (by decide +kernel)

private def box11395_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram27_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_15_gram29_run0 : Option (Grid 12) := box11395_15_gram29_run0Rows.map Grid.ofRows
private theorem box11395_15_gram29_run0_eq : (box11395_15_gram27_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_15_gram29_run0 := by decide +kernel

private theorem box11395_15_gram29_run : box11395_15_gram27_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_15_gram29_run0 :=
  box11395_15_gram29_run0_eq

def box11395_15_gram29 : Tree 12 := .close 3 0x304140212130
private theorem box11395_15_gram29_checked : box11395_15_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram29_run (by decide +kernel)

def box11395_15_gram27 : Tree 12 := .split 14 0xb084b263b372b263b372b263b372b263b372b263b372b263b372b072 2 3 (42434153812712) box11395_15_gram28 box11395_15_gram29
private theorem box11395_15_gram27_checked : box11395_15_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box11395_15_gram27_run box11395_15_gram27_left_eq box11395_15_gram27_right_eq box11395_15_gram28_checked box11395_15_gram29_checked

def box11395_15_gram23 : Tree 12 := .split 10 0x42104031438181707032b2767285765382532130 3 6 (58426446796892) box11395_15_gram24 box11395_15_gram27
private theorem box11395_15_gram23_checked : box11395_15_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram23_run box11395_15_gram23_left_eq box11395_15_gram23_right_eq box11395_15_gram24_checked box11395_15_gram27_checked

private def box11395_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram22_right.bind (run row11395Orientation.signs 5 0x20414031432121304320))).map Grid.toRows)
private def box11395_15_gram30_run0 : Option (Grid 12) := box11395_15_gram30_run0Rows.map Grid.ofRows
private theorem box11395_15_gram30_run0_eq : (box11395_15_gram22_right.bind (run row11395Orientation.signs 5 0x20414031432121304320)) = box11395_15_gram30_run0 := by decide +kernel

private theorem box11395_15_gram30_run : box11395_15_gram22_right.bind (run row11395Orientation.signs 5 0x20414031432121304320) = box11395_15_gram30_run0 :=
  box11395_15_gram30_run0_eq

def box11395_15_gram30 : Tree 12 := .close 5 0x20414031432121304320
private theorem box11395_15_gram30_checked : box11395_15_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram30_run (by decide +kernel)

def box11395_15_gram22 : Tree 12 := .split 0 0x0 2 3 (54991935671823) box11395_15_gram23 box11395_15_gram30
private theorem box11395_15_gram22_checked : box11395_15_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box11395_15_gram22_run box11395_15_gram22_left_eq box11395_15_gram22_right_eq box11395_15_gram23_checked box11395_15_gram30_checked

def box11395_15_gram12 : Tree 12 := .split 3 0x421082712130 3 6 (41618401146609) box11395_15_gram13 box11395_15_gram22
private theorem box11395_15_gram12_checked : box11395_15_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram12_run box11395_15_gram12_left_eq box11395_15_gram12_right_eq box11395_15_gram13_checked box11395_15_gram22_checked

private def box11395_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_15_gram11_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_15_gram31_run0 : Option (Grid 12) := box11395_15_gram31_run0Rows.map Grid.ofRows
private theorem box11395_15_gram31_run0_eq : (box11395_15_gram11_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_15_gram31_run0 := by decide +kernel

private theorem box11395_15_gram31_run : box11395_15_gram11_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_15_gram31_run0 :=
  box11395_15_gram31_run0_eq

def box11395_15_gram31 : Tree 12 := .close 1 0x7230
private theorem box11395_15_gram31_checked : box11395_15_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box11395_15_gram31_run (by decide +kernel)

def box11395_15_gram11 : Tree 12 := .split 13 0x4031432070814031432081434031432032414031213032412130 2 3 (80107499390045) box11395_15_gram12 box11395_15_gram31
private theorem box11395_15_gram11_checked : box11395_15_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_15_gram11_run box11395_15_gram11_left_eq box11395_15_gram11_right_eq box11395_15_gram12_checked box11395_15_gram31_checked

def box11395_15_gram1 : Tree 12 := .split 0 0x0 3 6 (8002309846043) box11395_15_gram2 box11395_15_gram11
theorem box11395_15_gram1_checked : box11395_15_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_15_gram1_run box11395_15_gram1_left_eq box11395_15_gram1_right_eq box11395_15_gram2_checked box11395_15_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
