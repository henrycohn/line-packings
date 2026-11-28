module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box14.Bounds

/-! # Gram checks for row 11395 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11395_14_gram1_run : box11395_14_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_14_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_14_gram0_left

private def box11395_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram0_left 0 0 3 6 (5021993654726) false).map Grid.toRows)
private def box11395_14_gram1_left : Option (Grid 12) := box11395_14_gram1_leftRows.map Grid.ofRows
private theorem box11395_14_gram1_left_eq : splitChild? row11395Orientation.signs box11395_14_gram0_left 0 0 3 6 (5021993654726) false = box11395_14_gram1_left := by decide +kernel

private def box11395_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram0_left 0 0 3 6 (5021993654726) true).map Grid.toRows)
private def box11395_14_gram1_right : Option (Grid 12) := box11395_14_gram1_rightRows.map Grid.ofRows
private theorem box11395_14_gram1_right_eq : splitChild? row11395Orientation.signs box11395_14_gram0_left 0 0 3 6 (5021993654726) true = box11395_14_gram1_right := by decide +kernel

private def box11395_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram1_left.bind (run row11395Orientation.signs 5 0x32767653653232767653))).map Grid.toRows)
private def box11395_14_gram2_run0 : Option (Grid 12) := box11395_14_gram2_run0Rows.map Grid.ofRows
private theorem box11395_14_gram2_run0_eq : (box11395_14_gram1_left.bind (run row11395Orientation.signs 5 0x32767653653232767653)) = box11395_14_gram2_run0 := by decide +kernel

private theorem box11395_14_gram2_run : box11395_14_gram1_left.bind (run row11395Orientation.signs 5 0x32767653653232767653) = box11395_14_gram2_run0 :=
  box11395_14_gram2_run0_eq

private def box11395_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram2_run0 0 0 3 6 (-29029244359904) false).map Grid.toRows)
private def box11395_14_gram2_left : Option (Grid 12) := box11395_14_gram2_leftRows.map Grid.ofRows
private theorem box11395_14_gram2_left_eq : splitChild? row11395Orientation.signs box11395_14_gram2_run0 0 0 3 6 (-29029244359904) false = box11395_14_gram2_left := by decide +kernel

private def box11395_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram2_run0 0 0 3 6 (-29029244359904) true).map Grid.toRows)
private def box11395_14_gram2_right : Option (Grid 12) := box11395_14_gram2_rightRows.map Grid.ofRows
private theorem box11395_14_gram2_right_eq : splitChild? row11395Orientation.signs box11395_14_gram2_run0 0 0 3 6 (-29029244359904) true = box11395_14_gram2_right := by decide +kernel

private def box11395_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram2_left.bind (run row11395Orientation.signs 32 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a49861a798a695a67285a4757465a365a783a58386736573b263716321638653765364538253b3726372a1726532713261324361213096b861a721a7a276327672856475a365a5836573b263865376538253b3726372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032))).map Grid.toRows)
private def box11395_14_gram3_run0 : Option (Grid 12) := box11395_14_gram3_run0Rows.map Grid.ofRows
private theorem box11395_14_gram3_run0_eq : (box11395_14_gram2_left.bind (run row11395Orientation.signs 32 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a49861a798a695a67285a4757465a365a783a58386736573b263716321638653765364538253b3726372a1726532713261324361213096b861a721a7a276327672856475a365a5836573b263865376538253b3726372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032)) = box11395_14_gram3_run0 := by decide +kernel

private def box11395_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram3_run0.bind (run row11395Orientation.signs 32 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a49861a798a695a67285a4757465a365a783a58386736573b263716321638653765364538253b3726372a1726532713261324361213096b861a721a7a27632767285))).map Grid.toRows)
private def box11395_14_gram3_run32 : Option (Grid 12) := box11395_14_gram3_run32Rows.map Grid.ofRows
private theorem box11395_14_gram3_run32_eq : (box11395_14_gram3_run0.bind (run row11395Orientation.signs 32 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a49861a798a695a67285a4757465a365a783a58386736573b263716321638653765364538253b3726372a1726532713261324361213096b861a721a7a27632767285)) = box11395_14_gram3_run32 := by decide +kernel

private def box11395_14_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram3_run32.bind (run row11395Orientation.signs 20 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a498))).map Grid.toRows)
private def box11395_14_gram3_run64 : Option (Grid 12) := box11395_14_gram3_run64Rows.map Grid.ofRows
private theorem box11395_14_gram3_run64_eq : (box11395_14_gram3_run32.bind (run row11395Orientation.signs 20 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a498)) = box11395_14_gram3_run64 := by decide +kernel

private theorem box11395_14_gram3_run : box11395_14_gram2_left.bind (run row11395Orientation.signs 84 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a49861a798a695a67285a4757465a365a783a58386736573b263716321638653765364538253b3726372a1726532713261324361213096b861a721a7a276327672856475a365a5836573b263865376538253b3726372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032) = box11395_14_gram3_run64 :=
  run_from_eq row11395Orientation.signs 32 52 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a49861a798a695a67285a4757465a365a783a58386736573b263716321638653765364538253b3726372a1726532713261324361213096b861a721a7a276327672856475a365a5836573b263865376538253b3726372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032 box11395_14_gram3_run0_eq (run_from_eq row11395Orientation.signs 32 20 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a49861a798a695a67285a4757465a365a783a58386736573b263716321638653765364538253b3726372a1726532713261324361213096b861a721a7a27632767285 box11395_14_gram3_run32_eq (box11395_14_gram3_run64_eq))

def box11395_14_gram3 : Tree 12 := .close 84 0x32977285927497649364975474536453825342536372973265324361321064a996b892b893a8a49861a798a695a67285a4757465a365a783a58386736573b263716321638653765364538253b3726372a1726532713261324361213096b861a721a7a276327672856475a365a5836573b263865376538253b3726372a1726172a562645265326132617061302130a376a2763276a365826586736573b26372637653706265326032
private theorem box11395_14_gram3_checked : box11395_14_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram3_run (by decide +kernel)

private def box11395_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram2_right.bind (run row11395Orientation.signs 6 0x645265326130327676536032))).map Grid.toRows)
private def box11395_14_gram4_run0 : Option (Grid 12) := box11395_14_gram4_run0Rows.map Grid.ofRows
private theorem box11395_14_gram4_run0_eq : (box11395_14_gram2_right.bind (run row11395Orientation.signs 6 0x645265326130327676536032)) = box11395_14_gram4_run0 := by decide +kernel

private theorem box11395_14_gram4_run : box11395_14_gram2_right.bind (run row11395Orientation.signs 6 0x645265326130327676536032) = box11395_14_gram4_run0 :=
  box11395_14_gram4_run0_eq

private def box11395_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram4_run0 0 0 2 3 (62079065832530) false).map Grid.toRows)
private def box11395_14_gram4_left : Option (Grid 12) := box11395_14_gram4_leftRows.map Grid.ofRows
private theorem box11395_14_gram4_left_eq : splitChild? row11395Orientation.signs box11395_14_gram4_run0 0 0 2 3 (62079065832530) false = box11395_14_gram4_left := by decide +kernel

private def box11395_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram4_run0 0 0 2 3 (62079065832530) true).map Grid.toRows)
private def box11395_14_gram4_right : Option (Grid 12) := box11395_14_gram4_rightRows.map Grid.ofRows
private theorem box11395_14_gram4_right_eq : splitChild? row11395Orientation.signs box11395_14_gram4_run0 0 0 2 3 (62079065832530) true = box11395_14_gram4_right := by decide +kernel

private def box11395_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram4_left.bind (run row11395Orientation.signs 10 0x42104031a582a276728576538253653282712130))).map Grid.toRows)
private def box11395_14_gram5_run0 : Option (Grid 12) := box11395_14_gram5_run0Rows.map Grid.ofRows
private theorem box11395_14_gram5_run0_eq : (box11395_14_gram4_left.bind (run row11395Orientation.signs 10 0x42104031a582a276728576538253653282712130)) = box11395_14_gram5_run0 := by decide +kernel

private theorem box11395_14_gram5_run : box11395_14_gram4_left.bind (run row11395Orientation.signs 10 0x42104031a582a276728576538253653282712130) = box11395_14_gram5_run0 :=
  box11395_14_gram5_run0_eq

private def box11395_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram5_run0 0 0 3 6 (-12003625352589) false).map Grid.toRows)
private def box11395_14_gram5_left : Option (Grid 12) := box11395_14_gram5_leftRows.map Grid.ofRows
private theorem box11395_14_gram5_left_eq : splitChild? row11395Orientation.signs box11395_14_gram5_run0 0 0 3 6 (-12003625352589) false = box11395_14_gram5_left := by decide +kernel

private def box11395_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram5_run0 0 0 3 6 (-12003625352589) true).map Grid.toRows)
private def box11395_14_gram5_right : Option (Grid 12) := box11395_14_gram5_rightRows.map Grid.ofRows
private theorem box11395_14_gram5_right_eq : splitChild? row11395Orientation.signs box11395_14_gram5_run0 0 0 3 6 (-12003625352589) true = box11395_14_gram5_right := by decide +kernel

private def box11395_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram5_left.bind (run row11395Orientation.signs 32 0x43a9a4759364a5837453645365324361321064a996b893a861a7a475a365a583716321637653745364536532746143612130321021636453436161a793b6a365a58371636453436161a7a365a583a172617264324381a276a365816386537653645365326132))).map Grid.toRows)
private def box11395_14_gram6_run0 : Option (Grid 12) := box11395_14_gram6_run0Rows.map Grid.ofRows
private theorem box11395_14_gram6_run0_eq : (box11395_14_gram5_left.bind (run row11395Orientation.signs 32 0x43a9a4759364a5837453645365324361321064a996b893a861a7a475a365a583716321637653745364536532746143612130321021636453436161a793b6a365a58371636453436161a7a365a583a172617264324381a276a365816386537653645365326132)) = box11395_14_gram6_run0 := by decide +kernel

private def box11395_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram6_run0.bind (run row11395Orientation.signs 19 0x43a9a4759364a5837453645365324361321064a996b893a861a7a475a365a583716321637653))).map Grid.toRows)
private def box11395_14_gram6_run32 : Option (Grid 12) := box11395_14_gram6_run32Rows.map Grid.ofRows
private theorem box11395_14_gram6_run32_eq : (box11395_14_gram6_run0.bind (run row11395Orientation.signs 19 0x43a9a4759364a5837453645365324361321064a996b893a861a7a475a365a583716321637653)) = box11395_14_gram6_run32 := by decide +kernel

private theorem box11395_14_gram6_run : box11395_14_gram5_left.bind (run row11395Orientation.signs 51 0x43a9a4759364a5837453645365324361321064a996b893a861a7a475a365a583716321637653745364536532746143612130321021636453436161a793b6a365a58371636453436161a7a365a583a172617264324381a276a365816386537653645365326132) = box11395_14_gram6_run32 :=
  run_from_eq row11395Orientation.signs 32 19 0x43a9a4759364a5837453645365324361321064a996b893a861a7a475a365a583716321637653745364536532746143612130321021636453436161a793b6a365a58371636453436161a7a365a583a172617264324381a276a365816386537653645365326132 box11395_14_gram6_run0_eq (box11395_14_gram6_run32_eq)

def box11395_14_gram6 : Tree 12 := .close 51 0x43a9a4759364a5837453645365324361321064a996b893a861a7a475a365a583716321637653745364536532746143612130321021636453436161a793b6a365a58371636453436161a7a365a583a172617264324381a276a365816386537653645365326132
private theorem box11395_14_gram6_checked : box11395_14_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram6_run (by decide +kernel)

private def box11395_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram5_right.bind (run row11395Orientation.signs 13 0x4031a365a5834381a365a583a276a36581638653765365326132))).map Grid.toRows)
private def box11395_14_gram7_run0 : Option (Grid 12) := box11395_14_gram7_run0Rows.map Grid.ofRows
private theorem box11395_14_gram7_run0_eq : (box11395_14_gram5_right.bind (run row11395Orientation.signs 13 0x4031a365a5834381a365a583a276a36581638653765365326132)) = box11395_14_gram7_run0 := by decide +kernel

private theorem box11395_14_gram7_run : box11395_14_gram5_right.bind (run row11395Orientation.signs 13 0x4031a365a5834381a365a583a276a36581638653765365326132) = box11395_14_gram7_run0 :=
  box11395_14_gram7_run0_eq

private def box11395_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram7_run0 0 0 2 3 (45428714045620) false).map Grid.toRows)
private def box11395_14_gram7_left : Option (Grid 12) := box11395_14_gram7_leftRows.map Grid.ofRows
private theorem box11395_14_gram7_left_eq : splitChild? row11395Orientation.signs box11395_14_gram7_run0 0 0 2 3 (45428714045620) false = box11395_14_gram7_left := by decide +kernel

private def box11395_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram7_run0 0 0 2 3 (45428714045620) true).map Grid.toRows)
private def box11395_14_gram7_right : Option (Grid 12) := box11395_14_gram7_rightRows.map Grid.ofRows
private theorem box11395_14_gram7_right_eq : splitChild? row11395Orientation.signs box11395_14_gram7_run0 0 0 2 3 (45428714045620) true = box11395_14_gram7_right := by decide +kernel

private def box11395_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram7_left.bind (run row11395Orientation.signs 32 0x4362436164b9b4a9a475a583b463745364534253ba72b3727432a271436164b961a7a365a583b463b263716364534253b372a1724361645096b861a7a286b2767285a365a583b2638653765364538253a172506265326432713261326032503240212130))).map Grid.toRows)
private def box11395_14_gram8_run0 : Option (Grid 12) := box11395_14_gram8_run0Rows.map Grid.ofRows
private theorem box11395_14_gram8_run0_eq : (box11395_14_gram7_left.bind (run row11395Orientation.signs 32 0x4362436164b9b4a9a475a583b463745364534253ba72b3727432a271436164b961a7a365a583b463b263716364534253b372a1724361645096b861a7a286b2767285a365a583b2638653765364538253a172506265326432713261326032503240212130)) = box11395_14_gram8_run0 := by decide +kernel

private def box11395_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram8_run0.bind (run row11395Orientation.signs 18 0x4362436164b9b4a9a475a583b463745364534253ba72b3727432a271436164b961a7a365))).map Grid.toRows)
private def box11395_14_gram8_run32 : Option (Grid 12) := box11395_14_gram8_run32Rows.map Grid.ofRows
private theorem box11395_14_gram8_run32_eq : (box11395_14_gram8_run0.bind (run row11395Orientation.signs 18 0x4362436164b9b4a9a475a583b463745364534253ba72b3727432a271436164b961a7a365)) = box11395_14_gram8_run32 := by decide +kernel

private theorem box11395_14_gram8_run : box11395_14_gram7_left.bind (run row11395Orientation.signs 50 0x4362436164b9b4a9a475a583b463745364534253ba72b3727432a271436164b961a7a365a583b463b263716364534253b372a1724361645096b861a7a286b2767285a365a583b2638653765364538253a172506265326432713261326032503240212130) = box11395_14_gram8_run32 :=
  run_from_eq row11395Orientation.signs 32 18 0x4362436164b9b4a9a475a583b463745364534253ba72b3727432a271436164b961a7a365a583b463b263716364534253b372a1724361645096b861a7a286b2767285a365a583b2638653765364538253a172506265326432713261326032503240212130 box11395_14_gram8_run0_eq (box11395_14_gram8_run32_eq)

def box11395_14_gram8 : Tree 12 := .close 50 0x4362436164b9b4a9a475a583b463745364534253ba72b3727432a271436164b961a7a365a583b463b263716364534253b372a1724361645096b861a7a286b2767285a365a583b2638653765364538253a172506265326432713261326032503240212130
private theorem box11395_14_gram8_checked : box11395_14_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram8_run (by decide +kernel)

private def box11395_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram9_run0 : Option (Grid 12) := box11395_14_gram9_run0Rows.map Grid.ofRows
private theorem box11395_14_gram9_run0_eq : (box11395_14_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram9_run0 := by decide +kernel

private theorem box11395_14_gram9_run : box11395_14_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram9_run0 :=
  box11395_14_gram9_run0_eq

def box11395_14_gram9 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram9_checked : box11395_14_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram9_run (by decide +kernel)

def box11395_14_gram7 : Tree 12 := .split 13 0x4031a365a5834381a365a583a276a36581638653765365326132 2 3 (45428714045620) box11395_14_gram8 box11395_14_gram9
private theorem box11395_14_gram7_checked : box11395_14_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11395_14_gram7_run box11395_14_gram7_left_eq box11395_14_gram7_right_eq box11395_14_gram8_checked box11395_14_gram9_checked

def box11395_14_gram5 : Tree 12 := .split 10 0x42104031a582a276728576538253653282712130 3 6 (-12003625352589) box11395_14_gram6 box11395_14_gram7
private theorem box11395_14_gram5_checked : box11395_14_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram5_run box11395_14_gram5_left_eq box11395_14_gram5_right_eq box11395_14_gram6_checked box11395_14_gram7_checked

private def box11395_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram4_right.bind (run row11395Orientation.signs 4 0x4031432140212130))).map Grid.toRows)
private def box11395_14_gram10_run0 : Option (Grid 12) := box11395_14_gram10_run0Rows.map Grid.ofRows
private theorem box11395_14_gram10_run0_eq : (box11395_14_gram4_right.bind (run row11395Orientation.signs 4 0x4031432140212130)) = box11395_14_gram10_run0 := by decide +kernel

private theorem box11395_14_gram10_run : box11395_14_gram4_right.bind (run row11395Orientation.signs 4 0x4031432140212130) = box11395_14_gram10_run0 :=
  box11395_14_gram10_run0_eq

def box11395_14_gram10 : Tree 12 := .close 4 0x4031432140212130
private theorem box11395_14_gram10_checked : box11395_14_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram10_run (by decide +kernel)

def box11395_14_gram4 : Tree 12 := .split 6 0x645265326130327676536032 2 3 (62079065832530) box11395_14_gram5 box11395_14_gram10
private theorem box11395_14_gram4_checked : box11395_14_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11395_14_gram4_run box11395_14_gram4_left_eq box11395_14_gram4_right_eq box11395_14_gram5_checked box11395_14_gram10_checked

def box11395_14_gram2 : Tree 12 := .split 5 0x32767653653232767653 3 6 (-29029244359904) box11395_14_gram3 box11395_14_gram4
private theorem box11395_14_gram2_checked : box11395_14_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram2_run box11395_14_gram2_left_eq box11395_14_gram2_right_eq box11395_14_gram3_checked box11395_14_gram4_checked

private theorem box11395_14_gram11_run : box11395_14_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_14_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_14_gram1_right

private def box11395_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram1_right 0 0 2 3 (82474654515499) false).map Grid.toRows)
private def box11395_14_gram11_left : Option (Grid 12) := box11395_14_gram11_leftRows.map Grid.ofRows
private theorem box11395_14_gram11_left_eq : splitChild? row11395Orientation.signs box11395_14_gram1_right 0 0 2 3 (82474654515499) false = box11395_14_gram11_left := by decide +kernel

private def box11395_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram1_right 0 0 2 3 (82474654515499) true).map Grid.toRows)
private def box11395_14_gram11_right : Option (Grid 12) := box11395_14_gram11_rightRows.map Grid.ofRows
private theorem box11395_14_gram11_right_eq : splitChild? row11395Orientation.signs box11395_14_gram1_right 0 0 2 3 (82474654515499) true = box11395_14_gram11_right := by decide +kernel

private theorem box11395_14_gram12_run : box11395_14_gram11_left.bind (run row11395Orientation.signs 0 0x0) = box11395_14_gram11_left :=
  run_from_zero row11395Orientation.signs 0 box11395_14_gram11_left

private def box11395_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram11_left 0 0 3 6 (39073231669356) false).map Grid.toRows)
private def box11395_14_gram12_left : Option (Grid 12) := box11395_14_gram12_leftRows.map Grid.ofRows
private theorem box11395_14_gram12_left_eq : splitChild? row11395Orientation.signs box11395_14_gram11_left 0 0 3 6 (39073231669356) false = box11395_14_gram12_left := by decide +kernel

private def box11395_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram11_left 0 0 3 6 (39073231669356) true).map Grid.toRows)
private def box11395_14_gram12_right : Option (Grid 12) := box11395_14_gram12_rightRows.map Grid.ofRows
private theorem box11395_14_gram12_right_eq : splitChild? row11395Orientation.signs box11395_14_gram11_left 0 0 3 6 (39073231669356) true = box11395_14_gram12_right := by decide +kernel

private def box11395_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram12_left.bind (run row11395Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box11395_14_gram13_run0 : Option (Grid 12) := box11395_14_gram13_run0Rows.map Grid.ofRows
private theorem box11395_14_gram13_run0_eq : (box11395_14_gram12_left.bind (run row11395Orientation.signs 2 0x61306032)) = box11395_14_gram13_run0 := by decide +kernel

private theorem box11395_14_gram13_run : box11395_14_gram12_left.bind (run row11395Orientation.signs 2 0x61306032) = box11395_14_gram13_run0 :=
  box11395_14_gram13_run0_eq

private def box11395_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram13_run0 0 0 2 3 (55626508387104) false).map Grid.toRows)
private def box11395_14_gram13_left : Option (Grid 12) := box11395_14_gram13_leftRows.map Grid.ofRows
private theorem box11395_14_gram13_left_eq : splitChild? row11395Orientation.signs box11395_14_gram13_run0 0 0 2 3 (55626508387104) false = box11395_14_gram13_left := by decide +kernel

private def box11395_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram13_run0 0 0 2 3 (55626508387104) true).map Grid.toRows)
private def box11395_14_gram13_right : Option (Grid 12) := box11395_14_gram13_rightRows.map Grid.ofRows
private theorem box11395_14_gram13_right_eq : splitChild? row11395Orientation.signs box11395_14_gram13_run0 0 0 2 3 (55626508387104) true = box11395_14_gram13_right := by decide +kernel

private def box11395_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram13_left.bind (run row11395Orientation.signs 9 0xb263b372b276728576538253653282712130))).map Grid.toRows)
private def box11395_14_gram14_run0 : Option (Grid 12) := box11395_14_gram14_run0Rows.map Grid.ofRows
private theorem box11395_14_gram14_run0_eq : (box11395_14_gram13_left.bind (run row11395Orientation.signs 9 0xb263b372b276728576538253653282712130)) = box11395_14_gram14_run0 := by decide +kernel

private theorem box11395_14_gram14_run : box11395_14_gram13_left.bind (run row11395Orientation.signs 9 0xb263b372b276728576538253653282712130) = box11395_14_gram14_run0 :=
  box11395_14_gram14_run0_eq

private def box11395_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram14_run0 0 0 3 6 (22047612662041) false).map Grid.toRows)
private def box11395_14_gram14_left : Option (Grid 12) := box11395_14_gram14_leftRows.map Grid.ofRows
private theorem box11395_14_gram14_left_eq : splitChild? row11395Orientation.signs box11395_14_gram14_run0 0 0 3 6 (22047612662041) false = box11395_14_gram14_left := by decide +kernel

private def box11395_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram14_run0 0 0 3 6 (22047612662041) true).map Grid.toRows)
private def box11395_14_gram14_right : Option (Grid 12) := box11395_14_gram14_rightRows.map Grid.ofRows
private theorem box11395_14_gram14_right_eq : splitChild? row11395Orientation.signs box11395_14_gram14_run0 0 0 3 6 (22047612662041) true = box11395_14_gram14_right := by decide +kernel

private def box11395_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram14_left.bind (run row11395Orientation.signs 32 0x64b9b263b372b480b263b063b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724381b2638143b372a172b263b3724381b2638143b372438196b8a286b26381638653b37265326132))).map Grid.toRows)
private def box11395_14_gram15_run0 : Option (Grid 12) := box11395_14_gram15_run0Rows.map Grid.ofRows
private theorem box11395_14_gram15_run0_eq : (box11395_14_gram14_left.bind (run row11395Orientation.signs 32 0x64b9b263b372b480b263b063b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724381b2638143b372a172b263b3724381b2638143b372438196b8a286b26381638653b37265326132)) = box11395_14_gram15_run0 := by decide +kernel

private def box11395_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram15_run0.bind (run row11395Orientation.signs 9 0x64b9b263b372b480b263b063b372b263b372))).map Grid.toRows)
private def box11395_14_gram15_run32 : Option (Grid 12) := box11395_14_gram15_run32Rows.map Grid.ofRows
private theorem box11395_14_gram15_run32_eq : (box11395_14_gram15_run0.bind (run row11395Orientation.signs 9 0x64b9b263b372b480b263b063b372b263b372)) = box11395_14_gram15_run32 := by decide +kernel

private theorem box11395_14_gram15_run : box11395_14_gram14_left.bind (run row11395Orientation.signs 41 0x64b9b263b372b480b263b063b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724381b2638143b372a172b263b3724381b2638143b372438196b8a286b26381638653b37265326132) = box11395_14_gram15_run32 :=
  run_from_eq row11395Orientation.signs 32 9 0x64b9b263b372b480b263b063b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724381b2638143b372a172b263b3724381b2638143b372438196b8a286b26381638653b37265326132 box11395_14_gram15_run0_eq (box11395_14_gram15_run32_eq)

private def box11395_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram15_run32 0 0 2 3 (42202435322907) false).map Grid.toRows)
private def box11395_14_gram15_left : Option (Grid 12) := box11395_14_gram15_leftRows.map Grid.ofRows
private theorem box11395_14_gram15_left_eq : splitChild? row11395Orientation.signs box11395_14_gram15_run32 0 0 2 3 (42202435322907) false = box11395_14_gram15_left := by decide +kernel

private def box11395_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram15_run32 0 0 2 3 (42202435322907) true).map Grid.toRows)
private def box11395_14_gram15_right : Option (Grid 12) := box11395_14_gram15_rightRows.map Grid.ofRows
private theorem box11395_14_gram15_right_eq : splitChild? row11395Orientation.signs box11395_14_gram15_run32 0 0 2 3 (42202435322907) true = box11395_14_gram15_right := by decide +kernel

private def box11395_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram15_left.bind (run row11395Orientation.signs 32 0x407674a564a560a540a57685a47586a450a4a08480b3a583b063a453845374536453a543b872b372a071403143217480a4b964b9a086a365a065b084b463b26364534253ba72b37280627032a271a0714321421096b8ba86a586a2867285b263865376538253b372a172506265326432713260325032a2714031432140212130))).map Grid.toRows)
private def box11395_14_gram16_run0 : Option (Grid 12) := box11395_14_gram16_run0Rows.map Grid.ofRows
private theorem box11395_14_gram16_run0_eq : (box11395_14_gram15_left.bind (run row11395Orientation.signs 32 0x407674a564a560a540a57685a47586a450a4a08480b3a583b063a453845374536453a543b872b372a071403143217480a4b964b9a086a365a065b084b463b26364534253ba72b37280627032a271a0714321421096b8ba86a586a2867285b263865376538253b372a172506265326432713260325032a2714031432140212130)) = box11395_14_gram16_run0 := by decide +kernel

private def box11395_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram16_run0.bind (run row11395Orientation.signs 32 0x407674a564a560a540a57685a47586a450a4a08480b3a583b063a453845374536453a543b872b372a071403143217480a4b964b9a086a365a065b084b463b263))).map Grid.toRows)
private def box11395_14_gram16_run32 : Option (Grid 12) := box11395_14_gram16_run32Rows.map Grid.ofRows
private theorem box11395_14_gram16_run32_eq : (box11395_14_gram16_run0.bind (run row11395Orientation.signs 32 0x407674a564a560a540a57685a47586a450a4a08480b3a583b063a453845374536453a543b872b372a071403143217480a4b964b9a086a365a065b084b463b263)) = box11395_14_gram16_run32 := by decide +kernel

private theorem box11395_14_gram16_run : box11395_14_gram15_left.bind (run row11395Orientation.signs 64 0x407674a564a560a540a57685a47586a450a4a08480b3a583b063a453845374536453a543b872b372a071403143217480a4b964b9a086a365a065b084b463b26364534253ba72b37280627032a271a0714321421096b8ba86a586a2867285b263865376538253b372a172506265326432713260325032a2714031432140212130) = box11395_14_gram16_run32 :=
  run_from_eq row11395Orientation.signs 32 32 0x407674a564a560a540a57685a47586a450a4a08480b3a583b063a453845374536453a543b872b372a071403143217480a4b964b9a086a365a065b084b463b26364534253ba72b37280627032a271a0714321421096b8ba86a586a2867285b263865376538253b372a172506265326432713260325032a2714031432140212130 box11395_14_gram16_run0_eq (box11395_14_gram16_run32_eq)

def box11395_14_gram16 : Tree 12 := .close 64 0x407674a564a560a540a57685a47586a450a4a08480b3a583b063a453845374536453a543b872b372a071403143217480a4b964b9a086a365a065b084b463b26364534253ba72b37280627032a271a0714321421096b8ba86a586a2867285b263865376538253b372a172506265326432713260325032a2714031432140212130
private theorem box11395_14_gram16_checked : box11395_14_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram16_run (by decide +kernel)

private def box11395_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram17_run0 : Option (Grid 12) := box11395_14_gram17_run0Rows.map Grid.ofRows
private theorem box11395_14_gram17_run0_eq : (box11395_14_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram17_run0 := by decide +kernel

private theorem box11395_14_gram17_run : box11395_14_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram17_run0 :=
  box11395_14_gram17_run0_eq

def box11395_14_gram17 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram17_checked : box11395_14_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram17_run (by decide +kernel)

def box11395_14_gram15 : Tree 12 := .split 41 0x64b9b263b372b480b263b063b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724381b2638143b372a172b263b3724381b2638143b372438196b8a286b26381638653b37265326132 2 3 (42202435322907) box11395_14_gram16 box11395_14_gram17
private theorem box11395_14_gram15_checked : box11395_14_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram15_run box11395_14_gram15_left_eq box11395_14_gram15_right_eq box11395_14_gram16_checked box11395_14_gram17_checked

private def box11395_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram14_right.bind (run row11395Orientation.signs 21 0xb263b3724210a365b084b263b063b372b263b3724031b263b3724381a586a286b2638163865365326132))).map Grid.toRows)
private def box11395_14_gram18_run0 : Option (Grid 12) := box11395_14_gram18_run0Rows.map Grid.ofRows
private theorem box11395_14_gram18_run0_eq : (box11395_14_gram14_right.bind (run row11395Orientation.signs 21 0xb263b3724210a365b084b263b063b372b263b3724031b263b3724381a586a286b2638163865365326132)) = box11395_14_gram18_run0 := by decide +kernel

private theorem box11395_14_gram18_run : box11395_14_gram14_right.bind (run row11395Orientation.signs 21 0xb263b3724210a365b084b263b063b372b263b3724031b263b3724381a586a286b2638163865365326132) = box11395_14_gram18_run0 :=
  box11395_14_gram18_run0_eq

private def box11395_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram18_run0 0 0 2 3 (42202435322907) false).map Grid.toRows)
private def box11395_14_gram18_left : Option (Grid 12) := box11395_14_gram18_leftRows.map Grid.ofRows
private theorem box11395_14_gram18_left_eq : splitChild? row11395Orientation.signs box11395_14_gram18_run0 0 0 2 3 (42202435322907) false = box11395_14_gram18_left := by decide +kernel

private def box11395_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram18_run0 0 0 2 3 (42202435322907) true).map Grid.toRows)
private def box11395_14_gram18_right : Option (Grid 12) := box11395_14_gram18_rightRows.map Grid.ofRows
private theorem box11395_14_gram18_right_eq : splitChild? row11395Orientation.signs box11395_14_gram18_run0 0 0 2 3 (42202435322907) true = box11395_14_gram18_right := by decide +kernel

private def box11395_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram18_left.bind (run row11395Orientation.signs 32 0x40a550a4a084a58340314321a480a4b940b8a086a365ba834253b872b372b072a362a06280627032a07140314321b4804210ba86a586a2867285a365a06580b3a583b263b06386538253b372a172a36250626532703260325032403143212130))).map Grid.toRows)
private def box11395_14_gram19_run0 : Option (Grid 12) := box11395_14_gram19_run0Rows.map Grid.ofRows
private theorem box11395_14_gram19_run0_eq : (box11395_14_gram18_left.bind (run row11395Orientation.signs 32 0x40a550a4a084a58340314321a480a4b940b8a086a365ba834253b872b372b072a362a06280627032a07140314321b4804210ba86a586a2867285a365a06580b3a583b263b06386538253b372a172a36250626532703260325032403143212130)) = box11395_14_gram19_run0 := by decide +kernel

private def box11395_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram19_run0.bind (run row11395Orientation.signs 16 0x40a550a4a084a58340314321a480a4b940b8a086a365ba834253b872b372b072))).map Grid.toRows)
private def box11395_14_gram19_run32 : Option (Grid 12) := box11395_14_gram19_run32Rows.map Grid.ofRows
private theorem box11395_14_gram19_run32_eq : (box11395_14_gram19_run0.bind (run row11395Orientation.signs 16 0x40a550a4a084a58340314321a480a4b940b8a086a365ba834253b872b372b072)) = box11395_14_gram19_run32 := by decide +kernel

private theorem box11395_14_gram19_run : box11395_14_gram18_left.bind (run row11395Orientation.signs 48 0x40a550a4a084a58340314321a480a4b940b8a086a365ba834253b872b372b072a362a06280627032a07140314321b4804210ba86a586a2867285a365a06580b3a583b263b06386538253b372a172a36250626532703260325032403143212130) = box11395_14_gram19_run32 :=
  run_from_eq row11395Orientation.signs 32 16 0x40a550a4a084a58340314321a480a4b940b8a086a365ba834253b872b372b072a362a06280627032a07140314321b4804210ba86a586a2867285a365a06580b3a583b263b06386538253b372a172a36250626532703260325032403143212130 box11395_14_gram19_run0_eq (box11395_14_gram19_run32_eq)

def box11395_14_gram19 : Tree 12 := .close 48 0x40a550a4a084a58340314321a480a4b940b8a086a365ba834253b872b372b072a362a06280627032a07140314321b4804210ba86a586a2867285a365a06580b3a583b263b06386538253b372a172a36250626532703260325032403143212130
private theorem box11395_14_gram19_checked : box11395_14_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram19_run (by decide +kernel)

private def box11395_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram20_run0 : Option (Grid 12) := box11395_14_gram20_run0Rows.map Grid.ofRows
private theorem box11395_14_gram20_run0_eq : (box11395_14_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram20_run0 := by decide +kernel

private theorem box11395_14_gram20_run : box11395_14_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram20_run0 :=
  box11395_14_gram20_run0_eq

def box11395_14_gram20 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram20_checked : box11395_14_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram20_run (by decide +kernel)

def box11395_14_gram18 : Tree 12 := .split 21 0xb263b3724210a365b084b263b063b372b263b3724031b263b3724381a586a286b2638163865365326132 2 3 (42202435322907) box11395_14_gram19 box11395_14_gram20
private theorem box11395_14_gram18_checked : box11395_14_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box11395_14_gram18_run box11395_14_gram18_left_eq box11395_14_gram18_right_eq box11395_14_gram19_checked box11395_14_gram20_checked

def box11395_14_gram14 : Tree 12 := .split 9 0xb263b372b276728576538253653282712130 3 6 (22047612662041) box11395_14_gram15 box11395_14_gram18
private theorem box11395_14_gram14_checked : box11395_14_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram14_run box11395_14_gram14_left_eq box11395_14_gram14_right_eq box11395_14_gram15_checked box11395_14_gram18_checked

private def box11395_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram13_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram21_run0 : Option (Grid 12) := box11395_14_gram21_run0Rows.map Grid.ofRows
private theorem box11395_14_gram21_run0_eq : (box11395_14_gram13_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram21_run0 := by decide +kernel

private theorem box11395_14_gram21_run : box11395_14_gram13_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram21_run0 :=
  box11395_14_gram21_run0_eq

def box11395_14_gram21 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram21_checked : box11395_14_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram21_run (by decide +kernel)

def box11395_14_gram13 : Tree 12 := .split 2 0x61306032 2 3 (55626508387104) box11395_14_gram14 box11395_14_gram21
private theorem box11395_14_gram13_checked : box11395_14_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram13_run box11395_14_gram13_left_eq box11395_14_gram13_right_eq box11395_14_gram14_checked box11395_14_gram21_checked

private theorem box11395_14_gram22_run : box11395_14_gram12_right.bind (run row11395Orientation.signs 0 0x0) = box11395_14_gram12_right :=
  run_from_zero row11395Orientation.signs 0 box11395_14_gram12_right

private def box11395_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram12_right 0 0 2 3 (55626508387104) false).map Grid.toRows)
private def box11395_14_gram22_left : Option (Grid 12) := box11395_14_gram22_leftRows.map Grid.ofRows
private theorem box11395_14_gram22_left_eq : splitChild? row11395Orientation.signs box11395_14_gram12_right 0 0 2 3 (55626508387104) false = box11395_14_gram22_left := by decide +kernel

private def box11395_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram12_right 0 0 2 3 (55626508387104) true).map Grid.toRows)
private def box11395_14_gram22_right : Option (Grid 12) := box11395_14_gram22_rightRows.map Grid.ofRows
private theorem box11395_14_gram22_right_eq : splitChild? row11395Orientation.signs box11395_14_gram12_right 0 0 2 3 (55626508387104) true = box11395_14_gram22_right := by decide +kernel

private def box11395_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram22_left.bind (run row11395Orientation.signs 7 0x4031b27672857653825382712130))).map Grid.toRows)
private def box11395_14_gram23_run0 : Option (Grid 12) := box11395_14_gram23_run0Rows.map Grid.ofRows
private theorem box11395_14_gram23_run0_eq : (box11395_14_gram22_left.bind (run row11395Orientation.signs 7 0x4031b27672857653825382712130)) = box11395_14_gram23_run0 := by decide +kernel

private theorem box11395_14_gram23_run : box11395_14_gram22_left.bind (run row11395Orientation.signs 7 0x4031b27672857653825382712130) = box11395_14_gram23_run0 :=
  box11395_14_gram23_run0_eq

private def box11395_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram23_run0 0 0 3 6 (56098850676671) false).map Grid.toRows)
private def box11395_14_gram23_left : Option (Grid 12) := box11395_14_gram23_leftRows.map Grid.ofRows
private theorem box11395_14_gram23_left_eq : splitChild? row11395Orientation.signs box11395_14_gram23_run0 0 0 3 6 (56098850676671) false = box11395_14_gram23_left := by decide +kernel

private def box11395_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram23_run0 0 0 3 6 (56098850676671) true).map Grid.toRows)
private def box11395_14_gram23_right : Option (Grid 12) := box11395_14_gram23_rightRows.map Grid.ofRows
private theorem box11395_14_gram23_right_eq : splitChild? row11395Orientation.signs box11395_14_gram23_run0 0 0 3 6 (56098850676671) true = box11395_14_gram23_right := by decide +kernel

private def box11395_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram23_left.bind (run row11395Orientation.signs 12 0xb263b372b263b372b084b263b372b263b372b263b372b072))).map Grid.toRows)
private def box11395_14_gram24_run0 : Option (Grid 12) := box11395_14_gram24_run0Rows.map Grid.ofRows
private theorem box11395_14_gram24_run0_eq : (box11395_14_gram23_left.bind (run row11395Orientation.signs 12 0xb263b372b263b372b084b263b372b263b372b263b372b072)) = box11395_14_gram24_run0 := by decide +kernel

private theorem box11395_14_gram24_run : box11395_14_gram23_left.bind (run row11395Orientation.signs 12 0xb263b372b263b372b084b263b372b263b372b263b372b072) = box11395_14_gram24_run0 :=
  box11395_14_gram24_run0_eq

private def box11395_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram24_run0 0 0 2 3 (42202435322907) false).map Grid.toRows)
private def box11395_14_gram24_left : Option (Grid 12) := box11395_14_gram24_leftRows.map Grid.ofRows
private theorem box11395_14_gram24_left_eq : splitChild? row11395Orientation.signs box11395_14_gram24_run0 0 0 2 3 (42202435322907) false = box11395_14_gram24_left := by decide +kernel

private def box11395_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram24_run0 0 0 2 3 (42202435322907) true).map Grid.toRows)
private def box11395_14_gram24_right : Option (Grid 12) := box11395_14_gram24_rightRows.map Grid.ofRows
private theorem box11395_14_gram24_right_eq : splitChild? row11395Orientation.signs box11395_14_gram24_run0 0 0 2 3 (42202435322907) true = box11395_14_gram24_right := by decide +kernel

private def box11395_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram24_left.bind (run row11395Orientation.signs 32 0xb4a9ba86b475a47586a464b3b563845374536453b872b37274804310a4b964b840b8b08480b3ba83b263b872b372b072a362703240314321b4804210a586a286ba767285b875b08480b3b563b263b063865376538253b372653260322130))).map Grid.toRows)
private def box11395_14_gram25_run0 : Option (Grid 12) := box11395_14_gram25_run0Rows.map Grid.ofRows
private theorem box11395_14_gram25_run0_eq : (box11395_14_gram24_left.bind (run row11395Orientation.signs 32 0xb4a9ba86b475a47586a464b3b563845374536453b872b37274804310a4b964b840b8b08480b3ba83b263b872b372b072a362703240314321b4804210a586a286ba767285b875b08480b3b563b263b063865376538253b372653260322130)) = box11395_14_gram25_run0 := by decide +kernel

private def box11395_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram25_run0.bind (run row11395Orientation.signs 15 0xb4a9ba86b475a47586a464b3b563845374536453b872b37274804310a4b9))).map Grid.toRows)
private def box11395_14_gram25_run32 : Option (Grid 12) := box11395_14_gram25_run32Rows.map Grid.ofRows
private theorem box11395_14_gram25_run32_eq : (box11395_14_gram25_run0.bind (run row11395Orientation.signs 15 0xb4a9ba86b475a47586a464b3b563845374536453b872b37274804310a4b9)) = box11395_14_gram25_run32 := by decide +kernel

private theorem box11395_14_gram25_run : box11395_14_gram24_left.bind (run row11395Orientation.signs 47 0xb4a9ba86b475a47586a464b3b563845374536453b872b37274804310a4b964b840b8b08480b3ba83b263b872b372b072a362703240314321b4804210a586a286ba767285b875b08480b3b563b263b063865376538253b372653260322130) = box11395_14_gram25_run32 :=
  run_from_eq row11395Orientation.signs 32 15 0xb4a9ba86b475a47586a464b3b563845374536453b872b37274804310a4b964b840b8b08480b3ba83b263b872b372b072a362703240314321b4804210a586a286ba767285b875b08480b3b563b263b063865376538253b372653260322130 box11395_14_gram25_run0_eq (box11395_14_gram25_run32_eq)

def box11395_14_gram25 : Tree 12 := .close 47 0xb4a9ba86b475a47586a464b3b563845374536453b872b37274804310a4b964b840b8b08480b3ba83b263b872b372b072a362703240314321b4804210a586a286ba767285b875b08480b3b563b263b063865376538253b372653260322130
private theorem box11395_14_gram25_checked : box11395_14_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram25_run (by decide +kernel)

private def box11395_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram26_run0 : Option (Grid 12) := box11395_14_gram26_run0Rows.map Grid.ofRows
private theorem box11395_14_gram26_run0_eq : (box11395_14_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram26_run0 := by decide +kernel

private theorem box11395_14_gram26_run : box11395_14_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram26_run0 :=
  box11395_14_gram26_run0_eq

def box11395_14_gram26 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram26_checked : box11395_14_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram26_run (by decide +kernel)

def box11395_14_gram24 : Tree 12 := .split 12 0xb263b372b263b372b084b263b372b263b372b263b372b072 2 3 (42202435322907) box11395_14_gram25 box11395_14_gram26
private theorem box11395_14_gram24_checked : box11395_14_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram24_run box11395_14_gram24_left_eq box11395_14_gram24_right_eq box11395_14_gram25_checked box11395_14_gram26_checked

private def box11395_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram23_right.bind (run row11395Orientation.signs 16 0xb263b372b263b372b263b372b084b263b372b263b37296a7b263b372b0727632))).map Grid.toRows)
private def box11395_14_gram27_run0 : Option (Grid 12) := box11395_14_gram27_run0Rows.map Grid.ofRows
private theorem box11395_14_gram27_run0_eq : (box11395_14_gram23_right.bind (run row11395Orientation.signs 16 0xb263b372b263b372b263b372b084b263b372b263b37296a7b263b372b0727632)) = box11395_14_gram27_run0 := by decide +kernel

private theorem box11395_14_gram27_run : box11395_14_gram23_right.bind (run row11395Orientation.signs 16 0xb263b372b263b372b263b372b084b263b372b263b37296a7b263b372b0727632) = box11395_14_gram27_run0 :=
  box11395_14_gram27_run0_eq

private def box11395_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram27_run0 0 0 2 3 (42202435322907) false).map Grid.toRows)
private def box11395_14_gram27_left : Option (Grid 12) := box11395_14_gram27_leftRows.map Grid.ofRows
private theorem box11395_14_gram27_left_eq : splitChild? row11395Orientation.signs box11395_14_gram27_run0 0 0 2 3 (42202435322907) false = box11395_14_gram27_left := by decide +kernel

private def box11395_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram27_run0 0 0 2 3 (42202435322907) true).map Grid.toRows)
private def box11395_14_gram27_right : Option (Grid 12) := box11395_14_gram27_rightRows.map Grid.ofRows
private theorem box11395_14_gram27_right_eq : splitChild? row11395Orientation.signs box11395_14_gram27_run0 0 0 2 3 (42202435322907) true = box11395_14_gram27_right := by decide +kernel

private def box11395_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram27_left.bind (run row11395Orientation.signs 32 0x94b191b4b194b453b3729172b532b132431040b8b084b15480b3b563b26397b2b872b372b0727132703240314321b480421092b897b692b67285b875b08480b3b563b263b06376538253b372653260322130))).map Grid.toRows)
private def box11395_14_gram28_run0 : Option (Grid 12) := box11395_14_gram28_run0Rows.map Grid.ofRows
private theorem box11395_14_gram28_run0_eq : (box11395_14_gram27_left.bind (run row11395Orientation.signs 32 0x94b191b4b194b453b3729172b532b132431040b8b084b15480b3b563b26397b2b872b372b0727132703240314321b480421092b897b692b67285b875b08480b3b563b263b06376538253b372653260322130)) = box11395_14_gram28_run0 := by decide +kernel

private def box11395_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram28_run0.bind (run row11395Orientation.signs 9 0x94b191b4b194b453b3729172b532b1324310))).map Grid.toRows)
private def box11395_14_gram28_run32 : Option (Grid 12) := box11395_14_gram28_run32Rows.map Grid.ofRows
private theorem box11395_14_gram28_run32_eq : (box11395_14_gram28_run0.bind (run row11395Orientation.signs 9 0x94b191b4b194b453b3729172b532b1324310)) = box11395_14_gram28_run32 := by decide +kernel

private theorem box11395_14_gram28_run : box11395_14_gram27_left.bind (run row11395Orientation.signs 41 0x94b191b4b194b453b3729172b532b132431040b8b084b15480b3b563b26397b2b872b372b0727132703240314321b480421092b897b692b67285b875b08480b3b563b263b06376538253b372653260322130) = box11395_14_gram28_run32 :=
  run_from_eq row11395Orientation.signs 32 9 0x94b191b4b194b453b3729172b532b132431040b8b084b15480b3b563b26397b2b872b372b0727132703240314321b480421092b897b692b67285b875b08480b3b563b263b06376538253b372653260322130 box11395_14_gram28_run0_eq (box11395_14_gram28_run32_eq)

def box11395_14_gram28 : Tree 12 := .close 41 0x94b191b4b194b453b3729172b532b132431040b8b084b15480b3b563b26397b2b872b372b0727132703240314321b480421092b897b692b67285b875b08480b3b563b263b06376538253b372653260322130
private theorem box11395_14_gram28_checked : box11395_14_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram28_run (by decide +kernel)

private def box11395_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram27_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram29_run0 : Option (Grid 12) := box11395_14_gram29_run0Rows.map Grid.ofRows
private theorem box11395_14_gram29_run0_eq : (box11395_14_gram27_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram29_run0 := by decide +kernel

private theorem box11395_14_gram29_run : box11395_14_gram27_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram29_run0 :=
  box11395_14_gram29_run0_eq

def box11395_14_gram29 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram29_checked : box11395_14_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram29_run (by decide +kernel)

def box11395_14_gram27 : Tree 12 := .split 16 0xb263b372b263b372b263b372b084b263b372b263b37296a7b263b372b0727632 2 3 (42202435322907) box11395_14_gram28 box11395_14_gram29
private theorem box11395_14_gram27_checked : box11395_14_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box11395_14_gram27_run box11395_14_gram27_left_eq box11395_14_gram27_right_eq box11395_14_gram28_checked box11395_14_gram29_checked

def box11395_14_gram23 : Tree 12 := .split 7 0x4031b27672857653825382712130 3 6 (56098850676671) box11395_14_gram24 box11395_14_gram27
private theorem box11395_14_gram23_checked : box11395_14_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram23_run box11395_14_gram23_left_eq box11395_14_gram23_right_eq box11395_14_gram24_checked box11395_14_gram27_checked

private def box11395_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram22_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram30_run0 : Option (Grid 12) := box11395_14_gram30_run0Rows.map Grid.ofRows
private theorem box11395_14_gram30_run0_eq : (box11395_14_gram22_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram30_run0 := by decide +kernel

private theorem box11395_14_gram30_run : box11395_14_gram22_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram30_run0 :=
  box11395_14_gram30_run0_eq

def box11395_14_gram30 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram30_checked : box11395_14_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram30_run (by decide +kernel)

def box11395_14_gram22 : Tree 12 := .split 0 0x0 2 3 (55626508387104) box11395_14_gram23 box11395_14_gram30
private theorem box11395_14_gram22_checked : box11395_14_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box11395_14_gram22_run box11395_14_gram22_left_eq box11395_14_gram22_right_eq box11395_14_gram23_checked box11395_14_gram30_checked

def box11395_14_gram12 : Tree 12 := .split 0 0x0 3 6 (39073231669356) box11395_14_gram13 box11395_14_gram22
private theorem box11395_14_gram12_checked : box11395_14_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram12_run box11395_14_gram12_left_eq box11395_14_gram12_right_eq box11395_14_gram13_checked box11395_14_gram22_checked

private def box11395_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram11_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_14_gram31_run0 : Option (Grid 12) := box11395_14_gram31_run0Rows.map Grid.ofRows
private theorem box11395_14_gram31_run0_eq : (box11395_14_gram11_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_14_gram31_run0 := by decide +kernel

private theorem box11395_14_gram31_run : box11395_14_gram11_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_14_gram31_run0 :=
  box11395_14_gram31_run0_eq

def box11395_14_gram31 : Tree 12 := .close 1 0x7230
private theorem box11395_14_gram31_checked : box11395_14_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram31_run (by decide +kernel)

def box11395_14_gram11 : Tree 12 := .split 0 0x0 2 3 (82474654515499) box11395_14_gram12 box11395_14_gram31
private theorem box11395_14_gram11_checked : box11395_14_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_14_gram11_run box11395_14_gram11_left_eq box11395_14_gram11_right_eq box11395_14_gram12_checked box11395_14_gram31_checked

def box11395_14_gram1 : Tree 12 := .split 0 0x0 3 6 (5021993654726) box11395_14_gram2 box11395_14_gram11
theorem box11395_14_gram1_checked : box11395_14_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram1_run box11395_14_gram1_left_eq box11395_14_gram1_right_eq box11395_14_gram2_checked box11395_14_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
