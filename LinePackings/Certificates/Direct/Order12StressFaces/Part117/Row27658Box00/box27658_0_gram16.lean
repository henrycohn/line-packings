module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

/-! # Gram checks for row 27658 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram2_right.bind (run row27658Orientation.signs 2 0x80717130))).map Grid.toRows)
private def box27658_0_gram16_run0 : Option (Grid 12) := box27658_0_gram16_run0Rows.map Grid.ofRows
private theorem box27658_0_gram16_run0_eq : (box27658_0_gram2_right.bind (run row27658Orientation.signs 2 0x80717130)) = box27658_0_gram16_run0 := by decide +kernel

private theorem box27658_0_gram16_run : box27658_0_gram2_right.bind (run row27658Orientation.signs 2 0x80717130) = box27658_0_gram16_run0 :=
  box27658_0_gram16_run0_eq

private def box27658_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram16_run0 0 0 1 7 (-130355283873821) false).map Grid.toRows)
private def box27658_0_gram16_left : Option (Grid 12) := box27658_0_gram16_leftRows.map Grid.ofRows
private theorem box27658_0_gram16_left_eq : splitChild? row27658Orientation.signs box27658_0_gram16_run0 0 0 1 7 (-130355283873821) false = box27658_0_gram16_left := by decide +kernel

private def box27658_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram16_run0 0 0 1 7 (-130355283873821) true).map Grid.toRows)
private def box27658_0_gram16_right : Option (Grid 12) := box27658_0_gram16_rightRows.map Grid.ofRows
private theorem box27658_0_gram16_right_eq : splitChild? row27658Orientation.signs box27658_0_gram16_run0 0 0 1 7 (-130355283873821) true = box27658_0_gram16_right := by decide +kernel

private def box27658_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram16_left.bind (run row27658Orientation.signs 6 0xb083b3844350547180715071))).map Grid.toRows)
private def box27658_0_gram17_run0 : Option (Grid 12) := box27658_0_gram17_run0Rows.map Grid.ofRows
private theorem box27658_0_gram17_run0_eq : (box27658_0_gram16_left.bind (run row27658Orientation.signs 6 0xb083b3844350547180715071)) = box27658_0_gram17_run0 := by decide +kernel

private theorem box27658_0_gram17_run : box27658_0_gram16_left.bind (run row27658Orientation.signs 6 0xb083b3844350547180715071) = box27658_0_gram17_run0 :=
  box27658_0_gram17_run0_eq

private def box27658_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram17_run0 0 0 0 7 (83599745483652) false).map Grid.toRows)
private def box27658_0_gram17_left : Option (Grid 12) := box27658_0_gram17_leftRows.map Grid.ofRows
private theorem box27658_0_gram17_left_eq : splitChild? row27658Orientation.signs box27658_0_gram17_run0 0 0 0 7 (83599745483652) false = box27658_0_gram17_left := by decide +kernel

private def box27658_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram17_run0 0 0 0 7 (83599745483652) true).map Grid.toRows)
private def box27658_0_gram17_right : Option (Grid 12) := box27658_0_gram17_rightRows.map Grid.ofRows
private theorem box27658_0_gram17_right_eq : splitChild? row27658Orientation.signs box27658_0_gram17_run0 0 0 0 7 (83599745483652) true = box27658_0_gram17_right := by decide +kernel

private def box27658_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram17_left.bind (run row27658Orientation.signs 32 0x639776326397763265ba6397907376329740b5406397b08490735041403197404310403143109073403143709740405140314370217390738073617276325471437150713270974071307310))).map Grid.toRows)
private def box27658_0_gram18_run0 : Option (Grid 12) := box27658_0_gram18_run0Rows.map Grid.ofRows
private theorem box27658_0_gram18_run0_eq : (box27658_0_gram17_left.bind (run row27658Orientation.signs 32 0x639776326397763265ba6397907376329740b5406397b08490735041403197404310403143109073403143709740405140314370217390738073617276325471437150713270974071307310)) = box27658_0_gram18_run0 := by decide +kernel

private def box27658_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram18_run0.bind (run row27658Orientation.signs 6 0x639776326397763265ba6397))).map Grid.toRows)
private def box27658_0_gram18_run32 : Option (Grid 12) := box27658_0_gram18_run32Rows.map Grid.ofRows
private theorem box27658_0_gram18_run32_eq : (box27658_0_gram18_run0.bind (run row27658Orientation.signs 6 0x639776326397763265ba6397)) = box27658_0_gram18_run32 := by decide +kernel

private theorem box27658_0_gram18_run : box27658_0_gram17_left.bind (run row27658Orientation.signs 38 0x639776326397763265ba6397907376329740b5406397b08490735041403197404310403143109073403143709740405140314370217390738073617276325471437150713270974071307310) = box27658_0_gram18_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x639776326397763265ba6397907376329740b5406397b08490735041403197404310403143109073403143709740405140314370217390738073617276325471437150713270974071307310 box27658_0_gram18_run0_eq (box27658_0_gram18_run32_eq)

private def box27658_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram18_run32 0 0 0 7 (72423241900223) false).map Grid.toRows)
private def box27658_0_gram18_left : Option (Grid 12) := box27658_0_gram18_leftRows.map Grid.ofRows
private theorem box27658_0_gram18_left_eq : splitChild? row27658Orientation.signs box27658_0_gram18_run32 0 0 0 7 (72423241900223) false = box27658_0_gram18_left := by decide +kernel

private def box27658_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram18_run32 0 0 0 7 (72423241900223) true).map Grid.toRows)
private def box27658_0_gram18_right : Option (Grid 12) := box27658_0_gram18_rightRows.map Grid.ofRows
private theorem box27658_0_gram18_right_eq : splitChild? row27658Orientation.signs box27658_0_gram18_run32 0 0 0 7 (72423241900223) true = box27658_0_gram18_right := by decide +kernel

private def box27658_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram18_left.bind (run row27658Orientation.signs 32 0xa062a052a261a231a3b96097a9b6b376b6a5a175657352739073a763a15276326132a3515321b7909740b5402130a3b96397a9b6b6a5a165b384b08465735273617390738073507376326132547150715341403143703270974071307310))).map Grid.toRows)
private def box27658_0_gram19_run0 : Option (Grid 12) := box27658_0_gram19_run0Rows.map Grid.ofRows
private theorem box27658_0_gram19_run0_eq : (box27658_0_gram18_left.bind (run row27658Orientation.signs 32 0xa062a052a261a231a3b96097a9b6b376b6a5a175657352739073a763a15276326132a3515321b7909740b5402130a3b96397a9b6b6a5a165b384b08465735273617390738073507376326132547150715341403143703270974071307310)) = box27658_0_gram19_run0 := by decide +kernel

private def box27658_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram19_run0.bind (run row27658Orientation.signs 15 0xa062a052a261a231a3b96097a9b6b376b6a5a175657352739073a763a152))).map Grid.toRows)
private def box27658_0_gram19_run32 : Option (Grid 12) := box27658_0_gram19_run32Rows.map Grid.ofRows
private theorem box27658_0_gram19_run32_eq : (box27658_0_gram19_run0.bind (run row27658Orientation.signs 15 0xa062a052a261a231a3b96097a9b6b376b6a5a175657352739073a763a152)) = box27658_0_gram19_run32 := by decide +kernel

private theorem box27658_0_gram19_run : box27658_0_gram18_left.bind (run row27658Orientation.signs 47 0xa062a052a261a231a3b96097a9b6b376b6a5a175657352739073a763a15276326132a3515321b7909740b5402130a3b96397a9b6b6a5a165b384b08465735273617390738073507376326132547150715341403143703270974071307310) = box27658_0_gram19_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xa062a052a261a231a3b96097a9b6b376b6a5a175657352739073a763a15276326132a3515321b7909740b5402130a3b96397a9b6b6a5a165b384b08465735273617390738073507376326132547150715341403143703270974071307310 box27658_0_gram19_run0_eq (box27658_0_gram19_run32_eq)

def box27658_0_gram19 : Tree 12 := .close 47 0xa062a052a261a231a3b96097a9b6b376b6a5a175657352739073a763a15276326132a3515321b7909740b5402130a3b96397a9b6b6a5a165b384b08465735273617390738073507376326132547150715341403143703270974071307310
private theorem box27658_0_gram19_checked : box27658_0_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram19_run (by decide +kernel)

private def box27658_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram18_right.bind (run row27658Orientation.signs 14 0x21b8b287b2a5b175a26565738273527376325371b790327071307310))).map Grid.toRows)
private def box27658_0_gram20_run0 : Option (Grid 12) := box27658_0_gram20_run0Rows.map Grid.ofRows
private theorem box27658_0_gram20_run0_eq : (box27658_0_gram18_right.bind (run row27658Orientation.signs 14 0x21b8b287b2a5b175a26565738273527376325371b790327071307310)) = box27658_0_gram20_run0 := by decide +kernel

private theorem box27658_0_gram20_run : box27658_0_gram18_right.bind (run row27658Orientation.signs 14 0x21b8b287b2a5b175a26565738273527376325371b790327071307310) = box27658_0_gram20_run0 :=
  box27658_0_gram20_run0_eq

def box27658_0_gram20 : Tree 12 := .close 14 0x21b8b287b2a5b175a26565738273527376325371b790327071307310
private theorem box27658_0_gram20_checked : box27658_0_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram20_run (by decide +kernel)

def box27658_0_gram18 : Tree 12 := .split 38 0x639776326397763265ba6397907376329740b5406397b08490735041403197404310403143109073403143709740405140314370217390738073617276325471437150713270974071307310 0 7 (72423241900223) box27658_0_gram19 box27658_0_gram20
private theorem box27658_0_gram18_checked : box27658_0_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram18_run box27658_0_gram18_left_eq box27658_0_gram18_right_eq box27658_0_gram19_checked box27658_0_gram20_checked

private def box27658_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram17_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_0_gram21_run0 : Option (Grid 12) := box27658_0_gram21_run0Rows.map Grid.ofRows
private theorem box27658_0_gram21_run0_eq : (box27658_0_gram17_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_0_gram21_run0 := by decide +kernel

private theorem box27658_0_gram21_run : box27658_0_gram17_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_0_gram21_run0 :=
  box27658_0_gram21_run0_eq

def box27658_0_gram21 : Tree 12 := .close 1 0x7210
private theorem box27658_0_gram21_checked : box27658_0_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram21_run (by decide +kernel)

def box27658_0_gram17 : Tree 12 := .split 6 0xb083b3844350547180715071 0 7 (83599745483652) box27658_0_gram18 box27658_0_gram21
private theorem box27658_0_gram17_checked : box27658_0_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram17_run box27658_0_gram17_left_eq box27658_0_gram17_right_eq box27658_0_gram18_checked box27658_0_gram21_checked

private def box27658_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram16_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27658_0_gram22_run0 : Option (Grid 12) := box27658_0_gram22_run0Rows.map Grid.ofRows
private theorem box27658_0_gram22_run0_eq : (box27658_0_gram16_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_0_gram22_run0 := by decide +kernel

private theorem box27658_0_gram22_run : box27658_0_gram16_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_0_gram22_run0 :=
  box27658_0_gram22_run0_eq

private def box27658_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram22_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27658_0_gram22_left : Option (Grid 12) := box27658_0_gram22_leftRows.map Grid.ofRows
private theorem box27658_0_gram22_left_eq : splitChild? row27658Orientation.signs box27658_0_gram22_run0 0 0 0 7 (85065168438236) false = box27658_0_gram22_left := by decide +kernel

private def box27658_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram22_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27658_0_gram22_right : Option (Grid 12) := box27658_0_gram22_rightRows.map Grid.ofRows
private theorem box27658_0_gram22_right_eq : splitChild? row27658Orientation.signs box27658_0_gram22_run0 0 0 0 7 (85065168438236) true = box27658_0_gram22_right := by decide +kernel

private def box27658_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram22_left.bind (run row27658Orientation.signs 1 0x5021))).map Grid.toRows)
private def box27658_0_gram23_run0 : Option (Grid 12) := box27658_0_gram23_run0Rows.map Grid.ofRows
private theorem box27658_0_gram23_run0_eq : (box27658_0_gram22_left.bind (run row27658Orientation.signs 1 0x5021)) = box27658_0_gram23_run0 := by decide +kernel

private theorem box27658_0_gram23_run : box27658_0_gram22_left.bind (run row27658Orientation.signs 1 0x5021) = box27658_0_gram23_run0 :=
  box27658_0_gram23_run0_eq

private def box27658_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram23_run0 0 0 1 7 (-117319268176133) false).map Grid.toRows)
private def box27658_0_gram23_left : Option (Grid 12) := box27658_0_gram23_leftRows.map Grid.ofRows
private theorem box27658_0_gram23_left_eq : splitChild? row27658Orientation.signs box27658_0_gram23_run0 0 0 1 7 (-117319268176133) false = box27658_0_gram23_left := by decide +kernel

private def box27658_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram23_run0 0 0 1 7 (-117319268176133) true).map Grid.toRows)
private def box27658_0_gram23_right : Option (Grid 12) := box27658_0_gram23_rightRows.map Grid.ofRows
private theorem box27658_0_gram23_right_eq : splitChild? row27658Orientation.signs box27658_0_gram23_run0 0 0 1 7 (-117319268176133) true = box27658_0_gram23_right := by decide +kernel

private def box27658_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram23_left.bind (run row27658Orientation.signs 12 0xb38476929270435097408541502121305471807132707310))).map Grid.toRows)
private def box27658_0_gram24_run0 : Option (Grid 12) := box27658_0_gram24_run0Rows.map Grid.ofRows
private theorem box27658_0_gram24_run0_eq : (box27658_0_gram23_left.bind (run row27658Orientation.signs 12 0xb38476929270435097408541502121305471807132707310)) = box27658_0_gram24_run0 := by decide +kernel

private theorem box27658_0_gram24_run : box27658_0_gram23_left.bind (run row27658Orientation.signs 12 0xb38476929270435097408541502121305471807132707310) = box27658_0_gram24_run0 :=
  box27658_0_gram24_run0_eq

private def box27658_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram24_run0 0 0 0 7 (73155953377515) false).map Grid.toRows)
private def box27658_0_gram24_left : Option (Grid 12) := box27658_0_gram24_leftRows.map Grid.ofRows
private theorem box27658_0_gram24_left_eq : splitChild? row27658Orientation.signs box27658_0_gram24_run0 0 0 0 7 (73155953377515) false = box27658_0_gram24_left := by decide +kernel

private def box27658_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram24_run0 0 0 0 7 (73155953377515) true).map Grid.toRows)
private def box27658_0_gram24_right : Option (Grid 12) := box27658_0_gram24_rightRows.map Grid.ofRows
private theorem box27658_0_gram24_right_eq : splitChild? row27658Orientation.signs box27658_0_gram24_run0 0 0 0 7 (73155953377515) true = box27658_0_gram24_right := by decide +kernel

private def box27658_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram24_left.bind (run row27658Orientation.signs 15 0x9740b54021306120b084b083807360735073763240715341437032707310))).map Grid.toRows)
private def box27658_0_gram25_run0 : Option (Grid 12) := box27658_0_gram25_run0Rows.map Grid.ofRows
private theorem box27658_0_gram25_run0_eq : (box27658_0_gram24_left.bind (run row27658Orientation.signs 15 0x9740b54021306120b084b083807360735073763240715341437032707310)) = box27658_0_gram25_run0 := by decide +kernel

private theorem box27658_0_gram25_run : box27658_0_gram24_left.bind (run row27658Orientation.signs 15 0x9740b54021306120b084b083807360735073763240715341437032707310) = box27658_0_gram25_run0 :=
  box27658_0_gram25_run0_eq

private def box27658_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram25_run0 0 0 1 7 (-123837276024977) false).map Grid.toRows)
private def box27658_0_gram25_left : Option (Grid 12) := box27658_0_gram25_leftRows.map Grid.ofRows
private theorem box27658_0_gram25_left_eq : splitChild? row27658Orientation.signs box27658_0_gram25_run0 0 0 1 7 (-123837276024977) false = box27658_0_gram25_left := by decide +kernel

private def box27658_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram25_run0 0 0 1 7 (-123837276024977) true).map Grid.toRows)
private def box27658_0_gram25_right : Option (Grid 12) := box27658_0_gram25_rightRows.map Grid.ofRows
private theorem box27658_0_gram25_right_eq : splitChild? row27658Orientation.signs box27658_0_gram25_run0 0 0 1 7 (-123837276024977) true = box27658_0_gram25_right := by decide +kernel

private def box27658_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram25_left.bind (run row27658Orientation.signs 32 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175b152a152763261326397a796b296b6a521746573527376325341b29092704270a9509740954043106397a9b6b6a5b08465739073a062763297406397609790737632534140319740431065ba6397b584b184b193907391524251405185414031927097409540b384917461739073763285715471437182715071407132707310))).map Grid.toRows)
private def box27658_0_gram26_run0 : Option (Grid 12) := box27658_0_gram26_run0Rows.map Grid.ofRows
private theorem box27658_0_gram26_run0_eq : (box27658_0_gram25_left.bind (run row27658Orientation.signs 32 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175b152a152763261326397a796b296b6a521746573527376325341b29092704270a9509740954043106397a9b6b6a5b08465739073a062763297406397609790737632534140319740431065ba6397b584b184b193907391524251405185414031927097409540b384917461739073763285715471437182715071407132707310)) = box27658_0_gram26_run0 := by decide +kernel

private def box27658_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram26_run0.bind (run row27658Orientation.signs 32 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175b152a152763261326397a796b296b6a521746573527376325341b29092704270a9509740954043106397a9b6b6a5b08465739073a06276329740639760979073))).map Grid.toRows)
private def box27658_0_gram26_run32 : Option (Grid 12) := box27658_0_gram26_run32Rows.map Grid.ofRows
private theorem box27658_0_gram26_run32_eq : (box27658_0_gram26_run0.bind (run row27658Orientation.signs 32 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175b152a152763261326397a796b296b6a521746573527376325341b29092704270a9509740954043106397a9b6b6a5b08465739073a06276329740639760979073)) = box27658_0_gram26_run32 := by decide +kernel

private def box27658_0_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram26_run32.bind (run row27658Orientation.signs 11 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175))).map Grid.toRows)
private def box27658_0_gram26_run64 : Option (Grid 12) := box27658_0_gram26_run64Rows.map Grid.ofRows
private theorem box27658_0_gram26_run64_eq : (box27658_0_gram26_run32.bind (run row27658Orientation.signs 11 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175)) = box27658_0_gram26_run64 := by decide +kernel

private theorem box27658_0_gram26_run : box27658_0_gram25_left.bind (run row27658Orientation.signs 75 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175b152a152763261326397a796b296b6a521746573527376325341b29092704270a9509740954043106397a9b6b6a5b08465739073a062763297406397609790737632534140319740431065ba6397b584b184b193907391524251405185414031927097409540b384917461739073763285715471437182715071407132707310) = box27658_0_gram26_run64 :=
  run_from_eq row27658Orientation.signs 32 43 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175b152a152763261326397a796b296b6a521746573527376325341b29092704270a9509740954043106397a9b6b6a5b08465739073a062763297406397609790737632534140319740431065ba6397b584b184b193907391524251405185414031927097409540b384917461739073763285715471437182715071407132707310 box27658_0_gram26_run0_eq (run_from_eq row27658Orientation.signs 32 11 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175b152a152763261326397a796b296b6a521746573527376325341b29092704270a9509740954043106397a9b6b6a5b08465739073a06276329740639760979073 box27658_0_gram26_run32_eq (box27658_0_gram26_run64_eq))

def box27658_0_gram26 : Tree 12 := .close 75 0x21b8b1a2a162b1526132a2b1b2a1b281a2616397a175b152a152763261326397a796b296b6a521746573527376325341b29092704270a9509740954043106397a9b6b6a5b08465739073a062763297406397609790737632534140319740431065ba6397b584b184b193907391524251405185414031927097409540b384917461739073763285715471437182715071407132707310
private theorem box27658_0_gram26_checked : box27658_0_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram26_run (by decide +kernel)

private def box27658_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram25_right.bind (run row27658Orientation.signs 32 0x21b8b2a5b1a2b152a152b281b296a296b6a5b184b193b152915292709170a9509740954065bab296b6a5b584b38490736532405185415321b290927097409073a0528571547182715271507140715021327021707310))).map Grid.toRows)
private def box27658_0_gram27_run0 : Option (Grid 12) := box27658_0_gram27_run0Rows.map Grid.ofRows
private theorem box27658_0_gram27_run0_eq : (box27658_0_gram25_right.bind (run row27658Orientation.signs 32 0x21b8b2a5b1a2b152a152b281b296a296b6a5b184b193b152915292709170a9509740954065bab296b6a5b584b38490736532405185415321b290927097409073a0528571547182715271507140715021327021707310)) = box27658_0_gram27_run0 := by decide +kernel

private def box27658_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram27_run0.bind (run row27658Orientation.signs 11 0x21b8b2a5b1a2b152a152b281b296a296b6a5b184b193))).map Grid.toRows)
private def box27658_0_gram27_run32 : Option (Grid 12) := box27658_0_gram27_run32Rows.map Grid.ofRows
private theorem box27658_0_gram27_run32_eq : (box27658_0_gram27_run0.bind (run row27658Orientation.signs 11 0x21b8b2a5b1a2b152a152b281b296a296b6a5b184b193)) = box27658_0_gram27_run32 := by decide +kernel

private theorem box27658_0_gram27_run : box27658_0_gram25_right.bind (run row27658Orientation.signs 43 0x21b8b2a5b1a2b152a152b281b296a296b6a5b184b193b152915292709170a9509740954065bab296b6a5b584b38490736532405185415321b290927097409073a0528571547182715271507140715021327021707310) = box27658_0_gram27_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x21b8b2a5b1a2b152a152b281b296a296b6a5b184b193b152915292709170a9509740954065bab296b6a5b584b38490736532405185415321b290927097409073a0528571547182715271507140715021327021707310 box27658_0_gram27_run0_eq (box27658_0_gram27_run32_eq)

def box27658_0_gram27 : Tree 12 := .close 43 0x21b8b2a5b1a2b152a152b281b296a296b6a5b184b193b152915292709170a9509740954065bab296b6a5b584b38490736532405185415321b290927097409073a0528571547182715271507140715021327021707310
private theorem box27658_0_gram27_checked : box27658_0_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram27_run (by decide +kernel)

def box27658_0_gram25 : Tree 12 := .split 15 0x9740b54021306120b084b083807360735073763240715341437032707310 1 7 (-123837276024977) box27658_0_gram26 box27658_0_gram27
private theorem box27658_0_gram25_checked : box27658_0_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram25_run box27658_0_gram25_left_eq box27658_0_gram25_right_eq box27658_0_gram26_checked box27658_0_gram27_checked

private def box27658_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram24_right.bind (run row27658Orientation.signs 22 0x65ba2174907342709740b54040514031b084b083615276326532437180715071534150414231437032707310))).map Grid.toRows)
private def box27658_0_gram28_run0 : Option (Grid 12) := box27658_0_gram28_run0Rows.map Grid.ofRows
private theorem box27658_0_gram28_run0_eq : (box27658_0_gram24_right.bind (run row27658Orientation.signs 22 0x65ba2174907342709740b54040514031b084b083615276326532437180715071534150414231437032707310)) = box27658_0_gram28_run0 := by decide +kernel

private theorem box27658_0_gram28_run : box27658_0_gram24_right.bind (run row27658Orientation.signs 22 0x65ba2174907342709740b54040514031b084b083615276326532437180715071534150414231437032707310) = box27658_0_gram28_run0 :=
  box27658_0_gram28_run0_eq

private def box27658_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram28_run0 0 0 1 7 (-123837276024977) false).map Grid.toRows)
private def box27658_0_gram28_left : Option (Grid 12) := box27658_0_gram28_leftRows.map Grid.ofRows
private theorem box27658_0_gram28_left_eq : splitChild? row27658Orientation.signs box27658_0_gram28_run0 0 0 1 7 (-123837276024977) false = box27658_0_gram28_left := by decide +kernel

private def box27658_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram28_run0 0 0 1 7 (-123837276024977) true).map Grid.toRows)
private def box27658_0_gram28_right : Option (Grid 12) := box27658_0_gram28_rightRows.map Grid.ofRows
private theorem box27658_0_gram28_right_eq : splitChild? row27658Orientation.signs box27658_0_gram28_run0 0 0 1 7 (-123837276024977) true = box27658_0_gram28_right := by decide +kernel

private def box27658_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram28_left.bind (run row27658Orientation.signs 25 0xa263a253a352a2615341a3b9a397a9b6b6a5a165b584b3842174657352736173763261328571547143715341437032707310))).map Grid.toRows)
private def box27658_0_gram29_run0 : Option (Grid 12) := box27658_0_gram29_run0Rows.map Grid.ofRows
private theorem box27658_0_gram29_run0_eq : (box27658_0_gram28_left.bind (run row27658Orientation.signs 25 0xa263a253a352a2615341a3b9a397a9b6b6a5a165b584b3842174657352736173763261328571547143715341437032707310)) = box27658_0_gram29_run0 := by decide +kernel

private theorem box27658_0_gram29_run : box27658_0_gram28_left.bind (run row27658Orientation.signs 25 0xa263a253a352a2615341a3b9a397a9b6b6a5a165b584b3842174657352736173763261328571547143715341437032707310) = box27658_0_gram29_run0 :=
  box27658_0_gram29_run0_eq

def box27658_0_gram29 : Tree 12 := .close 25 0xa263a253a352a2615341a3b9a397a9b6b6a5a165b584b3842174657352736173763261328571547143715341437032707310
private theorem box27658_0_gram29_checked : box27658_0_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram29_run (by decide +kernel)

private def box27658_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram28_right.bind (run row27658Orientation.signs 32 0xa263a253a352a3b96397a9b652a6a296b6a5b593a253b3526532a351b290927097409540a3b9a9b6b6a5b2a5a265b584b08465735273854153415041403165bab584b3848571547143715071))).map Grid.toRows)
private def box27658_0_gram30_run0 : Option (Grid 12) := box27658_0_gram30_run0Rows.map Grid.ofRows
private theorem box27658_0_gram30_run0_eq : (box27658_0_gram28_right.bind (run row27658Orientation.signs 32 0xa263a253a352a3b96397a9b652a6a296b6a5b593a253b3526532a351b290927097409540a3b9a9b6b6a5b2a5a265b584b08465735273854153415041403165bab584b3848571547143715071)) = box27658_0_gram30_run0 := by decide +kernel

private def box27658_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram30_run0.bind (run row27658Orientation.signs 6 0xa263a253a352a3b96397a9b6))).map Grid.toRows)
private def box27658_0_gram30_run32 : Option (Grid 12) := box27658_0_gram30_run32Rows.map Grid.ofRows
private theorem box27658_0_gram30_run32_eq : (box27658_0_gram30_run0.bind (run row27658Orientation.signs 6 0xa263a253a352a3b96397a9b6)) = box27658_0_gram30_run32 := by decide +kernel

private theorem box27658_0_gram30_run : box27658_0_gram28_right.bind (run row27658Orientation.signs 38 0xa263a253a352a3b96397a9b652a6a296b6a5b593a253b3526532a351b290927097409540a3b9a9b6b6a5b2a5a265b584b08465735273854153415041403165bab584b3848571547143715071) = box27658_0_gram30_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xa263a253a352a3b96397a9b652a6a296b6a5b593a253b3526532a351b290927097409540a3b9a9b6b6a5b2a5a265b584b08465735273854153415041403165bab584b3848571547143715071 box27658_0_gram30_run0_eq (box27658_0_gram30_run32_eq)

def box27658_0_gram30 : Tree 12 := .close 38 0xa263a253a352a3b96397a9b652a6a296b6a5b593a253b3526532a351b290927097409540a3b9a9b6b6a5b2a5a265b584b08465735273854153415041403165bab584b3848571547143715071
private theorem box27658_0_gram30_checked : box27658_0_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram30_run (by decide +kernel)

def box27658_0_gram28 : Tree 12 := .split 22 0x65ba2174907342709740b54040514031b084b083615276326532437180715071534150414231437032707310 1 7 (-123837276024977) box27658_0_gram29 box27658_0_gram30
private theorem box27658_0_gram28_checked : box27658_0_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram28_run box27658_0_gram28_left_eq box27658_0_gram28_right_eq box27658_0_gram29_checked box27658_0_gram30_checked

def box27658_0_gram24 : Tree 12 := .split 12 0xb38476929270435097408541502121305471807132707310 0 7 (73155953377515) box27658_0_gram25 box27658_0_gram28
private theorem box27658_0_gram24_checked : box27658_0_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram24_run box27658_0_gram24_left_eq box27658_0_gram24_right_eq box27658_0_gram25_checked box27658_0_gram28_checked

private def box27658_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram23_right.bind (run row27658Orientation.signs 4 0x7692927097405471))).map Grid.toRows)
private def box27658_0_gram31_run0 : Option (Grid 12) := box27658_0_gram31_run0Rows.map Grid.ofRows
private theorem box27658_0_gram31_run0_eq : (box27658_0_gram23_right.bind (run row27658Orientation.signs 4 0x7692927097405471)) = box27658_0_gram31_run0 := by decide +kernel

private theorem box27658_0_gram31_run : box27658_0_gram23_right.bind (run row27658Orientation.signs 4 0x7692927097405471) = box27658_0_gram31_run0 :=
  box27658_0_gram31_run0_eq

private def box27658_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram31_run0 0 0 0 7 (73155953377515) false).map Grid.toRows)
private def box27658_0_gram31_left : Option (Grid 12) := box27658_0_gram31_leftRows.map Grid.ofRows
private theorem box27658_0_gram31_left_eq : splitChild? row27658Orientation.signs box27658_0_gram31_run0 0 0 0 7 (73155953377515) false = box27658_0_gram31_left := by decide +kernel

private def box27658_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram31_run0 0 0 0 7 (73155953377515) true).map Grid.toRows)
private def box27658_0_gram31_right : Option (Grid 12) := box27658_0_gram31_rightRows.map Grid.ofRows
private theorem box27658_0_gram31_right_eq : splitChild? row27658Orientation.signs box27658_0_gram31_run0 0 0 0 7 (73155953377515) true = box27658_0_gram31_right := by decide +kernel

private def box27658_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram31_left.bind (run row27658Orientation.signs 32 0x965395626352954065bab6a565324051b6215321b5406120321065ba61976097b296b0a5b284b184b084a0527632b2815271507142515021b690b2908470927082704270b170917021709740b54021304297b0845074b08380736073769240719270327097407310))).map Grid.toRows)
private def box27658_0_gram32_run0 : Option (Grid 12) := box27658_0_gram32_run0Rows.map Grid.ofRows
private theorem box27658_0_gram32_run0_eq : (box27658_0_gram31_left.bind (run row27658Orientation.signs 32 0x965395626352954065bab6a565324051b6215321b5406120321065ba61976097b296b0a5b284b184b084a0527632b2815271507142515021b690b2908470927082704270b170917021709740b54021304297b0845074b08380736073769240719270327097407310)) = box27658_0_gram32_run0 := by decide +kernel

private def box27658_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram32_run0.bind (run row27658Orientation.signs 20 0x965395626352954065bab6a565324051b6215321b5406120321065ba61976097b296b0a5b284b184))).map Grid.toRows)
private def box27658_0_gram32_run32 : Option (Grid 12) := box27658_0_gram32_run32Rows.map Grid.ofRows
private theorem box27658_0_gram32_run32_eq : (box27658_0_gram32_run0.bind (run row27658Orientation.signs 20 0x965395626352954065bab6a565324051b6215321b5406120321065ba61976097b296b0a5b284b184)) = box27658_0_gram32_run32 := by decide +kernel

private theorem box27658_0_gram32_run : box27658_0_gram31_left.bind (run row27658Orientation.signs 52 0x965395626352954065bab6a565324051b6215321b5406120321065ba61976097b296b0a5b284b184b084a0527632b2815271507142515021b690b2908470927082704270b170917021709740b54021304297b0845074b08380736073769240719270327097407310) = box27658_0_gram32_run32 :=
  run_from_eq row27658Orientation.signs 32 20 0x965395626352954065bab6a565324051b6215321b5406120321065ba61976097b296b0a5b284b184b084a0527632b2815271507142515021b690b2908470927082704270b170917021709740b54021304297b0845074b08380736073769240719270327097407310 box27658_0_gram32_run0_eq (box27658_0_gram32_run32_eq)

def box27658_0_gram32 : Tree 12 := .close 52 0x965395626352954065bab6a565324051b6215321b5406120321065ba61976097b296b0a5b284b184b084a0527632b2815271507142515021b690b2908470927082704270b170917021709740b54021304297b0845074b08380736073769240719270327097407310
private theorem box27658_0_gram32_checked : box27658_0_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram32_run (by decide +kernel)

private def box27658_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram31_right.bind (run row27658Orientation.signs 9 0x21304297b384507353414370927032707310))).map Grid.toRows)
private def box27658_0_gram33_run0 : Option (Grid 12) := box27658_0_gram33_run0Rows.map Grid.ofRows
private theorem box27658_0_gram33_run0_eq : (box27658_0_gram31_right.bind (run row27658Orientation.signs 9 0x21304297b384507353414370927032707310)) = box27658_0_gram33_run0 := by decide +kernel

private theorem box27658_0_gram33_run : box27658_0_gram31_right.bind (run row27658Orientation.signs 9 0x21304297b384507353414370927032707310) = box27658_0_gram33_run0 :=
  box27658_0_gram33_run0_eq

private def box27658_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram33_run0 0 0 1 7 (-110801260327289) false).map Grid.toRows)
private def box27658_0_gram33_left : Option (Grid 12) := box27658_0_gram33_leftRows.map Grid.ofRows
private theorem box27658_0_gram33_left_eq : splitChild? row27658Orientation.signs box27658_0_gram33_run0 0 0 1 7 (-110801260327289) false = box27658_0_gram33_left := by decide +kernel

private def box27658_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram33_run0 0 0 1 7 (-110801260327289) true).map Grid.toRows)
private def box27658_0_gram33_right : Option (Grid 12) := box27658_0_gram33_rightRows.map Grid.ofRows
private theorem box27658_0_gram33_right_eq : splitChild? row27658Orientation.signs box27658_0_gram33_run0 0 0 1 7 (-110801260327289) true = box27658_0_gram33_right := by decide +kernel

private def box27658_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram33_left.bind (run row27658Orientation.signs 32 0xa062a052a2b1b2a1b2818271527121ba6097a1759073a763a263a352b152b281a3519740a3b9b2a6a296b184b1939073b352b152a152b2909270a95097409540a9b6b6a5b2a5a2659073a05265328271527140512170974065bab584917421749073507140518541534142709740b540b084b083807350737632857184715471437180715071407132707310))).map Grid.toRows)
private def box27658_0_gram34_run0 : Option (Grid 12) := box27658_0_gram34_run0Rows.map Grid.ofRows
private theorem box27658_0_gram34_run0_eq : (box27658_0_gram33_left.bind (run row27658Orientation.signs 32 0xa062a052a2b1b2a1b2818271527121ba6097a1759073a763a263a352b152b281a3519740a3b9b2a6a296b184b1939073b352b152a152b2909270a95097409540a9b6b6a5b2a5a2659073a05265328271527140512170974065bab584917421749073507140518541534142709740b540b084b083807350737632857184715471437180715071407132707310)) = box27658_0_gram34_run0 := by decide +kernel

private def box27658_0_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram34_run0.bind (run row27658Orientation.signs 32 0xa062a052a2b1b2a1b2818271527121ba6097a1759073a763a263a352b152b281a3519740a3b9b2a6a296b184b1939073b352b152a152b2909270a95097409540a9b6b6a5b2a5a2659073a052))).map Grid.toRows)
private def box27658_0_gram34_run32 : Option (Grid 12) := box27658_0_gram34_run32Rows.map Grid.ofRows
private theorem box27658_0_gram34_run32_eq : (box27658_0_gram34_run0.bind (run row27658Orientation.signs 32 0xa062a052a2b1b2a1b2818271527121ba6097a1759073a763a263a352b152b281a3519740a3b9b2a6a296b184b1939073b352b152a152b2909270a95097409540a9b6b6a5b2a5a2659073a052)) = box27658_0_gram34_run32 := by decide +kernel

private def box27658_0_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram34_run32.bind (run row27658Orientation.signs 6 0xa062a052a2b1b2a1b2818271))).map Grid.toRows)
private def box27658_0_gram34_run64 : Option (Grid 12) := box27658_0_gram34_run64Rows.map Grid.ofRows
private theorem box27658_0_gram34_run64_eq : (box27658_0_gram34_run32.bind (run row27658Orientation.signs 6 0xa062a052a2b1b2a1b2818271)) = box27658_0_gram34_run64 := by decide +kernel

private theorem box27658_0_gram34_run : box27658_0_gram33_left.bind (run row27658Orientation.signs 70 0xa062a052a2b1b2a1b2818271527121ba6097a1759073a763a263a352b152b281a3519740a3b9b2a6a296b184b1939073b352b152a152b2909270a95097409540a9b6b6a5b2a5a2659073a05265328271527140512170974065bab584917421749073507140518541534142709740b540b084b083807350737632857184715471437180715071407132707310) = box27658_0_gram34_run64 :=
  run_from_eq row27658Orientation.signs 32 38 0xa062a052a2b1b2a1b2818271527121ba6097a1759073a763a263a352b152b281a3519740a3b9b2a6a296b184b1939073b352b152a152b2909270a95097409540a9b6b6a5b2a5a2659073a05265328271527140512170974065bab584917421749073507140518541534142709740b540b084b083807350737632857184715471437180715071407132707310 box27658_0_gram34_run0_eq (run_from_eq row27658Orientation.signs 32 6 0xa062a052a2b1b2a1b2818271527121ba6097a1759073a763a263a352b152b281a3519740a3b9b2a6a296b184b1939073b352b152a152b2909270a95097409540a9b6b6a5b2a5a2659073a052 box27658_0_gram34_run32_eq (box27658_0_gram34_run64_eq))

def box27658_0_gram34 : Tree 12 := .close 70 0xa062a052a2b1b2a1b2818271527121ba6097a1759073a763a263a352b152b281a3519740a3b9b2a6a296b184b1939073b352b152a152b2909270a95097409540a9b6b6a5b2a5a2659073a05265328271527140512170974065bab584917421749073507140518541534142709740b540b084b083807350737632857184715471437180715071407132707310
private theorem box27658_0_gram34_checked : box27658_0_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram34_run (by decide +kernel)

private def box27658_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram33_right.bind (run row27658Orientation.signs 27 0x95639562635253414370954065ba905340515321b690b5409540b084b083807360738072763284715471527150714071327021707310))).map Grid.toRows)
private def box27658_0_gram35_run0 : Option (Grid 12) := box27658_0_gram35_run0Rows.map Grid.ofRows
private theorem box27658_0_gram35_run0_eq : (box27658_0_gram33_right.bind (run row27658Orientation.signs 27 0x95639562635253414370954065ba905340515321b690b5409540b084b083807360738072763284715471527150714071327021707310)) = box27658_0_gram35_run0 := by decide +kernel

private theorem box27658_0_gram35_run : box27658_0_gram33_right.bind (run row27658Orientation.signs 27 0x95639562635253414370954065ba905340515321b690b5409540b084b083807360738072763284715471527150714071327021707310) = box27658_0_gram35_run0 :=
  box27658_0_gram35_run0_eq

def box27658_0_gram35 : Tree 12 := .close 27 0x95639562635253414370954065ba905340515321b690b5409540b084b083807360738072763284715471527150714071327021707310
private theorem box27658_0_gram35_checked : box27658_0_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram35_run (by decide +kernel)

def box27658_0_gram33 : Tree 12 := .split 9 0x21304297b384507353414370927032707310 1 7 (-110801260327289) box27658_0_gram34 box27658_0_gram35
private theorem box27658_0_gram33_checked : box27658_0_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram33_run box27658_0_gram33_left_eq box27658_0_gram33_right_eq box27658_0_gram34_checked box27658_0_gram35_checked

def box27658_0_gram31 : Tree 12 := .split 4 0x7692927097405471 0 7 (73155953377515) box27658_0_gram32 box27658_0_gram33
private theorem box27658_0_gram31_checked : box27658_0_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram31_run box27658_0_gram31_left_eq box27658_0_gram31_right_eq box27658_0_gram32_checked box27658_0_gram33_checked

def box27658_0_gram23 : Tree 12 := .split 1 0x5021 1 7 (-117319268176133) box27658_0_gram24 box27658_0_gram31
private theorem box27658_0_gram23_checked : box27658_0_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram23_run box27658_0_gram23_left_eq box27658_0_gram23_right_eq box27658_0_gram24_checked box27658_0_gram31_checked

private def box27658_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram22_right.bind (run row27658Orientation.signs 7 0xb083b38443508071507132707310))).map Grid.toRows)
private def box27658_0_gram36_run0 : Option (Grid 12) := box27658_0_gram36_run0Rows.map Grid.ofRows
private theorem box27658_0_gram36_run0_eq : (box27658_0_gram22_right.bind (run row27658Orientation.signs 7 0xb083b38443508071507132707310)) = box27658_0_gram36_run0 := by decide +kernel

private theorem box27658_0_gram36_run : box27658_0_gram22_right.bind (run row27658Orientation.signs 7 0xb083b38443508071507132707310) = box27658_0_gram36_run0 :=
  box27658_0_gram36_run0_eq

private def box27658_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram36_run0 0 0 1 7 (-117319268176133) false).map Grid.toRows)
private def box27658_0_gram36_left : Option (Grid 12) := box27658_0_gram36_leftRows.map Grid.ofRows
private theorem box27658_0_gram36_left_eq : splitChild? row27658Orientation.signs box27658_0_gram36_run0 0 0 1 7 (-117319268176133) false = box27658_0_gram36_left := by decide +kernel

private def box27658_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram36_run0 0 0 1 7 (-117319268176133) true).map Grid.toRows)
private def box27658_0_gram36_right : Option (Grid 12) := box27658_0_gram36_rightRows.map Grid.ofRows
private theorem box27658_0_gram36_right_eq : splitChild? row27658Orientation.signs box27658_0_gram36_run0 0 0 1 7 (-117319268176133) true = box27658_0_gram36_right := by decide +kernel

private def box27658_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram36_left.bind (run row27658Orientation.signs 18 0x52a6a253a3b9a9b6b6a5657352735341b540b384b0847632547143718071507132707310))).map Grid.toRows)
private def box27658_0_gram37_run0 : Option (Grid 12) := box27658_0_gram37_run0Rows.map Grid.ofRows
private theorem box27658_0_gram37_run0_eq : (box27658_0_gram36_left.bind (run row27658Orientation.signs 18 0x52a6a253a3b9a9b6b6a5657352735341b540b384b0847632547143718071507132707310)) = box27658_0_gram37_run0 := by decide +kernel

private theorem box27658_0_gram37_run : box27658_0_gram36_left.bind (run row27658Orientation.signs 18 0x52a6a253a3b9a9b6b6a5657352735341b540b384b0847632547143718071507132707310) = box27658_0_gram37_run0 :=
  box27658_0_gram37_run0_eq

def box27658_0_gram37 : Tree 12 := .close 18 0x52a6a253a3b9a9b6b6a5657352735341b540b384b0847632547143718071507132707310
private theorem box27658_0_gram37_checked : box27658_0_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram37_run (by decide +kernel)

private def box27658_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram36_right.bind (run row27658Orientation.signs 13 0x65bab584b540b084b0834253b384854153414350857154714371))).map Grid.toRows)
private def box27658_0_gram38_run0 : Option (Grid 12) := box27658_0_gram38_run0Rows.map Grid.ofRows
private theorem box27658_0_gram38_run0_eq : (box27658_0_gram36_right.bind (run row27658Orientation.signs 13 0x65bab584b540b084b0834253b384854153414350857154714371)) = box27658_0_gram38_run0 := by decide +kernel

private theorem box27658_0_gram38_run : box27658_0_gram36_right.bind (run row27658Orientation.signs 13 0x65bab584b540b084b0834253b384854153414350857154714371) = box27658_0_gram38_run0 :=
  box27658_0_gram38_run0_eq

private def box27658_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram38_run0 0 0 0 7 (96974383498957) false).map Grid.toRows)
private def box27658_0_gram38_left : Option (Grid 12) := box27658_0_gram38_leftRows.map Grid.ofRows
private theorem box27658_0_gram38_left_eq : splitChild? row27658Orientation.signs box27658_0_gram38_run0 0 0 0 7 (96974383498957) false = box27658_0_gram38_left := by decide +kernel

private def box27658_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram38_run0 0 0 0 7 (96974383498957) true).map Grid.toRows)
private def box27658_0_gram38_right : Option (Grid 12) := box27658_0_gram38_rightRows.map Grid.ofRows
private theorem box27658_0_gram38_right_eq : splitChild? row27658Orientation.signs box27658_0_gram38_run0 0 0 0 7 (96974383498957) true = box27658_0_gram38_right := by decide +kernel

private def box27658_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram38_left.bind (run row27658Orientation.signs 8 0x40316173615276326532437132707310))).map Grid.toRows)
private def box27658_0_gram39_run0 : Option (Grid 12) := box27658_0_gram39_run0Rows.map Grid.ofRows
private theorem box27658_0_gram39_run0_eq : (box27658_0_gram38_left.bind (run row27658Orientation.signs 8 0x40316173615276326532437132707310)) = box27658_0_gram39_run0 := by decide +kernel

private theorem box27658_0_gram39_run : box27658_0_gram38_left.bind (run row27658Orientation.signs 8 0x40316173615276326532437132707310) = box27658_0_gram39_run0 :=
  box27658_0_gram39_run0_eq

private def box27658_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram39_run0 0 0 1 7 (-110801260327289) false).map Grid.toRows)
private def box27658_0_gram39_left : Option (Grid 12) := box27658_0_gram39_leftRows.map Grid.ofRows
private theorem box27658_0_gram39_left_eq : splitChild? row27658Orientation.signs box27658_0_gram39_run0 0 0 1 7 (-110801260327289) false = box27658_0_gram39_left := by decide +kernel

private def box27658_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram39_run0 0 0 1 7 (-110801260327289) true).map Grid.toRows)
private def box27658_0_gram39_right : Option (Grid 12) := box27658_0_gram39_rightRows.map Grid.ofRows
private theorem box27658_0_gram39_right_eq : splitChild? row27658Orientation.signs box27658_0_gram39_run0 0 0 1 7 (-110801260327289) true = box27658_0_gram39_right := by decide +kernel

private def box27658_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram39_left.bind (run row27658Orientation.signs 32 0xa263a253a352a3b9a9b652a6a296b6a5b584a25392536532a35185415341954065baa3b9a9b6b6a5a165b584b3846573527361737632857184715471437150715341437032707310))).map Grid.toRows)
private def box27658_0_gram40_run0 : Option (Grid 12) := box27658_0_gram40_run0Rows.map Grid.ofRows
private theorem box27658_0_gram40_run0_eq : (box27658_0_gram39_left.bind (run row27658Orientation.signs 32 0xa263a253a352a3b9a9b652a6a296b6a5b584a25392536532a35185415341954065baa3b9a9b6b6a5a165b584b3846573527361737632857184715471437150715341437032707310)) = box27658_0_gram40_run0 := by decide +kernel

private def box27658_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram40_run0.bind (run row27658Orientation.signs 4 0xa263a253a352a3b9))).map Grid.toRows)
private def box27658_0_gram40_run32 : Option (Grid 12) := box27658_0_gram40_run32Rows.map Grid.ofRows
private theorem box27658_0_gram40_run32_eq : (box27658_0_gram40_run0.bind (run row27658Orientation.signs 4 0xa263a253a352a3b9)) = box27658_0_gram40_run32 := by decide +kernel

private theorem box27658_0_gram40_run : box27658_0_gram39_left.bind (run row27658Orientation.signs 36 0xa263a253a352a3b9a9b652a6a296b6a5b584a25392536532a35185415341954065baa3b9a9b6b6a5a165b584b3846573527361737632857184715471437150715341437032707310) = box27658_0_gram40_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0xa263a253a352a3b9a9b652a6a296b6a5b584a25392536532a35185415341954065baa3b9a9b6b6a5a165b584b3846573527361737632857184715471437150715341437032707310 box27658_0_gram40_run0_eq (box27658_0_gram40_run32_eq)

def box27658_0_gram40 : Tree 12 := .close 36 0xa263a253a352a3b9a9b652a6a296b6a5b584a25392536532a35185415341954065baa3b9a9b6b6a5a165b584b3846573527361737632857184715471437150715341437032707310
private theorem box27658_0_gram40_checked : box27658_0_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram40_run (by decide +kernel)

private def box27658_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram39_right.bind (run row27658Orientation.signs 32 0xa176a175617565a3a763a753a352a321a3b9a9b6b6a5b593b352a152a351b290b2a6a296a1656132927097409540a9b6b6a52174905365324270954065bab5845273854153415041403185718471547143715071))).map Grid.toRows)
private def box27658_0_gram41_run0 : Option (Grid 12) := box27658_0_gram41_run0Rows.map Grid.ofRows
private theorem box27658_0_gram41_run0_eq : (box27658_0_gram39_right.bind (run row27658Orientation.signs 32 0xa176a175617565a3a763a753a352a321a3b9a9b6b6a5b593b352a152a351b290b2a6a296a1656132927097409540a9b6b6a52174905365324270954065bab5845273854153415041403185718471547143715071)) = box27658_0_gram41_run0 := by decide +kernel

private def box27658_0_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram41_run0.bind (run row27658Orientation.signs 10 0xa176a175617565a3a763a753a352a321a3b9a9b6))).map Grid.toRows)
private def box27658_0_gram41_run32 : Option (Grid 12) := box27658_0_gram41_run32Rows.map Grid.ofRows
private theorem box27658_0_gram41_run32_eq : (box27658_0_gram41_run0.bind (run row27658Orientation.signs 10 0xa176a175617565a3a763a753a352a321a3b9a9b6)) = box27658_0_gram41_run32 := by decide +kernel

private theorem box27658_0_gram41_run : box27658_0_gram39_right.bind (run row27658Orientation.signs 42 0xa176a175617565a3a763a753a352a321a3b9a9b6b6a5b593b352a152a351b290b2a6a296a1656132927097409540a9b6b6a52174905365324270954065bab5845273854153415041403185718471547143715071) = box27658_0_gram41_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0xa176a175617565a3a763a753a352a321a3b9a9b6b6a5b593b352a152a351b290b2a6a296a1656132927097409540a9b6b6a52174905365324270954065bab5845273854153415041403185718471547143715071 box27658_0_gram41_run0_eq (box27658_0_gram41_run32_eq)

def box27658_0_gram41 : Tree 12 := .close 42 0xa176a175617565a3a763a753a352a321a3b9a9b6b6a5b593b352a152a351b290b2a6a296a1656132927097409540a9b6b6a52174905365324270954065bab5845273854153415041403185718471547143715071
private theorem box27658_0_gram41_checked : box27658_0_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram41_run (by decide +kernel)

def box27658_0_gram39 : Tree 12 := .split 8 0x40316173615276326532437132707310 1 7 (-110801260327289) box27658_0_gram40 box27658_0_gram41
private theorem box27658_0_gram39_checked : box27658_0_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram39_run box27658_0_gram39_left_eq box27658_0_gram39_right_eq box27658_0_gram40_checked box27658_0_gram41_checked

private def box27658_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram38_right.bind (run row27658Orientation.signs 15 0x52a6a253a3b9a9b6b6a5b3846573527376324371a3515341437032707310))).map Grid.toRows)
private def box27658_0_gram42_run0 : Option (Grid 12) := box27658_0_gram42_run0Rows.map Grid.ofRows
private theorem box27658_0_gram42_run0_eq : (box27658_0_gram38_right.bind (run row27658Orientation.signs 15 0x52a6a253a3b9a9b6b6a5b3846573527376324371a3515341437032707310)) = box27658_0_gram42_run0 := by decide +kernel

private theorem box27658_0_gram42_run : box27658_0_gram38_right.bind (run row27658Orientation.signs 15 0x52a6a253a3b9a9b6b6a5b3846573527376324371a3515341437032707310) = box27658_0_gram42_run0 :=
  box27658_0_gram42_run0_eq

def box27658_0_gram42 : Tree 12 := .close 15 0x52a6a253a3b9a9b6b6a5b3846573527376324371a3515341437032707310
private theorem box27658_0_gram42_checked : box27658_0_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram42_run (by decide +kernel)

def box27658_0_gram38 : Tree 12 := .split 13 0x65bab584b540b084b0834253b384854153414350857154714371 0 7 (96974383498957) box27658_0_gram39 box27658_0_gram42
private theorem box27658_0_gram38_checked : box27658_0_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram38_run box27658_0_gram38_left_eq box27658_0_gram38_right_eq box27658_0_gram39_checked box27658_0_gram42_checked

def box27658_0_gram36 : Tree 12 := .split 7 0xb083b38443508071507132707310 1 7 (-117319268176133) box27658_0_gram37 box27658_0_gram38
private theorem box27658_0_gram36_checked : box27658_0_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram36_run box27658_0_gram36_left_eq box27658_0_gram36_right_eq box27658_0_gram37_checked box27658_0_gram38_checked

def box27658_0_gram22 : Tree 12 := .split 2 0x85415471 0 7 (85065168438236) box27658_0_gram23 box27658_0_gram36
private theorem box27658_0_gram22_checked : box27658_0_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram22_run box27658_0_gram22_left_eq box27658_0_gram22_right_eq box27658_0_gram23_checked box27658_0_gram36_checked

def box27658_0_gram16 : Tree 12 := .split 2 0x80717130 1 7 (-130355283873821) box27658_0_gram17 box27658_0_gram22
theorem box27658_0_gram16_checked : box27658_0_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram16_run box27658_0_gram16_left_eq box27658_0_gram16_right_eq box27658_0_gram17_checked box27658_0_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
