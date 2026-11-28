module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

/-! # Gram checks for row 27689 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram5_left.bind (run row27689Orientation.signs 1 0xb187))).map Grid.toRows)
private def box27689_11_gram6_run0 : Option (Grid 12) := box27689_11_gram6_run0Rows.map Grid.ofRows
private theorem box27689_11_gram6_run0_eq : (box27689_11_gram5_left.bind (run row27689Orientation.signs 1 0xb187)) = box27689_11_gram6_run0 := by decide +kernel

private theorem box27689_11_gram6_run : box27689_11_gram5_left.bind (run row27689Orientation.signs 1 0xb187) = box27689_11_gram6_run0 :=
  box27689_11_gram6_run0_eq

private def box27689_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram6_run0 0 0 3 7 (51948717060130) false).map Grid.toRows)
private def box27689_11_gram6_left : Option (Grid 12) := box27689_11_gram6_leftRows.map Grid.ofRows
private theorem box27689_11_gram6_left_eq : splitChild? row27689Orientation.signs box27689_11_gram6_run0 0 0 3 7 (51948717060130) false = box27689_11_gram6_left := by decide +kernel

private def box27689_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram6_run0 0 0 3 7 (51948717060130) true).map Grid.toRows)
private def box27689_11_gram6_right : Option (Grid 12) := box27689_11_gram6_rightRows.map Grid.ofRows
private theorem box27689_11_gram6_right_eq : splitChild? row27689Orientation.signs box27689_11_gram6_run0 0 0 3 7 (51948717060130) true = box27689_11_gram6_right := by decide +kernel

private def box27689_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram6_left.bind (run row27689Orientation.signs 32 0x43b9b387b174b073b781b490b174b073705150414031b49043b9b387b073b7815471b387b174b49075a3b073b7817051534150415431403143b9b174b490b073b083403143714351547143b9b38775a380737031))).map Grid.toRows)
private def box27689_11_gram7_run0 : Option (Grid 12) := box27689_11_gram7_run0Rows.map Grid.ofRows
private theorem box27689_11_gram7_run0_eq : (box27689_11_gram6_left.bind (run row27689Orientation.signs 32 0x43b9b387b174b073b781b490b174b073705150414031b49043b9b387b073b7815471b387b174b49075a3b073b7817051534150415431403143b9b174b490b073b083403143714351547143b9b38775a380737031)) = box27689_11_gram7_run0 := by decide +kernel

private def box27689_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram7_run0.bind (run row27689Orientation.signs 10 0x43b9b387b174b073b781b490b174b07370515041))).map Grid.toRows)
private def box27689_11_gram7_run32 : Option (Grid 12) := box27689_11_gram7_run32Rows.map Grid.ofRows
private theorem box27689_11_gram7_run32_eq : (box27689_11_gram7_run0.bind (run row27689Orientation.signs 10 0x43b9b387b174b073b781b490b174b07370515041)) = box27689_11_gram7_run32 := by decide +kernel

private theorem box27689_11_gram7_run : box27689_11_gram6_left.bind (run row27689Orientation.signs 42 0x43b9b387b174b073b781b490b174b073705150414031b49043b9b387b073b7815471b387b174b49075a3b073b7817051534150415431403143b9b174b490b073b083403143714351547143b9b38775a380737031) = box27689_11_gram7_run32 :=
  run_from_eq row27689Orientation.signs 32 10 0x43b9b387b174b073b781b490b174b073705150414031b49043b9b387b073b7815471b387b174b49075a3b073b7817051534150415431403143b9b174b490b073b083403143714351547143b9b38775a380737031 box27689_11_gram7_run0_eq (box27689_11_gram7_run32_eq)

private def box27689_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram7_run32 0 0 1 7 (-103857954392577) false).map Grid.toRows)
private def box27689_11_gram7_left : Option (Grid 12) := box27689_11_gram7_leftRows.map Grid.ofRows
private theorem box27689_11_gram7_left_eq : splitChild? row27689Orientation.signs box27689_11_gram7_run32 0 0 1 7 (-103857954392577) false = box27689_11_gram7_left := by decide +kernel

private def box27689_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram7_run32 0 0 1 7 (-103857954392577) true).map Grid.toRows)
private def box27689_11_gram7_right : Option (Grid 12) := box27689_11_gram7_rightRows.map Grid.ofRows
private theorem box27689_11_gram7_right_eq : splitChild? row27689Orientation.signs box27689_11_gram7_run32 0 0 1 7 (-103857954392577) true = box27689_11_gram7_right := by decide +kernel

private def box27689_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram7_left.bind (run row27689Orientation.signs 6 0x73b8b394b781b4714371b490))).map Grid.toRows)
private def box27689_11_gram8_run0 : Option (Grid 12) := box27689_11_gram8_run0Rows.map Grid.ofRows
private theorem box27689_11_gram8_run0_eq : (box27689_11_gram7_left.bind (run row27689Orientation.signs 6 0x73b8b394b781b4714371b490)) = box27689_11_gram8_run0 := by decide +kernel

private theorem box27689_11_gram8_run : box27689_11_gram7_left.bind (run row27689Orientation.signs 6 0x73b8b394b781b4714371b490) = box27689_11_gram8_run0 :=
  box27689_11_gram8_run0_eq

def box27689_11_gram8 : Tree 12 := .close 6 0x73b8b394b781b4714371b490
private theorem box27689_11_gram8_checked : box27689_11_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram8_run (by decide +kernel)

private def box27689_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram7_right.bind (run row27689Orientation.signs 3 0x43b9b4714371))).map Grid.toRows)
private def box27689_11_gram9_run0 : Option (Grid 12) := box27689_11_gram9_run0Rows.map Grid.ofRows
private theorem box27689_11_gram9_run0_eq : (box27689_11_gram7_right.bind (run row27689Orientation.signs 3 0x43b9b4714371)) = box27689_11_gram9_run0 := by decide +kernel

private theorem box27689_11_gram9_run : box27689_11_gram7_right.bind (run row27689Orientation.signs 3 0x43b9b4714371) = box27689_11_gram9_run0 :=
  box27689_11_gram9_run0_eq

def box27689_11_gram9 : Tree 12 := .close 3 0x43b9b4714371
private theorem box27689_11_gram9_checked : box27689_11_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram9_run (by decide +kernel)

def box27689_11_gram7 : Tree 12 := .split 42 0x43b9b387b174b073b781b490b174b073705150414031b49043b9b387b073b7815471b387b174b49075a3b073b7817051534150415431403143b9b174b490b073b083403143714351547143b9b38775a380737031 1 7 (-103857954392577) box27689_11_gram8 box27689_11_gram9
private theorem box27689_11_gram7_checked : box27689_11_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram7_run box27689_11_gram7_left_eq box27689_11_gram7_right_eq box27689_11_gram8_checked box27689_11_gram9_checked

private def box27689_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram6_right.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b193857391738173805391435471537173514351a0517051543170315031403185a743a7b387a387a375817575a38073a453547153717351435180515431703143a7a38761a5a685a47575a38573504354715371735185a753a7a175a97475a3a38743717531))).map Grid.toRows)
private def box27689_11_gram10_run0 : Option (Grid 12) := box27689_11_gram10_run0Rows.map Grid.ofRows
private theorem box27689_11_gram10_run0_eq : (box27689_11_gram6_right.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b193857391738173805391435471537173514351a0517051543170315031403185a743a7b387a387a375817575a38073a453547153717351435180515431703143a7a38761a5a685a47575a38573504354715371735185a753a7a175a97475a3a38743717531)) = box27689_11_gram10_run0 := by decide +kernel

private def box27689_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram10_run0.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b193857391738173805391435471537173514351a0517051543170315031403185a743a7b387))).map Grid.toRows)
private def box27689_11_gram10_run32 : Option (Grid 12) := box27689_11_gram10_run32Rows.map Grid.ofRows
private theorem box27689_11_gram10_run32_eq : (box27689_11_gram10_run0.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b193857391738173805391435471537173514351a0517051543170315031403185a743a7b387)) = box27689_11_gram10_run32 := by decide +kernel

private def box27689_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram10_run32.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b15471537173517031))).map Grid.toRows)
private def box27689_11_gram10_run64 : Option (Grid 12) := box27689_11_gram10_run64Rows.map Grid.ofRows
private theorem box27689_11_gram10_run64_eq : (box27689_11_gram10_run32.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b15471537173517031)) = box27689_11_gram10_run64 := by decide +kernel

private def box27689_11_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram10_run64.bind (run row27689Orientation.signs 7 0x7541543143b9b3a8b397b387b475))).map Grid.toRows)
private def box27689_11_gram10_run96 : Option (Grid 12) := box27689_11_gram10_run96Rows.map Grid.ofRows
private theorem box27689_11_gram10_run96_eq : (box27689_11_gram10_run64.bind (run row27689Orientation.signs 7 0x7541543143b9b3a8b397b387b475)) = box27689_11_gram10_run96 := by decide +kernel

private theorem box27689_11_gram10_run : box27689_11_gram6_right.bind (run row27689Orientation.signs 103 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b193857391738173805391435471537173514351a0517051543170315031403185a743a7b387a387a375817575a38073a453547153717351435180515431703143a7a38761a5a685a47575a38573504354715371735185a753a7a175a97475a3a38743717531) = box27689_11_gram10_run96 :=
  run_from_eq row27689Orientation.signs 32 71 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b193857391738173805391435471537173514351a0517051543170315031403185a743a7b387a387a375817575a38073a453547153717351435180515431703143a7a38761a5a685a47575a38573504354715371735185a753a7a175a97475a3a38743717531 box27689_11_gram10_run0_eq (run_from_eq row27689Orientation.signs 32 39 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b193857391738173805391435471537173514351a0517051543170315031403185a743a7b387 box27689_11_gram10_run32_eq (run_from_eq row27689Orientation.signs 32 7 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b15471537173517031 box27689_11_gram10_run64_eq (box27689_11_gram10_run96_eq)))

def box27689_11_gram10 : Tree 12 := .close 103 0x7541543143b9b3a8b397b387b475a375ba84b58475a3ba9385735471537173515431b490a940974085a743a7b097a387b5868475a37575a3b08390839873a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b193857391738173805391435471537173514351a0517051543170315031403185a743a7b387a387a375817575a38073a453547153717351435180515431703143a7a38761a5a685a47575a38573504354715371735185a753a7a175a97475a3a38743717531
private theorem box27689_11_gram10_checked : box27689_11_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram10_run (by decide +kernel)

def box27689_11_gram6 : Tree 12 := .split 1 0xb187 3 7 (51948717060130) box27689_11_gram7 box27689_11_gram10
theorem box27689_11_gram6_checked : box27689_11_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram6_run box27689_11_gram6_left_eq box27689_11_gram6_right_eq box27689_11_gram7_checked box27689_11_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
