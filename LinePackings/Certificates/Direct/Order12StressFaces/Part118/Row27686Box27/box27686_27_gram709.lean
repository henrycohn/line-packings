module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram697_right.bind (run row27686Orientation.signs 9 0x632060525273503140313270537143717031))).map Grid.toRows)
private def box27686_27_gram709_run0 : Option (Grid 12) := box27686_27_gram709_run0Rows.map Grid.ofRows
private theorem box27686_27_gram709_run0_eq : (box27686_27_gram697_right.bind (run row27686Orientation.signs 9 0x632060525273503140313270537143717031)) = box27686_27_gram709_run0 := by decide +kernel

private theorem box27686_27_gram709_run : box27686_27_gram697_right.bind (run row27686Orientation.signs 9 0x632060525273503140313270537143717031) = box27686_27_gram709_run0 :=
  box27686_27_gram709_run0_eq

private def box27686_27_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram709_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram709_left : Option (Grid 12) := box27686_27_gram709_leftRows.map Grid.ofRows
private theorem box27686_27_gram709_left_eq : splitChild? row27686Orientation.signs box27686_27_gram709_run0 0 0 1 10 (129705310144092) false = box27686_27_gram709_left := by decide +kernel

private def box27686_27_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram709_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram709_right : Option (Grid 12) := box27686_27_gram709_rightRows.map Grid.ofRows
private theorem box27686_27_gram709_right_eq : splitChild? row27686Orientation.signs box27686_27_gram709_run0 0 0 1 10 (129705310144092) true = box27686_27_gram709_right := by decide +kernel

private def box27686_27_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram709_left.bind (run row27686Orientation.signs 20 0x32102173213032102173213032102173847153712130321084a787a3217387a175a1a471a3712130))).map Grid.toRows)
private def box27686_27_gram710_run0 : Option (Grid 12) := box27686_27_gram710_run0Rows.map Grid.ofRows
private theorem box27686_27_gram710_run0_eq : (box27686_27_gram709_left.bind (run row27686Orientation.signs 20 0x32102173213032102173213032102173847153712130321084a787a3217387a175a1a471a3712130)) = box27686_27_gram710_run0 := by decide +kernel

private theorem box27686_27_gram710_run : box27686_27_gram709_left.bind (run row27686Orientation.signs 20 0x32102173213032102173213032102173847153712130321084a787a3217387a175a1a471a3712130) = box27686_27_gram710_run0 :=
  box27686_27_gram710_run0_eq

private def box27686_27_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram710_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram710_left : Option (Grid 12) := box27686_27_gram710_leftRows.map Grid.ofRows
private theorem box27686_27_gram710_left_eq : splitChild? row27686Orientation.signs box27686_27_gram710_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram710_left := by decide +kernel

private def box27686_27_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram710_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram710_right : Option (Grid 12) := box27686_27_gram710_rightRows.map Grid.ofRows
private theorem box27686_27_gram710_right_eq : splitChild? row27686Orientation.signs box27686_27_gram710_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram710_right := by decide +kernel

private def box27686_27_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram710_left.bind (run row27686Orientation.signs 32 0xa67552732173763232102173635298409610321061a58493527381732173a653635260528471a94098403210527321738073537150314031321087a375a32173a0739143a371537143717031))).map Grid.toRows)
private def box27686_27_gram711_run0 : Option (Grid 12) := box27686_27_gram711_run0Rows.map Grid.ofRows
private theorem box27686_27_gram711_run0_eq : (box27686_27_gram710_left.bind (run row27686Orientation.signs 32 0xa67552732173763232102173635298409610321061a58493527381732173a653635260528471a94098403210527321738073537150314031321087a375a32173a0739143a371537143717031)) = box27686_27_gram711_run0 := by decide +kernel

private def box27686_27_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram711_run0.bind (run row27686Orientation.signs 6 0xa67552732173763232102173))).map Grid.toRows)
private def box27686_27_gram711_run32 : Option (Grid 12) := box27686_27_gram711_run32Rows.map Grid.ofRows
private theorem box27686_27_gram711_run32_eq : (box27686_27_gram711_run0.bind (run row27686Orientation.signs 6 0xa67552732173763232102173)) = box27686_27_gram711_run32 := by decide +kernel

private theorem box27686_27_gram711_run : box27686_27_gram710_left.bind (run row27686Orientation.signs 38 0xa67552732173763232102173635298409610321061a58493527381732173a653635260528471a94098403210527321738073537150314031321087a375a32173a0739143a371537143717031) = box27686_27_gram711_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa67552732173763232102173635298409610321061a58493527381732173a653635260528471a94098403210527321738073537150314031321087a375a32173a0739143a371537143717031 box27686_27_gram711_run0_eq (box27686_27_gram711_run32_eq)

private def box27686_27_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram711_run32 0 0 1 7 (-79060369421840) false).map Grid.toRows)
private def box27686_27_gram711_left : Option (Grid 12) := box27686_27_gram711_leftRows.map Grid.ofRows
private theorem box27686_27_gram711_left_eq : splitChild? row27686Orientation.signs box27686_27_gram711_run32 0 0 1 7 (-79060369421840) false = box27686_27_gram711_left := by decide +kernel

private def box27686_27_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram711_run32 0 0 1 7 (-79060369421840) true).map Grid.toRows)
private def box27686_27_gram711_right : Option (Grid 12) := box27686_27_gram711_rightRows.map Grid.ofRows
private theorem box27686_27_gram711_right_eq : splitChild? row27686Orientation.signs box27686_27_gram711_run32 0 0 1 7 (-79060369421840) true = box27686_27_gram711_right := by decide +kernel

private def box27686_27_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram711_left.bind (run row27686Orientation.signs 26 0x98b696839873635297318621321086b961a587a396a382a3a9839873a273827381732173a65391436352a3716371537143719731))).map Grid.toRows)
private def box27686_27_gram712_run0 : Option (Grid 12) := box27686_27_gram712_run0Rows.map Grid.ofRows
private theorem box27686_27_gram712_run0_eq : (box27686_27_gram711_left.bind (run row27686Orientation.signs 26 0x98b696839873635297318621321086b961a587a396a382a3a9839873a273827381732173a65391436352a3716371537143719731)) = box27686_27_gram712_run0 := by decide +kernel

private theorem box27686_27_gram712_run : box27686_27_gram711_left.bind (run row27686Orientation.signs 26 0x98b696839873635297318621321086b961a587a396a382a3a9839873a273827381732173a65391436352a3716371537143719731) = box27686_27_gram712_run0 :=
  box27686_27_gram712_run0_eq

def box27686_27_gram712 : Tree 12 := .close 26 0x98b696839873635297318621321086b961a587a396a382a3a9839873a273827381732173a65391436352a3716371537143719731
private theorem box27686_27_gram712_checked : box27686_27_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram711_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram712_run (by decide +kernel)

private def box27686_27_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram711_right.bind (run row27686Orientation.signs 32 0x409898b696839873807363528471973140318621321086b961a587a396a382a3a9839873a2738273527381732173a6539143635287a175a1a371637153714371973170313210))).map Grid.toRows)
private def box27686_27_gram713_run0 : Option (Grid 12) := box27686_27_gram713_run0Rows.map Grid.ofRows
private theorem box27686_27_gram713_run0_eq : (box27686_27_gram711_right.bind (run row27686Orientation.signs 32 0x409898b696839873807363528471973140318621321086b961a587a396a382a3a9839873a2738273527381732173a6539143635287a175a1a371637153714371973170313210)) = box27686_27_gram713_run0 := by decide +kernel

private def box27686_27_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram713_run0.bind (run row27686Orientation.signs 3 0x409898b69683))).map Grid.toRows)
private def box27686_27_gram713_run32 : Option (Grid 12) := box27686_27_gram713_run32Rows.map Grid.ofRows
private theorem box27686_27_gram713_run32_eq : (box27686_27_gram713_run0.bind (run row27686Orientation.signs 3 0x409898b69683)) = box27686_27_gram713_run32 := by decide +kernel

private theorem box27686_27_gram713_run : box27686_27_gram711_right.bind (run row27686Orientation.signs 35 0x409898b696839873807363528471973140318621321086b961a587a396a382a3a9839873a2738273527381732173a6539143635287a175a1a371637153714371973170313210) = box27686_27_gram713_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x409898b696839873807363528471973140318621321086b961a587a396a382a3a9839873a2738273527381732173a6539143635287a175a1a371637153714371973170313210 box27686_27_gram713_run0_eq (box27686_27_gram713_run32_eq)

def box27686_27_gram713 : Tree 12 := .close 35 0x409898b696839873807363528471973140318621321086b961a587a396a382a3a9839873a2738273527381732173a6539143635287a175a1a371637153714371973170313210
private theorem box27686_27_gram713_checked : box27686_27_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram711_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram713_run (by decide +kernel)

def box27686_27_gram711 : Tree 12 := .split 38 0xa67552732173763232102173635298409610321061a58493527381732173a653635260528471a94098403210527321738073537150314031321087a375a32173a0739143a371537143717031 1 7 (-79060369421840) box27686_27_gram712 box27686_27_gram713
private theorem box27686_27_gram711_checked : box27686_27_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram710_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram711_run box27686_27_gram711_left_eq box27686_27_gram711_right_eq box27686_27_gram712_checked box27686_27_gram713_checked

private def box27686_27_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram710_right.bind (run row27686Orientation.signs 32 0x91749154549391739753956296b898b696a392a3a693a27352736352637186219840321086b996b861a5a67596a38273527381732173a6536352763287a196a184716371862198409540321061a5a6758493a98382735273817321738073a6536352763287a18471a9409840321090a38493a98352738173217380736352547153714031a9409840321087a375a352732173a07380739143a37143717031))).map Grid.toRows)
private def box27686_27_gram714_run0 : Option (Grid 12) := box27686_27_gram714_run0Rows.map Grid.ofRows
private theorem box27686_27_gram714_run0_eq : (box27686_27_gram710_right.bind (run row27686Orientation.signs 32 0x91749154549391739753956296b898b696a392a3a693a27352736352637186219840321086b996b861a5a67596a38273527381732173a6536352763287a196a184716371862198409540321061a5a6758493a98382735273817321738073a6536352763287a18471a9409840321090a38493a98352738173217380736352547153714031a9409840321087a375a352732173a07380739143a37143717031)) = box27686_27_gram714_run0 := by decide +kernel

private def box27686_27_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram714_run0.bind (run row27686Orientation.signs 32 0x91749154549391739753956296b898b696a392a3a693a27352736352637186219840321086b996b861a5a67596a38273527381732173a6536352763287a196a184716371862198409540321061a5a6758493a98382735273817321738073))).map Grid.toRows)
private def box27686_27_gram714_run32 : Option (Grid 12) := box27686_27_gram714_run32Rows.map Grid.ofRows
private theorem box27686_27_gram714_run32_eq : (box27686_27_gram714_run0.bind (run row27686Orientation.signs 32 0x91749154549391739753956296b898b696a392a3a693a27352736352637186219840321086b996b861a5a67596a38273527381732173a6536352763287a196a184716371862198409540321061a5a6758493a98382735273817321738073)) = box27686_27_gram714_run32 := by decide +kernel

private def box27686_27_gram714_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram714_run32.bind (run row27686Orientation.signs 15 0x91749154549391739753956296b898b696a392a3a693a273527363526371))).map Grid.toRows)
private def box27686_27_gram714_run64 : Option (Grid 12) := box27686_27_gram714_run64Rows.map Grid.ofRows
private theorem box27686_27_gram714_run64_eq : (box27686_27_gram714_run32.bind (run row27686Orientation.signs 15 0x91749154549391739753956296b898b696a392a3a693a273527363526371)) = box27686_27_gram714_run64 := by decide +kernel

private theorem box27686_27_gram714_run : box27686_27_gram710_right.bind (run row27686Orientation.signs 79 0x91749154549391739753956296b898b696a392a3a693a27352736352637186219840321086b996b861a5a67596a38273527381732173a6536352763287a196a184716371862198409540321061a5a6758493a98382735273817321738073a6536352763287a18471a9409840321090a38493a98352738173217380736352547153714031a9409840321087a375a352732173a07380739143a37143717031) = box27686_27_gram714_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x91749154549391739753956296b898b696a392a3a693a27352736352637186219840321086b996b861a5a67596a38273527381732173a6536352763287a196a184716371862198409540321061a5a6758493a98382735273817321738073a6536352763287a18471a9409840321090a38493a98352738173217380736352547153714031a9409840321087a375a352732173a07380739143a37143717031 box27686_27_gram714_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x91749154549391739753956296b898b696a392a3a693a27352736352637186219840321086b996b861a5a67596a38273527381732173a6536352763287a196a184716371862198409540321061a5a6758493a98382735273817321738073 box27686_27_gram714_run32_eq (box27686_27_gram714_run64_eq))

def box27686_27_gram714 : Tree 12 := .close 79 0x91749154549391739753956296b898b696a392a3a693a27352736352637186219840321086b996b861a5a67596a38273527381732173a6536352763287a196a184716371862198409540321061a5a6758493a98382735273817321738073a6536352763287a18471a9409840321090a38493a98352738173217380736352547153714031a9409840321087a375a352732173a07380739143a37143717031
private theorem box27686_27_gram714_checked : box27686_27_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram710_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram714_run (by decide +kernel)

def box27686_27_gram710 : Tree 12 := .split 20 0x32102173213032102173213032102173847153712130321084a787a3217387a175a1a471a3712130 3 7 (-8911222923936) box27686_27_gram711 box27686_27_gram714
private theorem box27686_27_gram710_checked : box27686_27_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram709_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram710_run box27686_27_gram710_left_eq box27686_27_gram710_right_eq box27686_27_gram711_checked box27686_27_gram714_checked

private def box27686_27_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram709_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_27_gram715_run0 : Option (Grid 12) := box27686_27_gram715_run0Rows.map Grid.ofRows
private theorem box27686_27_gram715_run0_eq : (box27686_27_gram709_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_27_gram715_run0 := by decide +kernel

private theorem box27686_27_gram715_run : box27686_27_gram709_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_27_gram715_run0 :=
  box27686_27_gram715_run0_eq

private def box27686_27_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram715_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram715_left : Option (Grid 12) := box27686_27_gram715_leftRows.map Grid.ofRows
private theorem box27686_27_gram715_left_eq : splitChild? row27686Orientation.signs box27686_27_gram715_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram715_left := by decide +kernel

private def box27686_27_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram715_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram715_right : Option (Grid 12) := box27686_27_gram715_rightRows.map Grid.ofRows
private theorem box27686_27_gram715_right_eq : splitChild? row27686Orientation.signs box27686_27_gram715_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram715_right := by decide +kernel

private def box27686_27_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram715_left.bind (run row27686Orientation.signs 32 0xa6752173765376323210527321736352321052732173a9409840321090a3849321739840321084932173a9409840321090a384932173a940984084719610321061a58493817321738073a6536352605287a19840321090a38493527381732173807387a132108471537150314031a9402130321087a375a32173a07350739143a371537143717031))).map Grid.toRows)
private def box27686_27_gram716_run0 : Option (Grid 12) := box27686_27_gram716_run0Rows.map Grid.ofRows
private theorem box27686_27_gram716_run0_eq : (box27686_27_gram715_left.bind (run row27686Orientation.signs 32 0xa6752173765376323210527321736352321052732173a9409840321090a3849321739840321084932173a9409840321090a384932173a940984084719610321061a58493817321738073a6536352605287a19840321090a38493527381732173807387a132108471537150314031a9402130321087a375a32173a07350739143a371537143717031)) = box27686_27_gram716_run0 := by decide +kernel

private def box27686_27_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram716_run0.bind (run row27686Orientation.signs 32 0xa6752173765376323210527321736352321052732173a9409840321090a3849321739840321084932173a9409840321090a384932173a940984084719610321061a5849381732173))).map Grid.toRows)
private def box27686_27_gram716_run32 : Option (Grid 12) := box27686_27_gram716_run32Rows.map Grid.ofRows
private theorem box27686_27_gram716_run32_eq : (box27686_27_gram716_run0.bind (run row27686Orientation.signs 32 0xa6752173765376323210527321736352321052732173a9409840321090a3849321739840321084932173a9409840321090a384932173a940984084719610321061a5849381732173)) = box27686_27_gram716_run32 := by decide +kernel

private def box27686_27_gram716_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram716_run32.bind (run row27686Orientation.signs 4 0xa675217376537632))).map Grid.toRows)
private def box27686_27_gram716_run64 : Option (Grid 12) := box27686_27_gram716_run64Rows.map Grid.ofRows
private theorem box27686_27_gram716_run64_eq : (box27686_27_gram716_run32.bind (run row27686Orientation.signs 4 0xa675217376537632)) = box27686_27_gram716_run64 := by decide +kernel

private theorem box27686_27_gram716_run : box27686_27_gram715_left.bind (run row27686Orientation.signs 68 0xa6752173765376323210527321736352321052732173a9409840321090a3849321739840321084932173a9409840321090a384932173a940984084719610321061a58493817321738073a6536352605287a19840321090a38493527381732173807387a132108471537150314031a9402130321087a375a32173a07350739143a371537143717031) = box27686_27_gram716_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa6752173765376323210527321736352321052732173a9409840321090a3849321739840321084932173a9409840321090a384932173a940984084719610321061a58493817321738073a6536352605287a19840321090a38493527381732173807387a132108471537150314031a9402130321087a375a32173a07350739143a371537143717031 box27686_27_gram716_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa6752173765376323210527321736352321052732173a9409840321090a3849321739840321084932173a9409840321090a384932173a940984084719610321061a5849381732173 box27686_27_gram716_run32_eq (box27686_27_gram716_run64_eq))

private def box27686_27_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram716_run64 0 0 1 7 (-79060369421840) false).map Grid.toRows)
private def box27686_27_gram716_left : Option (Grid 12) := box27686_27_gram716_leftRows.map Grid.ofRows
private theorem box27686_27_gram716_left_eq : splitChild? row27686Orientation.signs box27686_27_gram716_run64 0 0 1 7 (-79060369421840) false = box27686_27_gram716_left := by decide +kernel

private def box27686_27_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram716_run64 0 0 1 7 (-79060369421840) true).map Grid.toRows)
private def box27686_27_gram716_right : Option (Grid 12) := box27686_27_gram716_rightRows.map Grid.ofRows
private theorem box27686_27_gram716_right_eq : splitChild? row27686Orientation.signs box27686_27_gram716_run64 0 0 1 7 (-79060369421840) true = box27686_27_gram716_right := by decide +kernel

private def box27686_27_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram716_left.bind (run row27686Orientation.signs 32 0x90656094957490a35073a95397536072956264a17691967164715031762197409540914096b898b664a561a575a392a390a3a69398739673a27352732173635276325471537197419731403186217621a94091409610321086b961a587a396a375a390a38273527381732173a073a65391436072635275a1a471a37163715371437170313210))).map Grid.toRows)
private def box27686_27_gram717_run0 : Option (Grid 12) := box27686_27_gram717_run0Rows.map Grid.ofRows
private theorem box27686_27_gram717_run0_eq : (box27686_27_gram716_left.bind (run row27686Orientation.signs 32 0x90656094957490a35073a95397536072956264a17691967164715031762197409540914096b898b664a561a575a392a390a3a69398739673a27352732173635276325471537197419731403186217621a94091409610321086b961a587a396a375a390a38273527381732173a073a65391436072635275a1a471a37163715371437170313210)) = box27686_27_gram717_run0 := by decide +kernel

private def box27686_27_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram717_run0.bind (run row27686Orientation.signs 32 0x90656094957490a35073a95397536072956264a17691967164715031762197409540914096b898b664a561a575a392a390a3a69398739673a273527321736352763254715371))).map Grid.toRows)
private def box27686_27_gram717_run32 : Option (Grid 12) := box27686_27_gram717_run32Rows.map Grid.ofRows
private theorem box27686_27_gram717_run32_eq : (box27686_27_gram717_run0.bind (run row27686Orientation.signs 32 0x90656094957490a35073a95397536072956264a17691967164715031762197409540914096b898b664a561a575a392a390a3a69398739673a273527321736352763254715371)) = box27686_27_gram717_run32 := by decide +kernel

private def box27686_27_gram717_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram717_run32.bind (run row27686Orientation.signs 3 0x906560949574))).map Grid.toRows)
private def box27686_27_gram717_run64 : Option (Grid 12) := box27686_27_gram717_run64Rows.map Grid.ofRows
private theorem box27686_27_gram717_run64_eq : (box27686_27_gram717_run32.bind (run row27686Orientation.signs 3 0x906560949574)) = box27686_27_gram717_run64 := by decide +kernel

private theorem box27686_27_gram717_run : box27686_27_gram716_left.bind (run row27686Orientation.signs 67 0x90656094957490a35073a95397536072956264a17691967164715031762197409540914096b898b664a561a575a392a390a3a69398739673a27352732173635276325471537197419731403186217621a94091409610321086b961a587a396a375a390a38273527381732173a073a65391436072635275a1a471a37163715371437170313210) = box27686_27_gram717_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x90656094957490a35073a95397536072956264a17691967164715031762197409540914096b898b664a561a575a392a390a3a69398739673a27352732173635276325471537197419731403186217621a94091409610321086b961a587a396a375a390a38273527381732173a073a65391436072635275a1a471a37163715371437170313210 box27686_27_gram717_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x90656094957490a35073a95397536072956264a17691967164715031762197409540914096b898b664a561a575a392a390a3a69398739673a273527321736352763254715371 box27686_27_gram717_run32_eq (box27686_27_gram717_run64_eq))

def box27686_27_gram717 : Tree 12 := .close 67 0x90656094957490a35073a95397536072956264a17691967164715031762197409540914096b898b664a561a575a392a390a3a69398739673a27352732173635276325471537197419731403186217621a94091409610321086b961a587a396a375a390a38273527381732173a073a65391436072635275a1a471a37163715371437170313210
private theorem box27686_27_gram717_checked : box27686_27_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram716_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram717_run (by decide +kernel)

private def box27686_27_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram716_right.bind (run row27686Orientation.signs 32 0x75323210529696a592a3a693a27352732173954395629652635296715471974197317621a940321061a5957497a375a392a390a3a27352732173a073a6539543914375a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_27_gram718_run0 : Option (Grid 12) := box27686_27_gram718_run0Rows.map Grid.ofRows
private theorem box27686_27_gram718_run0_eq : (box27686_27_gram716_right.bind (run row27686Orientation.signs 32 0x75323210529696a592a3a693a27352732173954395629652635296715471974197317621a940321061a5957497a375a392a390a3a27352732173a073a6539543914375a1a4715471a371537143717031)) = box27686_27_gram718_run0 := by decide +kernel

private def box27686_27_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram718_run0.bind (run row27686Orientation.signs 8 0x75323210529696a592a3a693a2735273))).map Grid.toRows)
private def box27686_27_gram718_run32 : Option (Grid 12) := box27686_27_gram718_run32Rows.map Grid.ofRows
private theorem box27686_27_gram718_run32_eq : (box27686_27_gram718_run0.bind (run row27686Orientation.signs 8 0x75323210529696a592a3a693a2735273)) = box27686_27_gram718_run32 := by decide +kernel

private theorem box27686_27_gram718_run : box27686_27_gram716_right.bind (run row27686Orientation.signs 40 0x75323210529696a592a3a693a27352732173954395629652635296715471974197317621a940321061a5957497a375a392a390a3a27352732173a073a6539543914375a1a4715471a371537143717031) = box27686_27_gram718_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x75323210529696a592a3a693a27352732173954395629652635296715471974197317621a940321061a5957497a375a392a390a3a27352732173a073a6539543914375a1a4715471a371537143717031 box27686_27_gram718_run0_eq (box27686_27_gram718_run32_eq)

def box27686_27_gram718 : Tree 12 := .close 40 0x75323210529696a592a3a693a27352732173954395629652635296715471974197317621a940321061a5957497a375a392a390a3a27352732173a073a6539543914375a1a4715471a371537143717031
private theorem box27686_27_gram718_checked : box27686_27_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram716_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram718_run (by decide +kernel)

def box27686_27_gram716 : Tree 12 := .split 68 0xa6752173765376323210527321736352321052732173a9409840321090a3849321739840321084932173a9409840321090a384932173a940984084719610321061a58493817321738073a6536352605287a19840321090a38493527381732173807387a132108471537150314031a9402130321087a375a32173a07350739143a371537143717031 1 7 (-79060369421840) box27686_27_gram717 box27686_27_gram718
private theorem box27686_27_gram716_checked : box27686_27_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram715_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram716_run box27686_27_gram716_left_eq box27686_27_gram716_right_eq box27686_27_gram717_checked box27686_27_gram718_checked

private def box27686_27_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram715_right.bind (run row27686Orientation.signs 4 0x5273217332102173))).map Grid.toRows)
private def box27686_27_gram719_run0 : Option (Grid 12) := box27686_27_gram719_run0Rows.map Grid.ofRows
private theorem box27686_27_gram719_run0_eq : (box27686_27_gram715_right.bind (run row27686Orientation.signs 4 0x5273217332102173)) = box27686_27_gram719_run0 := by decide +kernel

private theorem box27686_27_gram719_run : box27686_27_gram715_right.bind (run row27686Orientation.signs 4 0x5273217332102173) = box27686_27_gram719_run0 :=
  box27686_27_gram719_run0_eq

private def box27686_27_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram719_run0 0 0 1 7 (-79060369421840) false).map Grid.toRows)
private def box27686_27_gram719_left : Option (Grid 12) := box27686_27_gram719_leftRows.map Grid.ofRows
private theorem box27686_27_gram719_left_eq : splitChild? row27686Orientation.signs box27686_27_gram719_run0 0 0 1 7 (-79060369421840) false = box27686_27_gram719_left := by decide +kernel

private def box27686_27_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram719_run0 0 0 1 7 (-79060369421840) true).map Grid.toRows)
private def box27686_27_gram719_right : Option (Grid 12) := box27686_27_gram719_rightRows.map Grid.ofRows
private theorem box27686_27_gram719_right_eq : splitChild? row27686Orientation.signs box27686_27_gram719_run0 0 0 1 7 (-79060369421840) true = box27686_27_gram719_right := by decide +kernel

private def box27686_27_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram719_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a27395626352967195717621a94097409140321061a592a390a352732173a07353717051974150314031a6213270a94061a575a3a2732173a0735073a65376539143635275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_27_gram720_run0 : Option (Grid 12) := box27686_27_gram720_run0Rows.map Grid.ofRows
private theorem box27686_27_gram720_run0_eq : (box27686_27_gram719_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a27395626352967195717621a94097409140321061a592a390a352732173a07353717051974150314031a6213270a94061a575a3a2732173a0735073a65376539143635275a1a471a3715371437170313210)) = box27686_27_gram720_run0 := by decide +kernel

private def box27686_27_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram720_run0.bind (run row27686Orientation.signs 13 0x529696a592a3a693a27395626352967195717621a94097409140))).map Grid.toRows)
private def box27686_27_gram720_run32 : Option (Grid 12) := box27686_27_gram720_run32Rows.map Grid.ofRows
private theorem box27686_27_gram720_run32_eq : (box27686_27_gram720_run0.bind (run row27686Orientation.signs 13 0x529696a592a3a693a27395626352967195717621a94097409140)) = box27686_27_gram720_run32 := by decide +kernel

private theorem box27686_27_gram720_run : box27686_27_gram719_left.bind (run row27686Orientation.signs 45 0x529696a592a3a693a27395626352967195717621a94097409140321061a592a390a352732173a07353717051974150314031a6213270a94061a575a3a2732173a0735073a65376539143635275a1a471a3715371437170313210) = box27686_27_gram720_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x529696a592a3a693a27395626352967195717621a94097409140321061a592a390a352732173a07353717051974150314031a6213270a94061a575a3a2732173a0735073a65376539143635275a1a471a3715371437170313210 box27686_27_gram720_run0_eq (box27686_27_gram720_run32_eq)

def box27686_27_gram720 : Tree 12 := .close 45 0x529696a592a3a693a27395626352967195717621a94097409140321061a592a390a352732173a07353717051974150314031a6213270a94061a575a3a2732173a0735073a65376539143635275a1a471a3715371437170313210
private theorem box27686_27_gram720_checked : box27686_27_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram719_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram720_run (by decide +kernel)

private def box27686_27_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram719_right.bind (run row27686Orientation.signs 32 0x529696a5957475a392a3a693954363525471637153719731a9409610321061a5a67590a3a27352732173a6534031a940321075a32173a073914363526052a471a3715371437170313210))).map Grid.toRows)
private def box27686_27_gram721_run0 : Option (Grid 12) := box27686_27_gram721_run0Rows.map Grid.ofRows
private theorem box27686_27_gram721_run0_eq : (box27686_27_gram719_right.bind (run row27686Orientation.signs 32 0x529696a5957475a392a3a693954363525471637153719731a9409610321061a5a67590a3a27352732173a6534031a940321075a32173a073914363526052a471a3715371437170313210)) = box27686_27_gram721_run0 := by decide +kernel

private def box27686_27_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram721_run0.bind (run row27686Orientation.signs 5 0x529696a5957475a392a3))).map Grid.toRows)
private def box27686_27_gram721_run32 : Option (Grid 12) := box27686_27_gram721_run32Rows.map Grid.ofRows
private theorem box27686_27_gram721_run32_eq : (box27686_27_gram721_run0.bind (run row27686Orientation.signs 5 0x529696a5957475a392a3)) = box27686_27_gram721_run32 := by decide +kernel

private theorem box27686_27_gram721_run : box27686_27_gram719_right.bind (run row27686Orientation.signs 37 0x529696a5957475a392a3a693954363525471637153719731a9409610321061a5a67590a3a27352732173a6534031a940321075a32173a073914363526052a471a3715371437170313210) = box27686_27_gram721_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x529696a5957475a392a3a693954363525471637153719731a9409610321061a5a67590a3a27352732173a6534031a940321075a32173a073914363526052a471a3715371437170313210 box27686_27_gram721_run0_eq (box27686_27_gram721_run32_eq)

def box27686_27_gram721 : Tree 12 := .close 37 0x529696a5957475a392a3a693954363525471637153719731a9409610321061a5a67590a3a27352732173a6534031a940321075a32173a073914363526052a471a3715371437170313210
private theorem box27686_27_gram721_checked : box27686_27_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram719_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram721_run (by decide +kernel)

def box27686_27_gram719 : Tree 12 := .split 4 0x5273217332102173 1 7 (-79060369421840) box27686_27_gram720 box27686_27_gram721
private theorem box27686_27_gram719_checked : box27686_27_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram715_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram719_run box27686_27_gram719_left_eq box27686_27_gram719_right_eq box27686_27_gram720_checked box27686_27_gram721_checked

def box27686_27_gram715 : Tree 12 := .split 2 0x75a1a471 3 7 (-8911222923936) box27686_27_gram716 box27686_27_gram719
private theorem box27686_27_gram715_checked : box27686_27_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram715_run box27686_27_gram715_left_eq box27686_27_gram715_right_eq box27686_27_gram716_checked box27686_27_gram719_checked

def box27686_27_gram709 : Tree 12 := .split 9 0x632060525273503140313270537143717031 1 10 (129705310144092) box27686_27_gram710 box27686_27_gram715
theorem box27686_27_gram709_checked : box27686_27_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram697_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram709_run box27686_27_gram709_left_eq box27686_27_gram709_right_eq box27686_27_gram710_checked box27686_27_gram715_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
