module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

/-! # Gram checks for row 27689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram5_right.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27689_12_gram17_run0 : Option (Grid 12) := box27689_12_gram17_run0Rows.map Grid.ofRows
private theorem box27689_12_gram17_run0_eq : (box27689_12_gram5_right.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_12_gram17_run0 := by decide +kernel

private theorem box27689_12_gram17_run : box27689_12_gram5_right.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_12_gram17_run0 :=
  box27689_12_gram17_run0_eq

private def box27689_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram17_run0 0 0 1 7 (-92997719735622) false).map Grid.toRows)
private def box27689_12_gram17_left : Option (Grid 12) := box27689_12_gram17_leftRows.map Grid.ofRows
private theorem box27689_12_gram17_left_eq : splitChild? row27689Orientation.signs box27689_12_gram17_run0 0 0 1 7 (-92997719735622) false = box27689_12_gram17_left := by decide +kernel

private def box27689_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram17_run0 0 0 1 7 (-92997719735622) true).map Grid.toRows)
private def box27689_12_gram17_right : Option (Grid 12) := box27689_12_gram17_rightRows.map Grid.ofRows
private theorem box27689_12_gram17_right_eq : splitChild? row27689Orientation.signs box27689_12_gram17_run0 0 0 1 7 (-92997719735622) true = box27689_12_gram17_right := by decide +kernel

private def box27689_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram17_left.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b19385739173817380738053914354715371735143517031403185a743a7b387a387a475a375817575a35471537173514351a051805170515431503185a7a387b1876187a375a17597b475a385735073547153714371735170517531))).map Grid.toRows)
private def box27689_12_gram18_run0 : Option (Grid 12) := box27689_12_gram18_run0Rows.map Grid.ofRows
private theorem box27689_12_gram18_run0_eq : (box27689_12_gram17_left.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b19385739173817380738053914354715371735143517031403185a743a7b387a387a475a375817575a35471537173514351a051805170515431503185a7a387b1876187a375a17597b475a385735073547153714371735170517531)) = box27689_12_gram18_run0 := by decide +kernel

private def box27689_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram18_run0.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b19385739173817380738053914354715371735143517031403185a7))).map Grid.toRows)
private def box27689_12_gram18_run32 : Option (Grid 12) := box27689_12_gram18_run32Rows.map Grid.ofRows
private theorem box27689_12_gram18_run32_eq : (box27689_12_gram18_run0.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b19385739173817380738053914354715371735143517031403185a7)) = box27689_12_gram18_run32 := by decide +kernel

private def box27689_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram18_run32.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a45371538053))).map Grid.toRows)
private def box27689_12_gram18_run64 : Option (Grid 12) := box27689_12_gram18_run64Rows.map Grid.ofRows
private theorem box27689_12_gram18_run64_eq : (box27689_12_gram18_run32.bind (run row27689Orientation.signs 32 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a45371538053)) = box27689_12_gram18_run64 := by decide +kernel

private def box27689_12_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram18_run64.bind (run row27689Orientation.signs 5 0x7541543143b9b3a8b397))).map Grid.toRows)
private def box27689_12_gram18_run96 : Option (Grid 12) := box27689_12_gram18_run96Rows.map Grid.ofRows
private theorem box27689_12_gram18_run96_eq : (box27689_12_gram18_run64.bind (run row27689Orientation.signs 5 0x7541543143b9b3a8b397)) = box27689_12_gram18_run96 := by decide +kernel

private theorem box27689_12_gram18_run : box27689_12_gram17_left.bind (run row27689Orientation.signs 101 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b19385739173817380738053914354715371735143517031403185a743a7b387a387a475a375817575a35471537173514351a051805170515431503185a7a387b1876187a375a17597b475a385735073547153714371735170517531) = box27689_12_gram18_run96 :=
  run_from_eq row27689Orientation.signs 32 69 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b19385739173817380738053914354715371735143517031403185a743a7b387a387a475a375817575a35471537173514351a051805170515431503185a7a387b1876187a375a17597b475a385735073547153714371735170517531 box27689_12_gram18_run0_eq (run_from_eq row27689Orientation.signs 32 37 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b19385739173817380738053914354715371735143517031403185a7 box27689_12_gram18_run32_eq (run_from_eq row27689Orientation.signs 32 5 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a45371538053 box27689_12_gram18_run64_eq (box27689_12_gram18_run96_eq)))

def box27689_12_gram18 : Tree 12 := .close 101 0x7541543143b9b3a8b397b475a375ba84b58475a3ba9385735471537173515431b490a9409740a9b885a743a7b097a387b586a4758475a37575a3b083908398738573a073a4537153805386b1547153717351703140319840974085a743a7b387a38761858675a4758475a37575a3b19385739173817380738053914354715371735143517031403185a743a7b387a387a475a375817575a35471537173514351a051805170515431503185a7a387b1876187a375a17597b475a385735073547153714371735170517531
private theorem box27689_12_gram18_checked : box27689_12_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram18_run (by decide +kernel)

private def box27689_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram17_right.bind (run row27689Orientation.signs 1 0x8671))).map Grid.toRows)
private def box27689_12_gram19_run0 : Option (Grid 12) := box27689_12_gram19_run0Rows.map Grid.ofRows
private theorem box27689_12_gram19_run0_eq : (box27689_12_gram17_right.bind (run row27689Orientation.signs 1 0x8671)) = box27689_12_gram19_run0 := by decide +kernel

private theorem box27689_12_gram19_run : box27689_12_gram17_right.bind (run row27689Orientation.signs 1 0x8671) = box27689_12_gram19_run0 :=
  box27689_12_gram19_run0_eq

private def box27689_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram19_run0 0 0 3 7 (64015979835056) false).map Grid.toRows)
private def box27689_12_gram19_left : Option (Grid 12) := box27689_12_gram19_leftRows.map Grid.ofRows
private theorem box27689_12_gram19_left_eq : splitChild? row27689Orientation.signs box27689_12_gram19_run0 0 0 3 7 (64015979835056) false = box27689_12_gram19_left := by decide +kernel

private def box27689_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram19_run0 0 0 3 7 (64015979835056) true).map Grid.toRows)
private def box27689_12_gram19_right : Option (Grid 12) := box27689_12_gram19_rightRows.map Grid.ofRows
private theorem box27689_12_gram19_right_eq : splitChild? row27689Orientation.signs box27689_12_gram19_run0 0 0 3 7 (64015979835056) true = box27689_12_gram19_right := by decide +kernel

private def box27689_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram19_left.bind (run row27689Orientation.signs 8 0x75a343a7a453547197b443a7b387a387))).map Grid.toRows)
private def box27689_12_gram20_run0 : Option (Grid 12) := box27689_12_gram20_run0Rows.map Grid.ofRows
private theorem box27689_12_gram20_run0_eq : (box27689_12_gram19_left.bind (run row27689Orientation.signs 8 0x75a343a7a453547197b443a7b387a387)) = box27689_12_gram20_run0 := by decide +kernel

private theorem box27689_12_gram20_run : box27689_12_gram19_left.bind (run row27689Orientation.signs 8 0x75a343a7a453547197b443a7b387a387) = box27689_12_gram20_run0 :=
  box27689_12_gram20_run0_eq

private def box27689_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram20_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27689_12_gram20_left : Option (Grid 12) := box27689_12_gram20_leftRows.map Grid.ofRows
private theorem box27689_12_gram20_left_eq : splitChild? row27689Orientation.signs box27689_12_gram20_run0 0 0 1 7 (-81929460027095) false = box27689_12_gram20_left := by decide +kernel

private def box27689_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram20_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27689_12_gram20_right : Option (Grid 12) := box27689_12_gram20_rightRows.map Grid.ofRows
private theorem box27689_12_gram20_right_eq : splitChild? row27689Orientation.signs box27689_12_gram20_run0 0 0 1 7 (-81929460027095) true = box27689_12_gram20_right := by decide +kernel

private def box27689_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram20_left.bind (run row27689Orientation.signs 32 0x40319840974043a76185b193a4539143904396718571547153717051543150314031974043a76185618475a376818571a471847153714031b187a187648575a38573a173817380735073914386715471537143717031))).map Grid.toRows)
private def box27689_12_gram21_run0 : Option (Grid 12) := box27689_12_gram21_run0Rows.map Grid.ofRows
private theorem box27689_12_gram21_run0_eq : (box27689_12_gram20_left.bind (run row27689Orientation.signs 32 0x40319840974043a76185b193a4539143904396718571547153717051543150314031974043a76185618475a376818571a471847153714031b187a187648575a38573a173817380735073914386715471537143717031)) = box27689_12_gram21_run0 := by decide +kernel

private def box27689_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram21_run0.bind (run row27689Orientation.signs 11 0x40319840974043a76185b193a4539143904396718571))).map Grid.toRows)
private def box27689_12_gram21_run32 : Option (Grid 12) := box27689_12_gram21_run32Rows.map Grid.ofRows
private theorem box27689_12_gram21_run32_eq : (box27689_12_gram21_run0.bind (run row27689Orientation.signs 11 0x40319840974043a76185b193a4539143904396718571)) = box27689_12_gram21_run32 := by decide +kernel

private theorem box27689_12_gram21_run : box27689_12_gram20_left.bind (run row27689Orientation.signs 43 0x40319840974043a76185b193a4539143904396718571547153717051543150314031974043a76185618475a376818571a471847153714031b187a187648575a38573a173817380735073914386715471537143717031) = box27689_12_gram21_run32 :=
  run_from_eq row27689Orientation.signs 32 11 0x40319840974043a76185b193a4539143904396718571547153717051543150314031974043a76185618475a376818571a471847153714031b187a187648575a38573a173817380735073914386715471537143717031 box27689_12_gram21_run0_eq (box27689_12_gram21_run32_eq)

private def box27689_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram21_run32 0 0 3 7 (58455419446841) false).map Grid.toRows)
private def box27689_12_gram21_left : Option (Grid 12) := box27689_12_gram21_leftRows.map Grid.ofRows
private theorem box27689_12_gram21_left_eq : splitChild? row27689Orientation.signs box27689_12_gram21_run32 0 0 3 7 (58455419446841) false = box27689_12_gram21_left := by decide +kernel

private def box27689_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram21_run32 0 0 3 7 (58455419446841) true).map Grid.toRows)
private def box27689_12_gram21_right : Option (Grid 12) := box27689_12_gram21_rightRows.map Grid.ofRows
private theorem box27689_12_gram21_right_eq : splitChild? row27689Orientation.signs box27689_12_gram21_run32 0 0 3 7 (58455419446841) true = box27689_12_gram21_right := by decide +kernel

private def box27689_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram21_left.bind (run row27689Orientation.signs 8 0x52b6b573b27352733270b397b3877031))).map Grid.toRows)
private def box27689_12_gram22_run0 : Option (Grid 12) := box27689_12_gram22_run0Rows.map Grid.ofRows
private theorem box27689_12_gram22_run0_eq : (box27689_12_gram21_left.bind (run row27689Orientation.signs 8 0x52b6b573b27352733270b397b3877031)) = box27689_12_gram22_run0 := by decide +kernel

private theorem box27689_12_gram22_run : box27689_12_gram21_left.bind (run row27689Orientation.signs 8 0x52b6b573b27352733270b397b3877031) = box27689_12_gram22_run0 :=
  box27689_12_gram22_run0_eq

def box27689_12_gram22 : Tree 12 := .close 8 0x52b6b573b27352733270b397b3877031
private theorem box27689_12_gram22_checked : box27689_12_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram22_run (by decide +kernel)

private def box27689_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram21_right.bind (run row27689Orientation.signs 32 0xb57675a3b57376537632b7815371327063b9b3979675b17475a39543547153717051543150317621b490974095b743a7b387a387618575a3b08390839873b573857381732173807386b153713271753170313270))).map Grid.toRows)
private def box27689_12_gram23_run0 : Option (Grid 12) := box27689_12_gram23_run0Rows.map Grid.ofRows
private theorem box27689_12_gram23_run0_eq : (box27689_12_gram21_right.bind (run row27689Orientation.signs 32 0xb57675a3b57376537632b7815371327063b9b3979675b17475a39543547153717051543150317621b490974095b743a7b387a387618575a3b08390839873b573857381732173807386b153713271753170313270)) = box27689_12_gram23_run0 := by decide +kernel

private def box27689_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram23_run0.bind (run row27689Orientation.signs 10 0xb57675a3b57376537632b7815371327063b9b397))).map Grid.toRows)
private def box27689_12_gram23_run32 : Option (Grid 12) := box27689_12_gram23_run32Rows.map Grid.ofRows
private theorem box27689_12_gram23_run32_eq : (box27689_12_gram23_run0.bind (run row27689Orientation.signs 10 0xb57675a3b57376537632b7815371327063b9b397)) = box27689_12_gram23_run32 := by decide +kernel

private theorem box27689_12_gram23_run : box27689_12_gram21_right.bind (run row27689Orientation.signs 42 0xb57675a3b57376537632b7815371327063b9b3979675b17475a39543547153717051543150317621b490974095b743a7b387a387618575a3b08390839873b573857381732173807386b153713271753170313270) = box27689_12_gram23_run32 :=
  run_from_eq row27689Orientation.signs 32 10 0xb57675a3b57376537632b7815371327063b9b3979675b17475a39543547153717051543150317621b490974095b743a7b387a387618575a3b08390839873b573857381732173807386b153713271753170313270 box27689_12_gram23_run0_eq (box27689_12_gram23_run32_eq)

def box27689_12_gram23 : Tree 12 := .close 42 0xb57675a3b57376537632b7815371327063b9b3979675b17475a39543547153717051543150317621b490974095b743a7b387a387618575a3b08390839873b573857381732173807386b153713271753170313270
private theorem box27689_12_gram23_checked : box27689_12_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram23_run (by decide +kernel)

def box27689_12_gram21 : Tree 12 := .split 43 0x40319840974043a76185b193a4539143904396718571547153717051543150314031974043a76185618475a376818571a471847153714031b187a187648575a38573a173817380735073914386715471537143717031 3 7 (58455419446841) box27689_12_gram22 box27689_12_gram23
private theorem box27689_12_gram21_checked : box27689_12_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram21_run box27689_12_gram21_left_eq box27689_12_gram21_right_eq box27689_12_gram22_checked box27689_12_gram23_checked

private def box27689_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram20_right.bind (run row27689Orientation.signs 10 0x84a7a4714031b187a18775a3a173537143717031))).map Grid.toRows)
private def box27689_12_gram24_run0 : Option (Grid 12) := box27689_12_gram24_run0Rows.map Grid.ofRows
private theorem box27689_12_gram24_run0_eq : (box27689_12_gram20_right.bind (run row27689Orientation.signs 10 0x84a7a4714031b187a18775a3a173537143717031)) = box27689_12_gram24_run0 := by decide +kernel

private theorem box27689_12_gram24_run : box27689_12_gram20_right.bind (run row27689Orientation.signs 10 0x84a7a4714031b187a18775a3a173537143717031) = box27689_12_gram24_run0 :=
  box27689_12_gram24_run0_eq

private def box27689_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram24_run0 0 0 3 7 (58455419446841) false).map Grid.toRows)
private def box27689_12_gram24_left : Option (Grid 12) := box27689_12_gram24_leftRows.map Grid.ofRows
private theorem box27689_12_gram24_left_eq : splitChild? row27689Orientation.signs box27689_12_gram24_run0 0 0 3 7 (58455419446841) false = box27689_12_gram24_left := by decide +kernel

private def box27689_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram24_run0 0 0 3 7 (58455419446841) true).map Grid.toRows)
private def box27689_12_gram24_right : Option (Grid 12) := box27689_12_gram24_rightRows.map Grid.ofRows
private theorem box27689_12_gram24_right_eq : splitChild? row27689Orientation.signs box27689_12_gram24_run0 0 0 3 7 (58455419446841) true = box27689_12_gram24_right := by decide +kernel

private def box27689_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram24_left.bind (run row27689Orientation.signs 32 0x52b6b576b27352737632b571537163b9b3979675b394b17475a3967195717621b4909740618586b4b083617321739143904363526481867153714031b490327043a7b387a3876485b083857352738173807390436372437170313270))).map Grid.toRows)
private def box27689_12_gram25_run0 : Option (Grid 12) := box27689_12_gram25_run0Rows.map Grid.ofRows
private theorem box27689_12_gram25_run0_eq : (box27689_12_gram24_left.bind (run row27689Orientation.signs 32 0x52b6b576b27352737632b571537163b9b3979675b394b17475a3967195717621b4909740618586b4b083617321739143904363526481867153714031b490327043a7b387a3876485b083857352738173807390436372437170313270)) = box27689_12_gram25_run0 := by decide +kernel

private def box27689_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram25_run0.bind (run row27689Orientation.signs 14 0x52b6b576b27352737632b571537163b9b3979675b394b17475a39671))).map Grid.toRows)
private def box27689_12_gram25_run32 : Option (Grid 12) := box27689_12_gram25_run32Rows.map Grid.ofRows
private theorem box27689_12_gram25_run32_eq : (box27689_12_gram25_run0.bind (run row27689Orientation.signs 14 0x52b6b576b27352737632b571537163b9b3979675b394b17475a39671)) = box27689_12_gram25_run32 := by decide +kernel

private theorem box27689_12_gram25_run : box27689_12_gram24_left.bind (run row27689Orientation.signs 46 0x52b6b576b27352737632b571537163b9b3979675b394b17475a3967195717621b4909740618586b4b083617321739143904363526481867153714031b490327043a7b387a3876485b083857352738173807390436372437170313270) = box27689_12_gram25_run32 :=
  run_from_eq row27689Orientation.signs 32 14 0x52b6b576b27352737632b571537163b9b3979675b394b17475a3967195717621b4909740618586b4b083617321739143904363526481867153714031b490327043a7b387a3876485b083857352738173807390436372437170313270 box27689_12_gram25_run0_eq (box27689_12_gram25_run32_eq)

def box27689_12_gram25 : Tree 12 := .close 46 0x52b6b576b27352737632b571537163b9b3979675b394b17475a3967195717621b4909740618586b4b083617321739143904363526481867153714031b490327043a7b387a3876485b083857352738173807390436372437170313270
private theorem box27689_12_gram25_checked : box27689_12_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram25_run (by decide +kernel)

private def box27689_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram24_right.bind (run row27689Orientation.signs 32 0x613063b960b996b8b39898b690b66175b0849683608398736372b072607286b176b1b26186217621b490974063b9b1766175b084b17475a390839873b07276b196715371b2617621b49097406175b084b17475a3908398738273537140317621b4909840974084a743a761a575a3b083a1732173a653914390436352a47153714031327043a7b387a387a18775a35273817380736372537170313270))).map Grid.toRows)
private def box27689_12_gram26_run0 : Option (Grid 12) := box27689_12_gram26_run0Rows.map Grid.ofRows
private theorem box27689_12_gram26_run0_eq : (box27689_12_gram24_right.bind (run row27689Orientation.signs 32 0x613063b960b996b8b39898b690b66175b0849683608398736372b072607286b176b1b26186217621b490974063b9b1766175b084b17475a390839873b07276b196715371b2617621b49097406175b084b17475a3908398738273537140317621b4909840974084a743a761a575a3b083a1732173a653914390436352a47153714031327043a7b387a387a18775a35273817380736372537170313270)) = box27689_12_gram26_run0 := by decide +kernel

private def box27689_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram26_run0.bind (run row27689Orientation.signs 32 0x613063b960b996b8b39898b690b66175b0849683608398736372b072607286b176b1b26186217621b490974063b9b1766175b084b17475a390839873b07276b196715371b2617621b49097406175b084b17475a39083987382735371))).map Grid.toRows)
private def box27689_12_gram26_run32 : Option (Grid 12) := box27689_12_gram26_run32Rows.map Grid.ofRows
private theorem box27689_12_gram26_run32_eq : (box27689_12_gram26_run0.bind (run row27689Orientation.signs 32 0x613063b960b996b8b39898b690b66175b0849683608398736372b072607286b176b1b26186217621b490974063b9b1766175b084b17475a390839873b07276b196715371b2617621b49097406175b084b17475a39083987382735371)) = box27689_12_gram26_run32 := by decide +kernel

private def box27689_12_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram26_run32.bind (run row27689Orientation.signs 14 0x613063b960b996b8b39898b690b66175b0849683608398736372b072))).map Grid.toRows)
private def box27689_12_gram26_run64 : Option (Grid 12) := box27689_12_gram26_run64Rows.map Grid.ofRows
private theorem box27689_12_gram26_run64_eq : (box27689_12_gram26_run32.bind (run row27689Orientation.signs 14 0x613063b960b996b8b39898b690b66175b0849683608398736372b072)) = box27689_12_gram26_run64 := by decide +kernel

private theorem box27689_12_gram26_run : box27689_12_gram24_right.bind (run row27689Orientation.signs 78 0x613063b960b996b8b39898b690b66175b0849683608398736372b072607286b176b1b26186217621b490974063b9b1766175b084b17475a390839873b07276b196715371b2617621b49097406175b084b17475a3908398738273537140317621b4909840974084a743a761a575a3b083a1732173a653914390436352a47153714031327043a7b387a387a18775a35273817380736372537170313270) = box27689_12_gram26_run64 :=
  run_from_eq row27689Orientation.signs 32 46 0x613063b960b996b8b39898b690b66175b0849683608398736372b072607286b176b1b26186217621b490974063b9b1766175b084b17475a390839873b07276b196715371b2617621b49097406175b084b17475a3908398738273537140317621b4909840974084a743a761a575a3b083a1732173a653914390436352a47153714031327043a7b387a387a18775a35273817380736372537170313270 box27689_12_gram26_run0_eq (run_from_eq row27689Orientation.signs 32 14 0x613063b960b996b8b39898b690b66175b0849683608398736372b072607286b176b1b26186217621b490974063b9b1766175b084b17475a390839873b07276b196715371b2617621b49097406175b084b17475a39083987382735371 box27689_12_gram26_run32_eq (box27689_12_gram26_run64_eq))

def box27689_12_gram26 : Tree 12 := .close 78 0x613063b960b996b8b39898b690b66175b0849683608398736372b072607286b176b1b26186217621b490974063b9b1766175b084b17475a390839873b07276b196715371b2617621b49097406175b084b17475a3908398738273537140317621b4909840974084a743a761a575a3b083a1732173a653914390436352a47153714031327043a7b387a387a18775a35273817380736372537170313270
private theorem box27689_12_gram26_checked : box27689_12_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram26_run (by decide +kernel)

def box27689_12_gram24 : Tree 12 := .split 10 0x84a7a4714031b187a18775a3a173537143717031 3 7 (58455419446841) box27689_12_gram25 box27689_12_gram26
private theorem box27689_12_gram24_checked : box27689_12_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram24_run box27689_12_gram24_left_eq box27689_12_gram24_right_eq box27689_12_gram25_checked box27689_12_gram26_checked

def box27689_12_gram20 : Tree 12 := .split 8 0x75a343a7a453547197b443a7b387a387 1 7 (-81929460027095) box27689_12_gram21 box27689_12_gram24
private theorem box27689_12_gram20_checked : box27689_12_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram20_run box27689_12_gram20_left_eq box27689_12_gram20_right_eq box27689_12_gram21_checked box27689_12_gram24_checked

private def box27689_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram19_right.bind (run row27689Orientation.signs 24 0x5031648575a3857154715371403143a775a385735073a453a4715471537197b475a3a173543143a7b387a387a1878173))).map Grid.toRows)
private def box27689_12_gram27_run0 : Option (Grid 12) := box27689_12_gram27_run0Rows.map Grid.ofRows
private theorem box27689_12_gram27_run0_eq : (box27689_12_gram19_right.bind (run row27689Orientation.signs 24 0x5031648575a3857154715371403143a775a385735073a453a4715471537197b475a3a173543143a7b387a387a1878173)) = box27689_12_gram27_run0 := by decide +kernel

private theorem box27689_12_gram27_run : box27689_12_gram19_right.bind (run row27689Orientation.signs 24 0x5031648575a3857154715371403143a775a385735073a453a4715471537197b475a3a173543143a7b387a387a1878173) = box27689_12_gram27_run0 :=
  box27689_12_gram27_run0_eq

private def box27689_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram27_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27689_12_gram27_left : Option (Grid 12) := box27689_12_gram27_leftRows.map Grid.ofRows
private theorem box27689_12_gram27_left_eq : splitChild? row27689Orientation.signs box27689_12_gram27_run0 0 0 1 7 (-81929460027095) false = box27689_12_gram27_left := by decide +kernel

private def box27689_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram27_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27689_12_gram27_right : Option (Grid 12) := box27689_12_gram27_rightRows.map Grid.ofRows
private theorem box27689_12_gram27_right_eq : splitChild? row27689Orientation.signs box27689_12_gram27_run0 0 0 1 7 (-81929460027095) true = box27689_12_gram27_right := by decide +kernel

private def box27689_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram27_left.bind (run row27689Orientation.signs 32 0x85b6b576b584857354715371735186217621b490218085a784a76185a475b08475a3b08390838573827381738073a453805386b154715371735143515431703140313270984085a784a743a7a387b1876185a475a375618475a3b1938573917381738073a453914386718571547153714371827132717351705175317031))).map Grid.toRows)
private def box27689_12_gram28_run0 : Option (Grid 12) := box27689_12_gram28_run0Rows.map Grid.ofRows
private theorem box27689_12_gram28_run0_eq : (box27689_12_gram27_left.bind (run row27689Orientation.signs 32 0x85b6b576b584857354715371735186217621b490218085a784a76185a475b08475a3b08390838573827381738073a453805386b154715371735143515431703140313270984085a784a743a7a387b1876185a475a375618475a3b1938573917381738073a453914386718571547153714371827132717351705175317031)) = box27689_12_gram28_run0 := by decide +kernel

private def box27689_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram28_run0.bind (run row27689Orientation.signs 31 0x85b6b576b584857354715371735186217621b490218085a784a76185a475b08475a3b08390838573827381738073a453805386b154715371735143515431))).map Grid.toRows)
private def box27689_12_gram28_run32 : Option (Grid 12) := box27689_12_gram28_run32Rows.map Grid.ofRows
private theorem box27689_12_gram28_run32_eq : (box27689_12_gram28_run0.bind (run row27689Orientation.signs 31 0x85b6b576b584857354715371735186217621b490218085a784a76185a475b08475a3b08390838573827381738073a453805386b154715371735143515431)) = box27689_12_gram28_run32 := by decide +kernel

private theorem box27689_12_gram28_run : box27689_12_gram27_left.bind (run row27689Orientation.signs 63 0x85b6b576b584857354715371735186217621b490218085a784a76185a475b08475a3b08390838573827381738073a453805386b154715371735143515431703140313270984085a784a743a7a387b1876185a475a375618475a3b1938573917381738073a453914386718571547153714371827132717351705175317031) = box27689_12_gram28_run32 :=
  run_from_eq row27689Orientation.signs 32 31 0x85b6b576b584857354715371735186217621b490218085a784a76185a475b08475a3b08390838573827381738073a453805386b154715371735143515431703140313270984085a784a743a7a387b1876185a475a375618475a3b1938573917381738073a453914386718571547153714371827132717351705175317031 box27689_12_gram28_run0_eq (box27689_12_gram28_run32_eq)

def box27689_12_gram28 : Tree 12 := .close 63 0x85b6b576b584857354715371735186217621b490218085a784a76185a475b08475a3b08390838573827381738073a453805386b154715371735143515431703140313270984085a784a743a7a387b1876185a475a375618475a3b1938573917381738073a453914386718571547153714371827132717351705175317031
private theorem box27689_12_gram28_checked : box27689_12_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram28_run (by decide +kernel)

private def box27689_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram27_right.bind (run row27689Orientation.signs 27 0x76216175762161757621217375a3a47153717051503140313270b187a1876185618475a3857381738671857184715371437170517031))).map Grid.toRows)
private def box27689_12_gram29_run0 : Option (Grid 12) := box27689_12_gram29_run0Rows.map Grid.ofRows
private theorem box27689_12_gram29_run0_eq : (box27689_12_gram27_right.bind (run row27689Orientation.signs 27 0x76216175762161757621217375a3a47153717051503140313270b187a1876185618475a3857381738671857184715371437170517031)) = box27689_12_gram29_run0 := by decide +kernel

private theorem box27689_12_gram29_run : box27689_12_gram27_right.bind (run row27689Orientation.signs 27 0x76216175762161757621217375a3a47153717051503140313270b187a1876185618475a3857381738671857184715371437170517031) = box27689_12_gram29_run0 :=
  box27689_12_gram29_run0_eq

private def box27689_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram29_run0 0 0 3 7 (69576540223271) false).map Grid.toRows)
private def box27689_12_gram29_left : Option (Grid 12) := box27689_12_gram29_leftRows.map Grid.ofRows
private theorem box27689_12_gram29_left_eq : splitChild? row27689Orientation.signs box27689_12_gram29_run0 0 0 3 7 (69576540223271) false = box27689_12_gram29_left := by decide +kernel

private def box27689_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram29_run0 0 0 3 7 (69576540223271) true).map Grid.toRows)
private def box27689_12_gram29_right : Option (Grid 12) := box27689_12_gram29_rightRows.map Grid.ofRows
private theorem box27689_12_gram29_right_eq : splitChild? row27689Orientation.signs box27689_12_gram29_run0 0 0 3 7 (69576540223271) true = box27689_12_gram29_right := by decide +kernel

private def box27689_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram29_left.bind (run row27689Orientation.signs 32 0xb186618585b4b1748573b56286b1b2815471b26182618621b49084a752b6b176617575a39083987382735273b07286b176b1b2815371b261762132a098409740b176617575a3b193b57382732173a0739143a471a05140317621327043a7b387a387b083a1738173217380739043437170313270))).map Grid.toRows)
private def box27689_12_gram30_run0 : Option (Grid 12) := box27689_12_gram30_run0Rows.map Grid.ofRows
private theorem box27689_12_gram30_run0_eq : (box27689_12_gram29_left.bind (run row27689Orientation.signs 32 0xb186618585b4b1748573b56286b1b2815471b26182618621b49084a752b6b176617575a39083987382735273b07286b176b1b2815371b261762132a098409740b176617575a3b193b57382732173a0739143a471a05140317621327043a7b387a387b083a1738173217380739043437170313270)) = box27689_12_gram30_run0 := by decide +kernel

private def box27689_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram30_run0.bind (run row27689Orientation.signs 26 0xb186618585b4b1748573b56286b1b2815471b26182618621b49084a752b6b176617575a39083987382735273b07286b176b1b281))).map Grid.toRows)
private def box27689_12_gram30_run32 : Option (Grid 12) := box27689_12_gram30_run32Rows.map Grid.ofRows
private theorem box27689_12_gram30_run32_eq : (box27689_12_gram30_run0.bind (run row27689Orientation.signs 26 0xb186618585b4b1748573b56286b1b2815471b26182618621b49084a752b6b176617575a39083987382735273b07286b176b1b281)) = box27689_12_gram30_run32 := by decide +kernel

private theorem box27689_12_gram30_run : box27689_12_gram29_left.bind (run row27689Orientation.signs 58 0xb186618585b4b1748573b56286b1b2815471b26182618621b49084a752b6b176617575a39083987382735273b07286b176b1b2815371b261762132a098409740b176617575a3b193b57382732173a0739143a471a05140317621327043a7b387a387b083a1738173217380739043437170313270) = box27689_12_gram30_run32 :=
  run_from_eq row27689Orientation.signs 32 26 0xb186618585b4b1748573b56286b1b2815471b26182618621b49084a752b6b176617575a39083987382735273b07286b176b1b2815371b261762132a098409740b176617575a3b193b57382732173a0739143a471a05140317621327043a7b387a387b083a1738173217380739043437170313270 box27689_12_gram30_run0_eq (box27689_12_gram30_run32_eq)

def box27689_12_gram30 : Tree 12 := .close 58 0xb186618585b4b1748573b56286b1b2815471b26182618621b49084a752b6b176617575a39083987382735273b07286b176b1b2815371b261762132a098409740b176617575a3b193b57382732173a0739143a471a05140317621327043a7b387a387b083a1738173217380739043437170313270
private theorem box27689_12_gram30_checked : box27689_12_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram30_run (by decide +kernel)

private def box27689_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram29_right.bind (run row27689Orientation.signs 32 0xb795b78585b4b584975475a385739543b562b281857154715371b26182615431b490218084a743a795b6b576b17676859675617575a3b193b083b5738573827352738073a453954391439043b07286b195718571a47154715371b2617051543150314031762121803270974043a7b387a387a18795b6617575a3b193b573827381738073914353714371327170313270))).map Grid.toRows)
private def box27689_12_gram31_run0 : Option (Grid 12) := box27689_12_gram31_run0Rows.map Grid.ofRows
private theorem box27689_12_gram31_run0_eq : (box27689_12_gram29_right.bind (run row27689Orientation.signs 32 0xb795b78585b4b584975475a385739543b562b281857154715371b26182615431b490218084a743a795b6b576b17676859675617575a3b193b083b5738573827352738073a453954391439043b07286b195718571a47154715371b2617051543150314031762121803270974043a7b387a387a18795b6617575a3b193b573827381738073914353714371327170313270)) = box27689_12_gram31_run0 := by decide +kernel

private def box27689_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram31_run0.bind (run row27689Orientation.signs 32 0xb795b78585b4b584975475a385739543b562b281857154715371b26182615431b490218084a743a795b6b576b17676859675617575a3b193b083b5738573827352738073a453954391439043b07286b1))).map Grid.toRows)
private def box27689_12_gram31_run32 : Option (Grid 12) := box27689_12_gram31_run32Rows.map Grid.ofRows
private theorem box27689_12_gram31_run32_eq : (box27689_12_gram31_run0.bind (run row27689Orientation.signs 32 0xb795b78585b4b584975475a385739543b562b281857154715371b26182615431b490218084a743a795b6b576b17676859675617575a3b193b083b5738573827352738073a453954391439043b07286b1)) = box27689_12_gram31_run32 := by decide +kernel

private def box27689_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram31_run32.bind (run row27689Orientation.signs 8 0xb795b78585b4b584975475a385739543))).map Grid.toRows)
private def box27689_12_gram31_run64 : Option (Grid 12) := box27689_12_gram31_run64Rows.map Grid.ofRows
private theorem box27689_12_gram31_run64_eq : (box27689_12_gram31_run32.bind (run row27689Orientation.signs 8 0xb795b78585b4b584975475a385739543)) = box27689_12_gram31_run64 := by decide +kernel

private theorem box27689_12_gram31_run : box27689_12_gram29_right.bind (run row27689Orientation.signs 72 0xb795b78585b4b584975475a385739543b562b281857154715371b26182615431b490218084a743a795b6b576b17676859675617575a3b193b083b5738573827352738073a453954391439043b07286b195718571a47154715371b2617051543150314031762121803270974043a7b387a387a18795b6617575a3b193b573827381738073914353714371327170313270) = box27689_12_gram31_run64 :=
  run_from_eq row27689Orientation.signs 32 40 0xb795b78585b4b584975475a385739543b562b281857154715371b26182615431b490218084a743a795b6b576b17676859675617575a3b193b083b5738573827352738073a453954391439043b07286b195718571a47154715371b2617051543150314031762121803270974043a7b387a387a18795b6617575a3b193b573827381738073914353714371327170313270 box27689_12_gram31_run0_eq (run_from_eq row27689Orientation.signs 32 8 0xb795b78585b4b584975475a385739543b562b281857154715371b26182615431b490218084a743a795b6b576b17676859675617575a3b193b083b5738573827352738073a453954391439043b07286b1 box27689_12_gram31_run32_eq (box27689_12_gram31_run64_eq))

def box27689_12_gram31 : Tree 12 := .close 72 0xb795b78585b4b584975475a385739543b562b281857154715371b26182615431b490218084a743a795b6b576b17676859675617575a3b193b083b5738573827352738073a453954391439043b07286b195718571a47154715371b2617051543150314031762121803270974043a7b387a387a18795b6617575a3b193b573827381738073914353714371327170313270
private theorem box27689_12_gram31_checked : box27689_12_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram31_run (by decide +kernel)

def box27689_12_gram29 : Tree 12 := .split 27 0x76216175762161757621217375a3a47153717051503140313270b187a1876185618475a3857381738671857184715371437170517031 3 7 (69576540223271) box27689_12_gram30 box27689_12_gram31
private theorem box27689_12_gram29_checked : box27689_12_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram29_run box27689_12_gram29_left_eq box27689_12_gram29_right_eq box27689_12_gram30_checked box27689_12_gram31_checked

def box27689_12_gram27 : Tree 12 := .split 24 0x5031648575a3857154715371403143a775a385735073a453a4715471537197b475a3a173543143a7b387a387a1878173 1 7 (-81929460027095) box27689_12_gram28 box27689_12_gram29
private theorem box27689_12_gram27_checked : box27689_12_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram27_run box27689_12_gram27_left_eq box27689_12_gram27_right_eq box27689_12_gram28_checked box27689_12_gram29_checked

def box27689_12_gram19 : Tree 12 := .split 1 0x8671 3 7 (64015979835056) box27689_12_gram20 box27689_12_gram27
private theorem box27689_12_gram19_checked : box27689_12_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram19_run box27689_12_gram19_left_eq box27689_12_gram19_right_eq box27689_12_gram20_checked box27689_12_gram27_checked

def box27689_12_gram17 : Tree 12 := .split 2 0x75a3a387 1 7 (-92997719735622) box27689_12_gram18 box27689_12_gram19
theorem box27689_12_gram17_checked : box27689_12_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram17_run box27689_12_gram17_left_eq box27689_12_gram17_right_eq box27689_12_gram18_checked box27689_12_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
