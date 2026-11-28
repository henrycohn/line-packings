module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram455_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_31_gram467_run0 : Option (Grid 12) := box27686_31_gram467_run0Rows.map Grid.ofRows
private theorem box27686_31_gram467_run0_eq : (box27686_31_gram455_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram467_run0 := by decide +kernel

private theorem box27686_31_gram467_run : box27686_31_gram455_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram467_run0 :=
  box27686_31_gram467_run0_eq

private def box27686_31_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram467_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram467_left : Option (Grid 12) := box27686_31_gram467_leftRows.map Grid.ofRows
private theorem box27686_31_gram467_left_eq : splitChild? row27686Orientation.signs box27686_31_gram467_run0 0 0 1 10 (97653386698533) false = box27686_31_gram467_left := by decide +kernel

private def box27686_31_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram467_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram467_right : Option (Grid 12) := box27686_31_gram467_rightRows.map Grid.ofRows
private theorem box27686_31_gram467_right_eq : splitChild? row27686Orientation.signs box27686_31_gram467_run0 0 0 1 10 (97653386698533) true = box27686_31_gram467_right := by decide +kernel

private def box27686_31_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram467_left.bind (run row27686Orientation.signs 28 0x98408493984084939840983084a784718173807387a1817387a1817387a1817387a1817387a187a3a34140314371437575a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram468_run0 : Option (Grid 12) := box27686_31_gram468_run0Rows.map Grid.ofRows
private theorem box27686_31_gram468_run0_eq : (box27686_31_gram467_left.bind (run row27686Orientation.signs 28 0x98408493984084939840983084a784718173807387a1817387a1817387a1817387a1817387a187a3a34140314371437575a154a1a471a371)) = box27686_31_gram468_run0 := by decide +kernel

private theorem box27686_31_gram468_run : box27686_31_gram467_left.bind (run row27686Orientation.signs 28 0x98408493984084939840983084a784718173807387a1817387a1817387a1817387a1817387a187a3a34140314371437575a154a1a471a371) = box27686_31_gram468_run0 :=
  box27686_31_gram468_run0_eq

private def box27686_31_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram468_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram468_left : Option (Grid 12) := box27686_31_gram468_leftRows.map Grid.ofRows
private theorem box27686_31_gram468_left_eq : splitChild? row27686Orientation.signs box27686_31_gram468_run0 0 0 3 7 (10520234941155) false = box27686_31_gram468_left := by decide +kernel

private def box27686_31_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram468_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram468_right : Option (Grid 12) := box27686_31_gram468_rightRows.map Grid.ofRows
private theorem box27686_31_gram468_right_eq : splitChild? row27686Orientation.signs box27686_31_gram468_run0 0 0 3 7 (10520234941155) true = box27686_31_gram468_right := by decide +kernel

private def box27686_31_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram468_left.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a981a971a371973171949174819397839873917387a17194819397839873917387a1973191749783817387a1981091749783817380737031))).map Grid.toRows)
private def box27686_31_gram469_run0 : Option (Grid 12) := box27686_31_gram469_run0Rows.map Grid.ofRows
private theorem box27686_31_gram469_run0_eq : (box27686_31_gram468_left.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a981a971a371973171949174819397839873917387a17194819397839873917387a1973191749783817387a1981091749783817380737031)) = box27686_31_gram469_run0 := by decide +kernel

private theorem box27686_31_gram469_run : box27686_31_gram468_left.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a981a971a371973171949174819397839873917387a17194819397839873917387a1973191749783817387a1981091749783817380737031) = box27686_31_gram469_run0 :=
  box27686_31_gram469_run0_eq

def box27686_31_gram469 : Tree 12 := .close 32 0x93a8a398987387a1a981a971a371973171949174819397839873917387a17194819397839873917387a1973191749783817387a1981091749783817380737031
private theorem box27686_31_gram469_checked : box27686_31_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram468_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram469_run (by decide +kernel)

private def box27686_31_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram468_right.bind (run row27686Orientation.signs 20 0x981091749783807387a180917031719481939873917397319174978387a198109174978381738073))).map Grid.toRows)
private def box27686_31_gram470_run0 : Option (Grid 12) := box27686_31_gram470_run0Rows.map Grid.ofRows
private theorem box27686_31_gram470_run0_eq : (box27686_31_gram468_right.bind (run row27686Orientation.signs 20 0x981091749783807387a180917031719481939873917397319174978387a198109174978381738073)) = box27686_31_gram470_run0 := by decide +kernel

private theorem box27686_31_gram470_run : box27686_31_gram468_right.bind (run row27686Orientation.signs 20 0x981091749783807387a180917031719481939873917397319174978387a198109174978381738073) = box27686_31_gram470_run0 :=
  box27686_31_gram470_run0_eq

def box27686_31_gram470 : Tree 12 := .close 20 0x981091749783807387a180917031719481939873917397319174978387a198109174978381738073
private theorem box27686_31_gram470_checked : box27686_31_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram468_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram470_run (by decide +kernel)

def box27686_31_gram468 : Tree 12 := .split 28 0x98408493984084939840983084a784718173807387a1817387a1817387a1817387a1817387a187a3a34140314371437575a154a1a471a371 3 7 (10520234941155) box27686_31_gram469 box27686_31_gram470
private theorem box27686_31_gram468_checked : box27686_31_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram467_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram468_run box27686_31_gram468_left_eq box27686_31_gram468_right_eq box27686_31_gram469_checked box27686_31_gram470_checked

private def box27686_31_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram467_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_31_gram471_run0 : Option (Grid 12) := box27686_31_gram471_run0Rows.map Grid.ofRows
private theorem box27686_31_gram471_run0_eq : (box27686_31_gram467_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_31_gram471_run0 := by decide +kernel

private theorem box27686_31_gram471_run : box27686_31_gram467_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_31_gram471_run0 :=
  box27686_31_gram471_run0_eq

private def box27686_31_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram471_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram471_left : Option (Grid 12) := box27686_31_gram471_leftRows.map Grid.ofRows
private theorem box27686_31_gram471_left_eq : splitChild? row27686Orientation.signs box27686_31_gram471_run0 0 0 3 7 (10520234941155) false = box27686_31_gram471_left := by decide +kernel

private def box27686_31_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram471_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram471_right : Option (Grid 12) := box27686_31_gram471_rightRows.map Grid.ofRows
private theorem box27686_31_gram471_right_eq : splitChild? row27686Orientation.signs box27686_31_gram471_run0 0 0 3 7 (10520234941155) true = box27686_31_gram471_right := by decide +kernel

private def box27686_31_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram471_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_31_gram472_run0 : Option (Grid 12) := box27686_31_gram472_run0Rows.map Grid.ofRows
private theorem box27686_31_gram472_run0_eq : (box27686_31_gram471_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_31_gram472_run0 := by decide +kernel

private theorem box27686_31_gram472_run : box27686_31_gram471_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_31_gram472_run0 :=
  box27686_31_gram472_run0_eq

private def box27686_31_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram472_run0 0 0 1 7 (-86448839603444) false).map Grid.toRows)
private def box27686_31_gram472_left : Option (Grid 12) := box27686_31_gram472_leftRows.map Grid.ofRows
private theorem box27686_31_gram472_left_eq : splitChild? row27686Orientation.signs box27686_31_gram472_run0 0 0 1 7 (-86448839603444) false = box27686_31_gram472_left := by decide +kernel

private def box27686_31_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram472_run0 0 0 1 7 (-86448839603444) true).map Grid.toRows)
private def box27686_31_gram472_right : Option (Grid 12) := box27686_31_gram472_rightRows.map Grid.ofRows
private theorem box27686_31_gram472_right_eq : splitChild? row27686Orientation.signs box27686_31_gram472_run0 0 0 1 7 (-86448839603444) true = box27686_31_gram472_right := by decide +kernel

private def box27686_31_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram472_left.bind (run row27686Orientation.signs 32 0x817387a1817387a18741817387a1817387a18741817387a1817387a1874181738741817387418493817387419840849381738471981087a384738073a3414031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram473_run0 : Option (Grid 12) := box27686_31_gram473_run0Rows.map Grid.ofRows
private theorem box27686_31_gram473_run0_eq : (box27686_31_gram472_left.bind (run row27686Orientation.signs 32 0x817387a1817387a18741817387a1817387a18741817387a1817387a1874181738741817387418493817387419840849381738471981087a384738073a3414031327087a39143a471a37143717031)) = box27686_31_gram473_run0 := by decide +kernel

private def box27686_31_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram473_run0.bind (run row27686Orientation.signs 7 0x817387a1817387a18741817387a1))).map Grid.toRows)
private def box27686_31_gram473_run32 : Option (Grid 12) := box27686_31_gram473_run32Rows.map Grid.ofRows
private theorem box27686_31_gram473_run32_eq : (box27686_31_gram473_run0.bind (run row27686Orientation.signs 7 0x817387a1817387a18741817387a1)) = box27686_31_gram473_run32 := by decide +kernel

private theorem box27686_31_gram473_run : box27686_31_gram472_left.bind (run row27686Orientation.signs 39 0x817387a1817387a18741817387a1817387a18741817387a1817387a1874181738741817387418493817387419840849381738471981087a384738073a3414031327087a39143a471a37143717031) = box27686_31_gram473_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x817387a1817387a18741817387a1817387a18741817387a1817387a1874181738741817387418493817387419840849381738471981087a384738073a3414031327087a39143a471a37143717031 box27686_31_gram473_run0_eq (box27686_31_gram473_run32_eq)

private def box27686_31_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram473_run32 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram473_left : Option (Grid 12) := box27686_31_gram473_leftRows.map Grid.ofRows
private theorem box27686_31_gram473_left_eq : splitChild? row27686Orientation.signs box27686_31_gram473_run32 0 0 1 10 (108857933793623) false = box27686_31_gram473_left := by decide +kernel

private def box27686_31_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram473_run32 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram473_right : Option (Grid 12) := box27686_31_gram473_rightRows.map Grid.ofRows
private theorem box27686_31_gram473_right_eq : splitChild? row27686Orientation.signs box27686_31_gram473_run32 0 0 1 10 (108857933793623) true = box27686_31_gram473_right := by decide +kernel

private def box27686_31_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram473_left.bind (run row27686Orientation.signs 15 0x93a8a398a974a9839783987387a1a481973191749783817387a1a471a371))).map Grid.toRows)
private def box27686_31_gram474_run0 : Option (Grid 12) := box27686_31_gram474_run0Rows.map Grid.ofRows
private theorem box27686_31_gram474_run0_eq : (box27686_31_gram473_left.bind (run row27686Orientation.signs 15 0x93a8a398a974a9839783987387a1a481973191749783817387a1a471a371)) = box27686_31_gram474_run0 := by decide +kernel

private theorem box27686_31_gram474_run : box27686_31_gram473_left.bind (run row27686Orientation.signs 15 0x93a8a398a974a9839783987387a1a481973191749783817387a1a471a371) = box27686_31_gram474_run0 :=
  box27686_31_gram474_run0_eq

def box27686_31_gram474 : Tree 12 := .close 15 0x93a8a398a974a9839783987387a1a481973191749783817387a1a471a371
private theorem box27686_31_gram474_checked : box27686_31_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram473_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram474_run (by decide +kernel)

private def box27686_31_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram473_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b785917497839873b5738573817387a1b781857187419731b398b198b794917498a39783817387a184a18741a94090a3b193817387a184a18741b39898a352738173a07384a153718741a341a940984087a3a9838173a073807387a175a184a1a4718741a341))).map Grid.toRows)
private def box27686_31_gram475_run0 : Option (Grid 12) := box27686_31_gram475_run0Rows.map Grid.ofRows
private theorem box27686_31_gram475_run0_eq : (box27686_31_gram473_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b785917497839873b5738573817387a1b781857187419731b398b198b794917498a39783817387a184a18741a94090a3b193817387a184a18741b39898a352738173a07384a153718741a341a940984087a3a9838173a073807387a175a184a1a4718741a341)) = box27686_31_gram475_run0 := by decide +kernel

private def box27686_31_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram475_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b785917497839873b5738573817387a1b781857187419731b398b198b794917498a397838173))).map Grid.toRows)
private def box27686_31_gram475_run32 : Option (Grid 12) := box27686_31_gram475_run32Rows.map Grid.ofRows
private theorem box27686_31_gram475_run32_eq : (box27686_31_gram475_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b785917497839873b5738573817387a1b781857187419731b398b198b794917498a397838173)) = box27686_31_gram475_run32 := by decide +kernel

private def box27686_31_gram475_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram475_run32.bind (run row27686Orientation.signs 4 0xb265b573b273b753))).map Grid.toRows)
private def box27686_31_gram475_run64 : Option (Grid 12) := box27686_31_gram475_run64Rows.map Grid.ofRows
private theorem box27686_31_gram475_run64_eq : (box27686_31_gram475_run32.bind (run row27686Orientation.signs 4 0xb265b573b273b753)) = box27686_31_gram475_run64 := by decide +kernel

private theorem box27686_31_gram475_run : box27686_31_gram473_right.bind (run row27686Orientation.signs 68 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b785917497839873b5738573817387a1b781857187419731b398b198b794917498a39783817387a184a18741a94090a3b193817387a184a18741b39898a352738173a07384a153718741a341a940984087a3a9838173a073807387a175a184a1a4718741a341) = box27686_31_gram475_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b785917497839873b5738573817387a1b781857187419731b398b198b794917498a39783817387a184a18741a94090a3b193817387a184a18741b39898a352738173a07384a153718741a341a940984087a3a9838173a073807387a175a184a1a4718741a341 box27686_31_gram475_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b785917497839873b5738573817387a1b781857187419731b398b198b794917498a397838173 box27686_31_gram475_run32_eq (box27686_31_gram475_run64_eq))

def box27686_31_gram475 : Tree 12 := .close 68 0xb265b573b273b753b732b39852b6b2659873b573b27387a1b78187419731b398b198b785917497839873b5738573817387a1b781857187419731b398b198b794917498a39783817387a184a18741a94090a3b193817387a184a18741b39898a352738173a07384a153718741a341a940984087a3a9838173a073807387a175a184a1a4718741a341
private theorem box27686_31_gram475_checked : box27686_31_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram473_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram475_run (by decide +kernel)

def box27686_31_gram473 : Tree 12 := .split 39 0x817387a1817387a18741817387a1817387a18741817387a1817387a1874181738741817387418493817387419840849381738471981087a384738073a3414031327087a39143a471a37143717031 1 10 (108857933793623) box27686_31_gram474 box27686_31_gram475
private theorem box27686_31_gram473_checked : box27686_31_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram472_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram473_run box27686_31_gram473_left_eq box27686_31_gram473_right_eq box27686_31_gram474_checked box27686_31_gram475_checked

private def box27686_31_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram472_right.bind (run row27686Orientation.signs 17 0x984084939840847381732173807353714031327087a3914375a18471a37143717031))).map Grid.toRows)
private def box27686_31_gram476_run0 : Option (Grid 12) := box27686_31_gram476_run0Rows.map Grid.ofRows
private theorem box27686_31_gram476_run0_eq : (box27686_31_gram472_right.bind (run row27686Orientation.signs 17 0x984084939840847381732173807353714031327087a3914375a18471a37143717031)) = box27686_31_gram476_run0 := by decide +kernel

private theorem box27686_31_gram476_run : box27686_31_gram472_right.bind (run row27686Orientation.signs 17 0x984084939840847381732173807353714031327087a3914375a18471a37143717031) = box27686_31_gram476_run0 :=
  box27686_31_gram476_run0_eq

private def box27686_31_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram476_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram476_left : Option (Grid 12) := box27686_31_gram476_leftRows.map Grid.ofRows
private theorem box27686_31_gram476_left_eq : splitChild? row27686Orientation.signs box27686_31_gram476_run0 0 0 1 10 (108857933793623) false = box27686_31_gram476_left := by decide +kernel

private def box27686_31_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram476_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram476_right : Option (Grid 12) := box27686_31_gram476_rightRows.map Grid.ofRows
private theorem box27686_31_gram476_right_eq : splitChild? row27686Orientation.signs box27686_31_gram476_run0 0 0 1 10 (108857933793623) true = box27686_31_gram476_right := by decide +kernel

private def box27686_31_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram476_left.bind (run row27686Orientation.signs 32 0x70627681608186b961a996b896a5a6859574917497839873957385738173807387a1a9719671857187419731862161a591749783827391738173a6537653635287a1874163208173605287a184a1874150318493a98397835273817398a187a1847154715371a341a9409840914084a587a3a98385738173a073807387a185a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram477_run0 : Option (Grid 12) := box27686_31_gram477_run0Rows.map Grid.ofRows
private theorem box27686_31_gram477_run0_eq : (box27686_31_gram476_left.bind (run row27686Orientation.signs 32 0x70627681608186b961a996b896a5a6859574917497839873957385738173807387a1a9719671857187419731862161a591749783827391738173a6537653635287a1874163208173605287a184a1874150318493a98397835273817398a187a1847154715371a341a9409840914084a587a3a98385738173a073807387a185a175a154a1a471a371)) = box27686_31_gram477_run0 := by decide +kernel

private def box27686_31_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram477_run0.bind (run row27686Orientation.signs 32 0x70627681608186b961a996b896a5a6859574917497839873957385738173807387a1a9719671857187419731862161a591749783827391738173a6537653635287a1874163208173))).map Grid.toRows)
private def box27686_31_gram477_run32 : Option (Grid 12) := box27686_31_gram477_run32Rows.map Grid.ofRows
private theorem box27686_31_gram477_run32_eq : (box27686_31_gram477_run0.bind (run row27686Orientation.signs 32 0x70627681608186b961a996b896a5a6859574917497839873957385738173807387a1a9719671857187419731862161a591749783827391738173a6537653635287a1874163208173)) = box27686_31_gram477_run32 := by decide +kernel

private def box27686_31_gram477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram477_run32.bind (run row27686Orientation.signs 4 0x70627681608186b9))).map Grid.toRows)
private def box27686_31_gram477_run64 : Option (Grid 12) := box27686_31_gram477_run64Rows.map Grid.ofRows
private theorem box27686_31_gram477_run64_eq : (box27686_31_gram477_run32.bind (run row27686Orientation.signs 4 0x70627681608186b9)) = box27686_31_gram477_run64 := by decide +kernel

private theorem box27686_31_gram477_run : box27686_31_gram476_left.bind (run row27686Orientation.signs 68 0x70627681608186b961a996b896a5a6859574917497839873957385738173807387a1a9719671857187419731862161a591749783827391738173a6537653635287a1874163208173605287a184a1874150318493a98397835273817398a187a1847154715371a341a9409840914084a587a3a98385738173a073807387a185a175a154a1a471a371) = box27686_31_gram477_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x70627681608186b961a996b896a5a6859574917497839873957385738173807387a1a9719671857187419731862161a591749783827391738173a6537653635287a1874163208173605287a184a1874150318493a98397835273817398a187a1847154715371a341a9409840914084a587a3a98385738173a073807387a185a175a154a1a471a371 box27686_31_gram477_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x70627681608186b961a996b896a5a6859574917497839873957385738173807387a1a9719671857187419731862161a591749783827391738173a6537653635287a1874163208173 box27686_31_gram477_run32_eq (box27686_31_gram477_run64_eq))

def box27686_31_gram477 : Tree 12 := .close 68 0x70627681608186b961a996b896a5a6859574917497839873957385738173807387a1a9719671857187419731862161a591749783827391738173a6537653635287a1874163208173605287a184a1874150318493a98397835273817398a187a1847154715371a341a9409840914084a587a3a98385738173a073807387a185a175a154a1a471a371
private theorem box27686_31_gram477_checked : box27686_31_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram477_run (by decide +kernel)

private def box27686_31_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram476_right.bind (run row27686Orientation.signs 21 0x8471a9409840632087a38173a073605287a1847154715371a341a67587a3a9835273507375a1a471a371))).map Grid.toRows)
private def box27686_31_gram478_run0 : Option (Grid 12) := box27686_31_gram478_run0Rows.map Grid.ofRows
private theorem box27686_31_gram478_run0_eq : (box27686_31_gram476_right.bind (run row27686Orientation.signs 21 0x8471a9409840632087a38173a073605287a1847154715371a341a67587a3a9835273507375a1a471a371)) = box27686_31_gram478_run0 := by decide +kernel

private theorem box27686_31_gram478_run : box27686_31_gram476_right.bind (run row27686Orientation.signs 21 0x8471a9409840632087a38173a073605287a1847154715371a341a67587a3a9835273507375a1a471a371) = box27686_31_gram478_run0 :=
  box27686_31_gram478_run0_eq

private def box27686_31_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram478_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram478_left : Option (Grid 12) := box27686_31_gram478_leftRows.map Grid.ofRows
private theorem box27686_31_gram478_left_eq : splitChild? row27686Orientation.signs box27686_31_gram478_run0 0 0 3 7 (4662040155617) false = box27686_31_gram478_left := by decide +kernel

private def box27686_31_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram478_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram478_right : Option (Grid 12) := box27686_31_gram478_rightRows.map Grid.ofRows
private theorem box27686_31_gram478_right_eq : splitChild? row27686Orientation.signs box27686_31_gram478_run0 0 0 3 7 (4662040155617) true = box27686_31_gram478_right := by decide +kernel

private def box27686_31_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram478_left.bind (run row27686Orientation.signs 32 0x819698a596a586a591a561a5a695a96595749174a69397838573956287a186b963b996b8b39898a3817363529671874197318621a940984061a5917492a390a39783a27382735273817321738073a653765363528471874140313270a94087a38493a98352738173a073a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram479_run0 : Option (Grid 12) := box27686_31_gram479_run0Rows.map Grid.ofRows
private theorem box27686_31_gram479_run0_eq : (box27686_31_gram478_left.bind (run row27686Orientation.signs 32 0x819698a596a586a591a561a5a695a96595749174a69397838573956287a186b963b996b8b39898a3817363529671874197318621a940984061a5917492a390a39783a27382735273817321738073a653765363528471874140313270a94087a38493a98352738173a073a3715371437170313270)) = box27686_31_gram479_run0 := by decide +kernel

private def box27686_31_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram479_run0.bind (run row27686Orientation.signs 26 0x819698a596a586a591a561a5a695a96595749174a69397838573956287a186b963b996b8b39898a3817363529671874197318621))).map Grid.toRows)
private def box27686_31_gram479_run32 : Option (Grid 12) := box27686_31_gram479_run32Rows.map Grid.ofRows
private theorem box27686_31_gram479_run32_eq : (box27686_31_gram479_run0.bind (run row27686Orientation.signs 26 0x819698a596a586a591a561a5a695a96595749174a69397838573956287a186b963b996b8b39898a3817363529671874197318621)) = box27686_31_gram479_run32 := by decide +kernel

private theorem box27686_31_gram479_run : box27686_31_gram478_left.bind (run row27686Orientation.signs 58 0x819698a596a586a591a561a5a695a96595749174a69397838573956287a186b963b996b8b39898a3817363529671874197318621a940984061a5917492a390a39783a27382735273817321738073a653765363528471874140313270a94087a38493a98352738173a073a3715371437170313270) = box27686_31_gram479_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x819698a596a586a591a561a5a695a96595749174a69397838573956287a186b963b996b8b39898a3817363529671874197318621a940984061a5917492a390a39783a27382735273817321738073a653765363528471874140313270a94087a38493a98352738173a073a3715371437170313270 box27686_31_gram479_run0_eq (box27686_31_gram479_run32_eq)

def box27686_31_gram479 : Tree 12 := .close 58 0x819698a596a586a591a561a5a695a96595749174a69397838573956287a186b963b996b8b39898a3817363529671874197318621a940984061a5917492a390a39783a27382735273817321738073a653765363528471874140313270a94087a38493a98352738173a073a3715371437170313270
private theorem box27686_31_gram479_checked : box27686_31_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram478_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram479_run (by decide +kernel)

private def box27686_31_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram478_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b896a561a5957498a396a39783957382738173a653635287a19671874197318621a94061a5917490a397838273527381732173a65376536352874140313270a940984087a390a38493a9838173a0738073a371637143717031))).map Grid.toRows)
private def box27686_31_gram480_run0 : Option (Grid 12) := box27686_31_gram480_run0Rows.map Grid.ofRows
private theorem box27686_31_gram480_run0_eq : (box27686_31_gram478_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b896a561a5957498a396a39783957382738173a653635287a19671874197318621a94061a5917490a397838273527381732173a65376536352874140313270a940984087a390a38493a9838173a0738073a371637143717031)) = box27686_31_gram480_run0 := by decide +kernel

private def box27686_31_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram480_run0.bind (run row27686Orientation.signs 17 0x21656182826186b996b896a561a5957498a396a39783957382738173a653635287a1))).map Grid.toRows)
private def box27686_31_gram480_run32 : Option (Grid 12) := box27686_31_gram480_run32Rows.map Grid.ofRows
private theorem box27686_31_gram480_run32_eq : (box27686_31_gram480_run0.bind (run row27686Orientation.signs 17 0x21656182826186b996b896a561a5957498a396a39783957382738173a653635287a1)) = box27686_31_gram480_run32 := by decide +kernel

private theorem box27686_31_gram480_run : box27686_31_gram478_right.bind (run row27686Orientation.signs 49 0x21656182826186b996b896a561a5957498a396a39783957382738173a653635287a19671874197318621a94061a5917490a397838273527381732173a65376536352874140313270a940984087a390a38493a9838173a0738073a371637143717031) = box27686_31_gram480_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x21656182826186b996b896a561a5957498a396a39783957382738173a653635287a19671874197318621a94061a5917490a397838273527381732173a65376536352874140313270a940984087a390a38493a9838173a0738073a371637143717031 box27686_31_gram480_run0_eq (box27686_31_gram480_run32_eq)

def box27686_31_gram480 : Tree 12 := .close 49 0x21656182826186b996b896a561a5957498a396a39783957382738173a653635287a19671874197318621a94061a5917490a397838273527381732173a65376536352874140313270a940984087a390a38493a9838173a0738073a371637143717031
private theorem box27686_31_gram480_checked : box27686_31_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram478_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram480_run (by decide +kernel)

def box27686_31_gram478 : Tree 12 := .split 21 0x8471a9409840632087a38173a073605287a1847154715371a341a67587a3a9835273507375a1a471a371 3 7 (4662040155617) box27686_31_gram479 box27686_31_gram480
private theorem box27686_31_gram478_checked : box27686_31_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram476_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram478_run box27686_31_gram478_left_eq box27686_31_gram478_right_eq box27686_31_gram479_checked box27686_31_gram480_checked

def box27686_31_gram476 : Tree 12 := .split 17 0x984084939840847381732173807353714031327087a3914375a18471a37143717031 1 10 (108857933793623) box27686_31_gram477 box27686_31_gram478
private theorem box27686_31_gram476_checked : box27686_31_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram472_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram476_run box27686_31_gram476_left_eq box27686_31_gram476_right_eq box27686_31_gram477_checked box27686_31_gram478_checked

def box27686_31_gram472 : Tree 12 := .split 2 0x92303270 1 7 (-86448839603444) box27686_31_gram473 box27686_31_gram476
private theorem box27686_31_gram472_checked : box27686_31_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram471_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram472_run box27686_31_gram472_left_eq box27686_31_gram472_right_eq box27686_31_gram473_checked box27686_31_gram476_checked

private def box27686_31_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram471_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_31_gram481_run0 : Option (Grid 12) := box27686_31_gram481_run0Rows.map Grid.ofRows
private theorem box27686_31_gram481_run0_eq : (box27686_31_gram471_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_31_gram481_run0 := by decide +kernel

private theorem box27686_31_gram481_run : box27686_31_gram471_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_31_gram481_run0 :=
  box27686_31_gram481_run0_eq

private def box27686_31_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram481_run0 0 0 1 7 (-86448839603444) false).map Grid.toRows)
private def box27686_31_gram481_left : Option (Grid 12) := box27686_31_gram481_leftRows.map Grid.ofRows
private theorem box27686_31_gram481_left_eq : splitChild? row27686Orientation.signs box27686_31_gram481_run0 0 0 1 7 (-86448839603444) false = box27686_31_gram481_left := by decide +kernel

private def box27686_31_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram481_run0 0 0 1 7 (-86448839603444) true).map Grid.toRows)
private def box27686_31_gram481_right : Option (Grid 12) := box27686_31_gram481_rightRows.map Grid.ofRows
private theorem box27686_31_gram481_right_eq : splitChild? row27686Orientation.signs box27686_31_gram481_run0 0 0 1 7 (-86448839603444) true = box27686_31_gram481_right := by decide +kernel

private def box27686_31_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram481_left.bind (run row27686Orientation.signs 32 0x93a8a387a983987387a1a97187419731a3879174819397839873917387a19174819397839873917387a1973191749783817387a184718741817387a18741817387a184718741817387a18741817387a18741817387418493819398738471974091408430981087a38073a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram482_run0 : Option (Grid 12) := box27686_31_gram482_run0Rows.map Grid.ofRows
private theorem box27686_31_gram482_run0_eq : (box27686_31_gram481_left.bind (run row27686Orientation.signs 32 0x93a8a387a983987387a1a97187419731a3879174819397839873917387a19174819397839873917387a1973191749783817387a184718741817387a18741817387a184718741817387a18741817387a18741817387418493819398738471974091408430981087a38073a3419731403187a39143a471a37143717031)) = box27686_31_gram482_run0 := by decide +kernel

private def box27686_31_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram482_run0.bind (run row27686Orientation.signs 30 0x93a8a387a983987387a1a97187419731a3879174819397839873917387a19174819397839873917387a1973191749783817387a184718741817387a1))).map Grid.toRows)
private def box27686_31_gram482_run32 : Option (Grid 12) := box27686_31_gram482_run32Rows.map Grid.ofRows
private theorem box27686_31_gram482_run32_eq : (box27686_31_gram482_run0.bind (run row27686Orientation.signs 30 0x93a8a387a983987387a1a97187419731a3879174819397839873917387a19174819397839873917387a1973191749783817387a184718741817387a1)) = box27686_31_gram482_run32 := by decide +kernel

private theorem box27686_31_gram482_run : box27686_31_gram481_left.bind (run row27686Orientation.signs 62 0x93a8a387a983987387a1a97187419731a3879174819397839873917387a19174819397839873917387a1973191749783817387a184718741817387a18741817387a184718741817387a18741817387a18741817387418493819398738471974091408430981087a38073a3419731403187a39143a471a37143717031) = box27686_31_gram482_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x93a8a387a983987387a1a97187419731a3879174819397839873917387a19174819397839873917387a1973191749783817387a184718741817387a18741817387a184718741817387a18741817387a18741817387418493819398738471974091408430981087a38073a3419731403187a39143a471a37143717031 box27686_31_gram482_run0_eq (box27686_31_gram482_run32_eq)

def box27686_31_gram482 : Tree 12 := .close 62 0x93a8a387a983987387a1a97187419731a3879174819397839873917387a19174819397839873917387a1973191749783817387a184718741817387a18741817387a184718741817387a18741817387a18741817387418493819398738471974091408430981087a38073a3419731403187a39143a471a37143717031
private theorem box27686_31_gram482_checked : box27686_31_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram481_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram482_run (by decide +kernel)

private def box27686_31_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram481_right.bind (run row27686Orientation.signs 16 0x849384738173807387a39871a34197314031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram483_run0 : Option (Grid 12) := box27686_31_gram483_run0Rows.map Grid.ofRows
private theorem box27686_31_gram483_run0_eq : (box27686_31_gram481_right.bind (run row27686Orientation.signs 16 0x849384738173807387a39871a34197314031327087a39143a471a37143717031)) = box27686_31_gram483_run0 := by decide +kernel

private theorem box27686_31_gram483_run : box27686_31_gram481_right.bind (run row27686Orientation.signs 16 0x849384738173807387a39871a34197314031327087a39143a471a37143717031) = box27686_31_gram483_run0 :=
  box27686_31_gram483_run0_eq

private def box27686_31_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram483_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram483_left : Option (Grid 12) := box27686_31_gram483_leftRows.map Grid.ofRows
private theorem box27686_31_gram483_left_eq : splitChild? row27686Orientation.signs box27686_31_gram483_run0 0 0 1 10 (108857933793623) false = box27686_31_gram483_left := by decide +kernel

private def box27686_31_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram483_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram483_right : Option (Grid 12) := box27686_31_gram483_rightRows.map Grid.ofRows
private theorem box27686_31_gram483_right_eq : splitChild? row27686Orientation.signs box27686_31_gram483_run0 0 0 1 10 (108857933793623) true = box27686_31_gram483_right := by decide +kernel

private def box27686_31_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram483_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732b78187413270b398b198b26570949174978390839873b5738173807387a18091b78187419731b398b198917498a3b19397839173817387a184a18741a940b398b79498a390a38493978352738173a0739843847153718741a34184a0a940984087a38493a9838173a073807387a175a1a471a371a3419840))).map Grid.toRows)
private def box27686_31_gram484_run0 : Option (Grid 12) := box27686_31_gram484_run0Rows.map Grid.ofRows
private theorem box27686_31_gram484_run0_eq : (box27686_31_gram483_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732b78187413270b398b198b26570949174978390839873b5738173807387a18091b78187419731b398b198917498a3b19397839173817387a184a18741a940b398b79498a390a38493978352738173a0739843847153718741a34184a0a940984087a38493a9838173a073807387a175a1a471a371a3419840)) = box27686_31_gram484_run0 := by decide +kernel

private def box27686_31_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram484_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732b78187413270b398b198b26570949174978390839873b5738173807387a18091b78187419731b398b198917498a3b19397839173817387a1))).map Grid.toRows)
private def box27686_31_gram484_run32 : Option (Grid 12) := box27686_31_gram484_run32Rows.map Grid.ofRows
private theorem box27686_31_gram484_run32_eq : (box27686_31_gram484_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732b78187413270b398b198b26570949174978390839873b5738173807387a18091b78187419731b398b198917498a3b19397839173817387a1)) = box27686_31_gram484_run32 := by decide +kernel

private def box27686_31_gram484_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram484_run32.bind (run row27686Orientation.signs 2 0xb265b573))).map Grid.toRows)
private def box27686_31_gram484_run64 : Option (Grid 12) := box27686_31_gram484_run64Rows.map Grid.ofRows
private theorem box27686_31_gram484_run64_eq : (box27686_31_gram484_run32.bind (run row27686Orientation.signs 2 0xb265b573)) = box27686_31_gram484_run64 := by decide +kernel

private theorem box27686_31_gram484_run : box27686_31_gram483_left.bind (run row27686Orientation.signs 66 0xb265b573b2735273b753b732b78187413270b398b198b26570949174978390839873b5738173807387a18091b78187419731b398b198917498a3b19397839173817387a184a18741a940b398b79498a390a38493978352738173a0739843847153718741a34184a0a940984087a38493a9838173a073807387a175a1a471a371a3419840) = box27686_31_gram484_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb265b573b2735273b753b732b78187413270b398b198b26570949174978390839873b5738173807387a18091b78187419731b398b198917498a3b19397839173817387a184a18741a940b398b79498a390a38493978352738173a0739843847153718741a34184a0a940984087a38493a9838173a073807387a175a1a471a371a3419840 box27686_31_gram484_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb265b573b2735273b753b732b78187413270b398b198b26570949174978390839873b5738173807387a18091b78187419731b398b198917498a3b19397839173817387a1 box27686_31_gram484_run32_eq (box27686_31_gram484_run64_eq))

def box27686_31_gram484 : Tree 12 := .close 66 0xb265b573b2735273b753b732b78187413270b398b198b26570949174978390839873b5738173807387a18091b78187419731b398b198917498a3b19397839173817387a184a18741a940b398b79498a390a38493978352738173a0739843847153718741a34184a0a940984087a38493a9838173a073807387a175a1a471a371a3419840
private theorem box27686_31_gram484_checked : box27686_31_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram483_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram484_run (by decide +kernel)

private def box27686_31_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram483_right.bind (run row27686Orientation.signs 32 0x9783817387a1817387a18741817387a1817387a18741817387a18741b39898a3817387a1817387a18741a94090a3817387418173605287415031a940984087a390a38493a98352738173a0738073847154715371a341a940984084a7a67587a38493a983a07387a175a1a471a3419840))).map Grid.toRows)
private def box27686_31_gram485_run0 : Option (Grid 12) := box27686_31_gram485_run0Rows.map Grid.ofRows
private theorem box27686_31_gram485_run0_eq : (box27686_31_gram483_right.bind (run row27686Orientation.signs 32 0x9783817387a1817387a18741817387a1817387a18741817387a18741b39898a3817387a1817387a18741a94090a3817387418173605287415031a940984087a390a38493a98352738173a0738073847154715371a341a940984084a7a67587a38493a983a07387a175a1a471a3419840)) = box27686_31_gram485_run0 := by decide +kernel

private def box27686_31_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram485_run0.bind (run row27686Orientation.signs 24 0x9783817387a1817387a18741817387a1817387a18741817387a18741b39898a3817387a1817387a18741a94090a38173))).map Grid.toRows)
private def box27686_31_gram485_run32 : Option (Grid 12) := box27686_31_gram485_run32Rows.map Grid.ofRows
private theorem box27686_31_gram485_run32_eq : (box27686_31_gram485_run0.bind (run row27686Orientation.signs 24 0x9783817387a1817387a18741817387a1817387a18741817387a18741b39898a3817387a1817387a18741a94090a38173)) = box27686_31_gram485_run32 := by decide +kernel

private theorem box27686_31_gram485_run : box27686_31_gram483_right.bind (run row27686Orientation.signs 56 0x9783817387a1817387a18741817387a1817387a18741817387a18741b39898a3817387a1817387a18741a94090a3817387418173605287415031a940984087a390a38493a98352738173a0738073847154715371a341a940984084a7a67587a38493a983a07387a175a1a471a3419840) = box27686_31_gram485_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x9783817387a1817387a18741817387a1817387a18741817387a18741b39898a3817387a1817387a18741a94090a3817387418173605287415031a940984087a390a38493a98352738173a0738073847154715371a341a940984084a7a67587a38493a983a07387a175a1a471a3419840 box27686_31_gram485_run0_eq (box27686_31_gram485_run32_eq)

private def box27686_31_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram485_run32 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram485_left : Option (Grid 12) := box27686_31_gram485_leftRows.map Grid.ofRows
private theorem box27686_31_gram485_left_eq : splitChild? row27686Orientation.signs box27686_31_gram485_run32 0 0 3 7 (16378429726693) false = box27686_31_gram485_left := by decide +kernel

private def box27686_31_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram485_run32 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram485_right : Option (Grid 12) := box27686_31_gram485_rightRows.map Grid.ofRows
private theorem box27686_31_gram485_right_eq : splitChild? row27686Orientation.signs box27686_31_gram485_run32 0 0 3 7 (16378429726693) true = box27686_31_gram485_right := by decide +kernel

private def box27686_31_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram485_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a5957498a3978395738073a653635287a196718621a940974061a5917490a3a98397838273527381732173a073a653765363528741a3413270632087a3849352738173a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram486_run0 : Option (Grid 12) := box27686_31_gram486_run0Rows.map Grid.ofRows
private theorem box27686_31_gram486_run0_eq : (box27686_31_gram485_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a5957498a3978395738073a653635287a196718621a940974061a5917490a3a98397838273527381732173a073a653765363528741a3413270632087a3849352738173a3715371437170313270)) = box27686_31_gram486_run0 := by decide +kernel

private def box27686_31_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram486_run0.bind (run row27686Orientation.signs 17 0x608280726072768160818261862186b996b896a561a5957498a3978395738073a653))).map Grid.toRows)
private def box27686_31_gram486_run32 : Option (Grid 12) := box27686_31_gram486_run32Rows.map Grid.ofRows
private theorem box27686_31_gram486_run32_eq : (box27686_31_gram486_run0.bind (run row27686Orientation.signs 17 0x608280726072768160818261862186b996b896a561a5957498a3978395738073a653)) = box27686_31_gram486_run32 := by decide +kernel

private theorem box27686_31_gram486_run : box27686_31_gram485_left.bind (run row27686Orientation.signs 49 0x608280726072768160818261862186b996b896a561a5957498a3978395738073a653635287a196718621a940974061a5917490a3a98397838273527381732173a073a653765363528741a3413270632087a3849352738173a3715371437170313270) = box27686_31_gram486_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x608280726072768160818261862186b996b896a561a5957498a3978395738073a653635287a196718621a940974061a5917490a3a98397838273527381732173a073a653765363528741a3413270632087a3849352738173a3715371437170313270 box27686_31_gram486_run0_eq (box27686_31_gram486_run32_eq)

def box27686_31_gram486 : Tree 12 := .close 49 0x608280726072768160818261862186b996b896a561a5957498a3978395738073a653635287a196718621a940974061a5917490a3a98397838273527381732173a073a653765363528741a3413270632087a3849352738173a3715371437170313270
private theorem box27686_31_gram486_checked : box27686_31_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram485_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram486_run (by decide +kernel)

private def box27686_31_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram485_right.bind (run row27686Orientation.signs 32 0x81626152826186b996b852b696a561a5957496a397839873b5739573b27382738173a653b792635287a1973186216320b398b785b265b794917498a392a39783b5738573a27382735273817321736152b781857187413270a940b398b198b794917498a387a390a38493b193a98397835273917381732173a073914387a1a3716371437170313270))).map Grid.toRows)
private def box27686_31_gram487_run0 : Option (Grid 12) := box27686_31_gram487_run0Rows.map Grid.ofRows
private theorem box27686_31_gram487_run0_eq : (box27686_31_gram485_right.bind (run row27686Orientation.signs 32 0x81626152826186b996b852b696a561a5957496a397839873b5739573b27382738173a653b792635287a1973186216320b398b785b265b794917498a392a39783b5738573a27382735273817321736152b781857187413270a940b398b198b794917498a387a390a38493b193a98397835273917381732173a073914387a1a3716371437170313270)) = box27686_31_gram487_run0 := by decide +kernel

private def box27686_31_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram487_run0.bind (run row27686Orientation.signs 32 0x81626152826186b996b852b696a561a5957496a397839873b5739573b27382738173a653b792635287a1973186216320b398b785b265b794917498a392a39783b5738573a2738273))).map Grid.toRows)
private def box27686_31_gram487_run32 : Option (Grid 12) := box27686_31_gram487_run32Rows.map Grid.ofRows
private theorem box27686_31_gram487_run32_eq : (box27686_31_gram487_run0.bind (run row27686Orientation.signs 32 0x81626152826186b996b852b696a561a5957496a397839873b5739573b27382738173a653b792635287a1973186216320b398b785b265b794917498a392a39783b5738573a2738273)) = box27686_31_gram487_run32 := by decide +kernel

private def box27686_31_gram487_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram487_run32.bind (run row27686Orientation.signs 4 0x81626152826186b9))).map Grid.toRows)
private def box27686_31_gram487_run64 : Option (Grid 12) := box27686_31_gram487_run64Rows.map Grid.ofRows
private theorem box27686_31_gram487_run64_eq : (box27686_31_gram487_run32.bind (run row27686Orientation.signs 4 0x81626152826186b9)) = box27686_31_gram487_run64 := by decide +kernel

private theorem box27686_31_gram487_run : box27686_31_gram485_right.bind (run row27686Orientation.signs 68 0x81626152826186b996b852b696a561a5957496a397839873b5739573b27382738173a653b792635287a1973186216320b398b785b265b794917498a392a39783b5738573a27382735273817321736152b781857187413270a940b398b198b794917498a387a390a38493b193a98397835273917381732173a073914387a1a3716371437170313270) = box27686_31_gram487_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x81626152826186b996b852b696a561a5957496a397839873b5739573b27382738173a653b792635287a1973186216320b398b785b265b794917498a392a39783b5738573a27382735273817321736152b781857187413270a940b398b198b794917498a387a390a38493b193a98397835273917381732173a073914387a1a3716371437170313270 box27686_31_gram487_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x81626152826186b996b852b696a561a5957496a397839873b5739573b27382738173a653b792635287a1973186216320b398b785b265b794917498a392a39783b5738573a2738273 box27686_31_gram487_run32_eq (box27686_31_gram487_run64_eq))

def box27686_31_gram487 : Tree 12 := .close 68 0x81626152826186b996b852b696a561a5957496a397839873b5739573b27382738173a653b792635287a1973186216320b398b785b265b794917498a392a39783b5738573a27382735273817321736152b781857187413270a940b398b198b794917498a387a390a38493b193a98397835273917381732173a073914387a1a3716371437170313270
private theorem box27686_31_gram487_checked : box27686_31_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram485_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram487_run (by decide +kernel)

def box27686_31_gram485 : Tree 12 := .split 56 0x9783817387a1817387a18741817387a1817387a18741817387a18741b39898a3817387a1817387a18741a94090a3817387418173605287415031a940984087a390a38493a98352738173a0738073847154715371a341a940984084a7a67587a38493a983a07387a175a1a471a3419840 3 7 (16378429726693) box27686_31_gram486 box27686_31_gram487
private theorem box27686_31_gram485_checked : box27686_31_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram483_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram485_run box27686_31_gram485_left_eq box27686_31_gram485_right_eq box27686_31_gram486_checked box27686_31_gram487_checked

def box27686_31_gram483 : Tree 12 := .split 16 0x849384738173807387a39871a34197314031327087a39143a471a37143717031 1 10 (108857933793623) box27686_31_gram484 box27686_31_gram485
private theorem box27686_31_gram483_checked : box27686_31_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram481_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram483_run box27686_31_gram483_left_eq box27686_31_gram483_right_eq box27686_31_gram484_checked box27686_31_gram485_checked

def box27686_31_gram481 : Tree 12 := .split 2 0x92303270 1 7 (-86448839603444) box27686_31_gram482 box27686_31_gram483
private theorem box27686_31_gram481_checked : box27686_31_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram471_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram481_run box27686_31_gram481_left_eq box27686_31_gram481_right_eq box27686_31_gram482_checked box27686_31_gram483_checked

def box27686_31_gram471 : Tree 12 := .split 3 0x43a7a471a371 3 7 (10520234941155) box27686_31_gram472 box27686_31_gram481
private theorem box27686_31_gram471_checked : box27686_31_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram467_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram471_run box27686_31_gram471_left_eq box27686_31_gram471_right_eq box27686_31_gram472_checked box27686_31_gram481_checked

def box27686_31_gram467 : Tree 12 := .split 1 0x7031 1 10 (97653386698533) box27686_31_gram468 box27686_31_gram471
theorem box27686_31_gram467_checked : box27686_31_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram455_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram467_run box27686_31_gram467_left_eq box27686_31_gram467_right_eq box27686_31_gram468_checked box27686_31_gram471_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
