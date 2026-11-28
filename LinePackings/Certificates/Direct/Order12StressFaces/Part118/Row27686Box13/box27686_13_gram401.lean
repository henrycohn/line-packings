module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram400_left.bind (run row27686Orientation.signs 11 0x981080a39143a3714371a931a0319230437575a371a3))).map Grid.toRows)
private def box27686_13_gram401_run0 : Option (Grid 12) := box27686_13_gram401_run0Rows.map Grid.ofRows
private theorem box27686_13_gram401_run0_eq : (box27686_13_gram400_left.bind (run row27686Orientation.signs 11 0x981080a39143a3714371a931a0319230437575a371a3)) = box27686_13_gram401_run0 := by decide +kernel

private theorem box27686_13_gram401_run : box27686_13_gram400_left.bind (run row27686Orientation.signs 11 0x981080a39143a3714371a931a0319230437575a371a3) = box27686_13_gram401_run0 :=
  box27686_13_gram401_run0_eq

private def box27686_13_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram401_run0 0 0 1 10 (175559487699170) false).map Grid.toRows)
private def box27686_13_gram401_left : Option (Grid 12) := box27686_13_gram401_leftRows.map Grid.ofRows
private theorem box27686_13_gram401_left_eq : splitChild? row27686Orientation.signs box27686_13_gram401_run0 0 0 1 10 (175559487699170) false = box27686_13_gram401_left := by decide +kernel

private def box27686_13_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram401_run0 0 0 1 10 (175559487699170) true).map Grid.toRows)
private def box27686_13_gram401_right : Option (Grid 12) := box27686_13_gram401_rightRows.map Grid.ofRows
private theorem box27686_13_gram401_right_eq : splitChild? row27686Orientation.signs box27686_13_gram401_run0 0 0 1 10 (175559487699170) true = box27686_13_gram401_right := by decide +kernel

private def box27686_13_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram401_left.bind (run row27686Orientation.signs 6 0xa031a34184a787a387a1a471))).map Grid.toRows)
private def box27686_13_gram402_run0 : Option (Grid 12) := box27686_13_gram402_run0Rows.map Grid.ofRows
private theorem box27686_13_gram402_run0_eq : (box27686_13_gram401_left.bind (run row27686Orientation.signs 6 0xa031a34184a787a387a1a471)) = box27686_13_gram402_run0 := by decide +kernel

private theorem box27686_13_gram402_run : box27686_13_gram401_left.bind (run row27686Orientation.signs 6 0xa031a34184a787a387a1a471) = box27686_13_gram402_run0 :=
  box27686_13_gram402_run0_eq

private def box27686_13_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram402_run0 0 0 1 7 (-98836871943835) false).map Grid.toRows)
private def box27686_13_gram402_left : Option (Grid 12) := box27686_13_gram402_leftRows.map Grid.ofRows
private theorem box27686_13_gram402_left_eq : splitChild? row27686Orientation.signs box27686_13_gram402_run0 0 0 1 7 (-98836871943835) false = box27686_13_gram402_left := by decide +kernel

private def box27686_13_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram402_run0 0 0 1 7 (-98836871943835) true).map Grid.toRows)
private def box27686_13_gram402_right : Option (Grid 12) := box27686_13_gram402_rightRows.map Grid.ofRows
private theorem box27686_13_gram402_right_eq : splitChild? row27686Orientation.signs box27686_13_gram402_run0 0 0 1 7 (-98836871943835) true = box27686_13_gram402_right := by decide +kernel

private def box27686_13_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram402_left.bind (run row27686Orientation.signs 19 0x974097a370314031a940984087a380a38493a983a073807375a1a4718471a371437173417031))).map Grid.toRows)
private def box27686_13_gram403_run0 : Option (Grid 12) := box27686_13_gram403_run0Rows.map Grid.ofRows
private theorem box27686_13_gram403_run0_eq : (box27686_13_gram402_left.bind (run row27686Orientation.signs 19 0x974097a370314031a940984087a380a38493a983a073807375a1a4718471a371437173417031)) = box27686_13_gram403_run0 := by decide +kernel

private theorem box27686_13_gram403_run : box27686_13_gram402_left.bind (run row27686Orientation.signs 19 0x974097a370314031a940984087a380a38493a983a073807375a1a4718471a371437173417031) = box27686_13_gram403_run0 :=
  box27686_13_gram403_run0_eq

private def box27686_13_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram403_run0 0 0 3 7 (-20856109803004) false).map Grid.toRows)
private def box27686_13_gram403_left : Option (Grid 12) := box27686_13_gram403_leftRows.map Grid.ofRows
private theorem box27686_13_gram403_left_eq : splitChild? row27686Orientation.signs box27686_13_gram403_run0 0 0 3 7 (-20856109803004) false = box27686_13_gram403_left := by decide +kernel

private def box27686_13_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram403_run0 0 0 3 7 (-20856109803004) true).map Grid.toRows)
private def box27686_13_gram403_right : Option (Grid 12) := box27686_13_gram403_rightRows.map Grid.ofRows
private theorem box27686_13_gram403_right_eq : splitChild? row27686Orientation.signs box27686_13_gram403_run0 0 0 3 7 (-20856109803004) true = box27686_13_gram403_right := by decide +kernel

private def box27686_13_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram403_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a273527332a0b398b794b78397839873974087a38793a273a073a371537170313270))).map Grid.toRows)
private def box27686_13_gram404_run0 : Option (Grid 12) := box27686_13_gram404_run0Rows.map Grid.ofRows
private theorem box27686_13_gram404_run0_eq : (box27686_13_gram403_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a273527332a0b398b794b78397839873974087a38793a273a073a371537170313270)) = box27686_13_gram404_run0 := by decide +kernel

private theorem box27686_13_gram404_run : box27686_13_gram403_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573a273527332a0b398b794b78397839873974087a38793a273a073a371537170313270) = box27686_13_gram404_run0 :=
  box27686_13_gram404_run0_eq

def box27686_13_gram404 : Tree 12 := .close 20 0x52b6b2a3b573a273527332a0b398b794b78397839873974087a38793a273a073a371537170313270
private theorem box27686_13_gram404_checked : box27686_13_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram403_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram404_run (by decide +kernel)

private def box27686_13_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram403_right.bind (run row27686Orientation.signs 32 0xb2535372b562b352b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a390a387939873a37153717031))).map Grid.toRows)
private def box27686_13_gram405_run0 : Option (Grid 12) := box27686_13_gram405_run0Rows.map Grid.ofRows
private theorem box27686_13_gram405_run0_eq : (box27686_13_gram403_right.bind (run row27686Orientation.signs 32 0xb2535372b562b352b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a390a387939873a37153717031)) = box27686_13_gram405_run0 := by decide +kernel

private def box27686_13_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram405_run0.bind (run row27686Orientation.signs 2 0xb2535372))).map Grid.toRows)
private def box27686_13_gram405_run32 : Option (Grid 12) := box27686_13_gram405_run32Rows.map Grid.ofRows
private theorem box27686_13_gram405_run32_eq : (box27686_13_gram405_run0.bind (run row27686Orientation.signs 2 0xb2535372)) = box27686_13_gram405_run32 := by decide +kernel

private theorem box27686_13_gram405_run : box27686_13_gram403_right.bind (run row27686Orientation.signs 34 0xb2535372b562b352b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a390a387939873a37153717031) = box27686_13_gram405_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb2535372b562b352b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a390a387939873a37153717031 box27686_13_gram405_run0_eq (box27686_13_gram405_run32_eq)

def box27686_13_gram405 : Tree 12 := .close 34 0xb2535372b562b352b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a273527391738173327097409140b39887a390a387939873a37153717031
private theorem box27686_13_gram405_checked : box27686_13_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram403_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram405_run (by decide +kernel)

def box27686_13_gram403 : Tree 12 := .split 19 0x974097a370314031a940984087a380a38493a983a073807375a1a4718471a371437173417031 3 7 (-20856109803004) box27686_13_gram404 box27686_13_gram405
private theorem box27686_13_gram403_checked : box27686_13_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram402_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram403_run box27686_13_gram403_left_eq box27686_13_gram403_right_eq box27686_13_gram404_checked box27686_13_gram405_checked

private def box27686_13_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram402_right.bind (run row27686Orientation.signs 32 0xa67592a3a273a653605276325273635232a0a273527392a032a0a9409840632090a380a350a3a2736052a03132a0a940974087a390a3a2735273a0738471a37164519741a0317031503140313270a94061a59143a07275a173a1a471a371537143717031))).map Grid.toRows)
private def box27686_13_gram406_run0 : Option (Grid 12) := box27686_13_gram406_run0Rows.map Grid.ofRows
private theorem box27686_13_gram406_run0_eq : (box27686_13_gram402_right.bind (run row27686Orientation.signs 32 0xa67592a3a273a653605276325273635232a0a273527392a032a0a9409840632090a380a350a3a2736052a03132a0a940974087a390a3a2735273a0738471a37164519741a0317031503140313270a94061a59143a07275a173a1a471a371537143717031)) = box27686_13_gram406_run0 := by decide +kernel

private def box27686_13_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram406_run0.bind (run row27686Orientation.signs 18 0xa67592a3a273a653605276325273635232a0a273527392a032a0a9409840632090a380a3))).map Grid.toRows)
private def box27686_13_gram406_run32 : Option (Grid 12) := box27686_13_gram406_run32Rows.map Grid.ofRows
private theorem box27686_13_gram406_run32_eq : (box27686_13_gram406_run0.bind (run row27686Orientation.signs 18 0xa67592a3a273a653605276325273635232a0a273527392a032a0a9409840632090a380a3)) = box27686_13_gram406_run32 := by decide +kernel

private theorem box27686_13_gram406_run : box27686_13_gram402_right.bind (run row27686Orientation.signs 50 0xa67592a3a273a653605276325273635232a0a273527392a032a0a9409840632090a380a350a3a2736052a03132a0a940974087a390a3a2735273a0738471a37164519741a0317031503140313270a94061a59143a07275a173a1a471a371537143717031) = box27686_13_gram406_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa67592a3a273a653605276325273635232a0a273527392a032a0a9409840632090a380a350a3a2736052a03132a0a940974087a390a3a2735273a0738471a37164519741a0317031503140313270a94061a59143a07275a173a1a471a371537143717031 box27686_13_gram406_run0_eq (box27686_13_gram406_run32_eq)

private def box27686_13_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram406_run32 0 0 3 7 (-20141199030573) false).map Grid.toRows)
private def box27686_13_gram406_left : Option (Grid 12) := box27686_13_gram406_leftRows.map Grid.ofRows
private theorem box27686_13_gram406_left_eq : splitChild? row27686Orientation.signs box27686_13_gram406_run32 0 0 3 7 (-20141199030573) false = box27686_13_gram406_left := by decide +kernel

private def box27686_13_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram406_run32 0 0 3 7 (-20141199030573) true).map Grid.toRows)
private def box27686_13_gram406_right : Option (Grid 12) := box27686_13_gram406_rightRows.map Grid.ofRows
private theorem box27686_13_gram406_right_eq : splitChild? row27686Orientation.signs box27686_13_gram406_run32 0 0 3 7 (-20141199030573) true = box27686_13_gram406_right := by decide +kernel

private def box27686_13_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram406_left.bind (run row27686Orientation.signs 32 0x549395629652957154715371437173419731962192a0a9409740914061a5a67575a352a371a321a390a370a3a273a1732173a073a653914395626352a37153714371703196a0))).map Grid.toRows)
private def box27686_13_gram407_run0 : Option (Grid 12) := box27686_13_gram407_run0Rows.map Grid.ofRows
private theorem box27686_13_gram407_run0_eq : (box27686_13_gram406_left.bind (run row27686Orientation.signs 32 0x549395629652957154715371437173419731962192a0a9409740914061a5a67575a352a371a321a390a370a3a273a1732173a073a653914395626352a37153714371703196a0)) = box27686_13_gram407_run0 := by decide +kernel

private def box27686_13_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram407_run0.bind (run row27686Orientation.signs 3 0x549395629652))).map Grid.toRows)
private def box27686_13_gram407_run32 : Option (Grid 12) := box27686_13_gram407_run32Rows.map Grid.ofRows
private theorem box27686_13_gram407_run32_eq : (box27686_13_gram407_run0.bind (run row27686Orientation.signs 3 0x549395629652)) = box27686_13_gram407_run32 := by decide +kernel

private theorem box27686_13_gram407_run : box27686_13_gram406_left.bind (run row27686Orientation.signs 35 0x549395629652957154715371437173419731962192a0a9409740914061a5a67575a352a371a321a390a370a3a273a1732173a073a653914395626352a37153714371703196a0) = box27686_13_gram407_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x549395629652957154715371437173419731962192a0a9409740914061a5a67575a352a371a321a390a370a3a273a1732173a073a653914395626352a37153714371703196a0 box27686_13_gram407_run0_eq (box27686_13_gram407_run32_eq)

def box27686_13_gram407 : Tree 12 := .close 35 0x549395629652957154715371437173419731962192a0a9409740914061a5a67575a352a371a321a390a370a3a273a1732173a073a653914395626352a37153714371703196a0
private theorem box27686_13_gram407_checked : box27686_13_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram406_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram407_run (by decide +kernel)

private def box27686_13_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram406_right.bind (run row27686Orientation.signs 32 0x64a0a6906490a9606450a940a620961060a996b898b661a5a67590a350a39873a273a6536352605276325471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0))).map Grid.toRows)
private def box27686_13_gram408_run0 : Option (Grid 12) := box27686_13_gram408_run0Rows.map Grid.ofRows
private theorem box27686_13_gram408_run0_eq : (box27686_13_gram406_right.bind (run row27686Orientation.signs 32 0x64a0a6906490a9606450a940a620961060a996b898b661a5a67590a350a39873a273a6536352605276325471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0)) = box27686_13_gram408_run0 := by decide +kernel

private def box27686_13_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram408_run0.bind (run row27686Orientation.signs 18 0x64a0a6906490a9606450a940a620961060a996b898b661a5a67590a350a39873a273a653))).map Grid.toRows)
private def box27686_13_gram408_run32 : Option (Grid 12) := box27686_13_gram408_run32Rows.map Grid.ofRows
private theorem box27686_13_gram408_run32_eq : (box27686_13_gram408_run0.bind (run row27686Orientation.signs 18 0x64a0a6906490a9606450a940a620961060a996b898b661a5a67590a350a39873a273a653)) = box27686_13_gram408_run32 := by decide +kernel

private theorem box27686_13_gram408_run : box27686_13_gram406_right.bind (run row27686Orientation.signs 50 0x64a0a6906490a9606450a940a620961060a996b898b661a5a67590a350a39873a273a6536352605276325471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0) = box27686_13_gram408_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x64a0a6906490a9606450a940a620961060a996b898b661a5a67590a350a39873a273a6536352605276325471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0 box27686_13_gram408_run0_eq (box27686_13_gram408_run32_eq)

def box27686_13_gram408 : Tree 12 := .close 50 0x64a0a6906490a9606450a940a620961060a996b898b661a5a67590a350a39873a273a6536352605276325471a031862196a032a0a940974086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0
private theorem box27686_13_gram408_checked : box27686_13_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram406_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram408_run (by decide +kernel)

def box27686_13_gram406 : Tree 12 := .split 50 0xa67592a3a273a653605276325273635232a0a273527392a032a0a9409840632090a380a350a3a2736052a03132a0a940974087a390a3a2735273a0738471a37164519741a0317031503140313270a94061a59143a07275a173a1a471a371537143717031 3 7 (-20141199030573) box27686_13_gram407 box27686_13_gram408
private theorem box27686_13_gram406_checked : box27686_13_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram402_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram406_run box27686_13_gram406_left_eq box27686_13_gram406_right_eq box27686_13_gram407_checked box27686_13_gram408_checked

def box27686_13_gram402 : Tree 12 := .split 6 0xa031a34184a787a387a1a471 1 7 (-98836871943835) box27686_13_gram403 box27686_13_gram406
private theorem box27686_13_gram402_checked : box27686_13_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram401_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram402_run box27686_13_gram402_left_eq box27686_13_gram402_right_eq box27686_13_gram403_checked box27686_13_gram406_checked

private def box27686_13_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram401_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_13_gram409_run0 : Option (Grid 12) := box27686_13_gram409_run0Rows.map Grid.ofRows
private theorem box27686_13_gram409_run0_eq : (box27686_13_gram401_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_13_gram409_run0 := by decide +kernel

private theorem box27686_13_gram409_run : box27686_13_gram401_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_13_gram409_run0 :=
  box27686_13_gram409_run0_eq

def box27686_13_gram409 : Tree 12 := .close 1 0xa531
private theorem box27686_13_gram409_checked : box27686_13_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram401_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram409_run (by decide +kernel)

def box27686_13_gram401 : Tree 12 := .split 11 0x981080a39143a3714371a931a0319230437575a371a3 1 10 (175559487699170) box27686_13_gram402 box27686_13_gram409
theorem box27686_13_gram401_checked : box27686_13_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram400_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram401_run box27686_13_gram401_left_eq box27686_13_gram401_right_eq box27686_13_gram402_checked box27686_13_gram409_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
