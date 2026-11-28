module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram396_left.bind (run row27686Orientation.signs 13 0x981080a3807391434371a931a03170319230437575a371a3a173))).map Grid.toRows)
private def box27686_12_gram397_run0 : Option (Grid 12) := box27686_12_gram397_run0Rows.map Grid.ofRows
private theorem box27686_12_gram397_run0_eq : (box27686_12_gram396_left.bind (run row27686Orientation.signs 13 0x981080a3807391434371a931a03170319230437575a371a3a173)) = box27686_12_gram397_run0 := by decide +kernel

private theorem box27686_12_gram397_run : box27686_12_gram396_left.bind (run row27686Orientation.signs 13 0x981080a3807391434371a931a03170319230437575a371a3a173) = box27686_12_gram397_run0 :=
  box27686_12_gram397_run0_eq

private def box27686_12_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram397_run0 0 0 1 10 (175786332415739) false).map Grid.toRows)
private def box27686_12_gram397_left : Option (Grid 12) := box27686_12_gram397_leftRows.map Grid.ofRows
private theorem box27686_12_gram397_left_eq : splitChild? row27686Orientation.signs box27686_12_gram397_run0 0 0 1 10 (175786332415739) false = box27686_12_gram397_left := by decide +kernel

private def box27686_12_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram397_run0 0 0 1 10 (175786332415739) true).map Grid.toRows)
private def box27686_12_gram397_right : Option (Grid 12) := box27686_12_gram397_rightRows.map Grid.ofRows
private theorem box27686_12_gram397_right_eq : splitChild? row27686Orientation.signs box27686_12_gram397_run0 0 0 1 10 (175786332415739) true = box27686_12_gram397_right := by decide +kernel

private def box27686_12_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram397_left.bind (run row27686Orientation.signs 7 0xa031a34184a787a387a1a471a341))).map Grid.toRows)
private def box27686_12_gram398_run0 : Option (Grid 12) := box27686_12_gram398_run0Rows.map Grid.ofRows
private theorem box27686_12_gram398_run0_eq : (box27686_12_gram397_left.bind (run row27686Orientation.signs 7 0xa031a34184a787a387a1a471a341)) = box27686_12_gram398_run0 := by decide +kernel

private theorem box27686_12_gram398_run : box27686_12_gram397_left.bind (run row27686Orientation.signs 7 0xa031a34184a787a387a1a471a341) = box27686_12_gram398_run0 :=
  box27686_12_gram398_run0_eq

private def box27686_12_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram398_run0 0 0 1 7 (-97757781748215) false).map Grid.toRows)
private def box27686_12_gram398_left : Option (Grid 12) := box27686_12_gram398_leftRows.map Grid.ofRows
private theorem box27686_12_gram398_left_eq : splitChild? row27686Orientation.signs box27686_12_gram398_run0 0 0 1 7 (-97757781748215) false = box27686_12_gram398_left := by decide +kernel

private def box27686_12_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram398_run0 0 0 1 7 (-97757781748215) true).map Grid.toRows)
private def box27686_12_gram398_right : Option (Grid 12) := box27686_12_gram398_rightRows.map Grid.ofRows
private theorem box27686_12_gram398_right_eq : splitChild? row27686Orientation.signs box27686_12_gram398_run0 0 0 1 7 (-97757781748215) true = box27686_12_gram398_right := by decide +kernel

private def box27686_12_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram398_left.bind (run row27686Orientation.signs 19 0x974097a387a3a34170314031a940984080a38493a983a073807375a1a4718471a37143717341))).map Grid.toRows)
private def box27686_12_gram399_run0 : Option (Grid 12) := box27686_12_gram399_run0Rows.map Grid.ofRows
private theorem box27686_12_gram399_run0_eq : (box27686_12_gram398_left.bind (run row27686Orientation.signs 19 0x974097a387a3a34170314031a940984080a38493a983a073807375a1a4718471a37143717341)) = box27686_12_gram399_run0 := by decide +kernel

private theorem box27686_12_gram399_run : box27686_12_gram398_left.bind (run row27686Orientation.signs 19 0x974097a387a3a34170314031a940984080a38493a983a073807375a1a4718471a37143717341) = box27686_12_gram399_run0 :=
  box27686_12_gram399_run0_eq

private def box27686_12_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram399_run0 0 0 3 7 (-21053235603194) false).map Grid.toRows)
private def box27686_12_gram399_left : Option (Grid 12) := box27686_12_gram399_leftRows.map Grid.ofRows
private theorem box27686_12_gram399_left_eq : splitChild? row27686Orientation.signs box27686_12_gram399_run0 0 0 3 7 (-21053235603194) false = box27686_12_gram399_left := by decide +kernel

private def box27686_12_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram399_run0 0 0 3 7 (-21053235603194) true).map Grid.toRows)
private def box27686_12_gram399_right : Option (Grid 12) := box27686_12_gram399_rightRows.map Grid.ofRows
private theorem box27686_12_gram399_right_eq : splitChild? row27686Orientation.signs box27686_12_gram399_run0 0 0 3 7 (-21053235603194) true = box27686_12_gram399_right := by decide +kernel

private def box27686_12_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram399_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b398b794b7839783987352733270974087a38793a37153717031))).map Grid.toRows)
private def box27686_12_gram400_run0 : Option (Grid 12) := box27686_12_gram400_run0Rows.map Grid.ofRows
private theorem box27686_12_gram400_run0_eq : (box27686_12_gram399_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b398b794b7839783987352733270974087a38793a37153717031)) = box27686_12_gram400_run0 := by decide +kernel

private theorem box27686_12_gram400_run : box27686_12_gram399_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b398b794b7839783987352733270974087a38793a37153717031) = box27686_12_gram400_run0 :=
  box27686_12_gram400_run0_eq

def box27686_12_gram400 : Tree 12 := .close 17 0x52b6b2a3b573a273b398b794b7839783987352733270974087a38793a37153717031
private theorem box27686_12_gram400_checked : box27686_12_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram399_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram400_run (by decide +kernel)

private def box27686_12_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram399_right.bind (run row27686Orientation.signs 28 0x53a2537252b6b2a3b573ba81b781b7a8b398b1988793b193ba839873a273527391738173537132709740b39887a390a387939873a3717031))).map Grid.toRows)
private def box27686_12_gram401_run0 : Option (Grid 12) := box27686_12_gram401_run0Rows.map Grid.ofRows
private theorem box27686_12_gram401_run0_eq : (box27686_12_gram399_right.bind (run row27686Orientation.signs 28 0x53a2537252b6b2a3b573ba81b781b7a8b398b1988793b193ba839873a273527391738173537132709740b39887a390a387939873a3717031)) = box27686_12_gram401_run0 := by decide +kernel

private theorem box27686_12_gram401_run : box27686_12_gram399_right.bind (run row27686Orientation.signs 28 0x53a2537252b6b2a3b573ba81b781b7a8b398b1988793b193ba839873a273527391738173537132709740b39887a390a387939873a3717031) = box27686_12_gram401_run0 :=
  box27686_12_gram401_run0_eq

def box27686_12_gram401 : Tree 12 := .close 28 0x53a2537252b6b2a3b573ba81b781b7a8b398b1988793b193ba839873a273527391738173537132709740b39887a390a387939873a3717031
private theorem box27686_12_gram401_checked : box27686_12_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram399_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram401_run (by decide +kernel)

def box27686_12_gram399 : Tree 12 := .split 19 0x974097a387a3a34170314031a940984080a38493a983a073807375a1a4718471a37143717341 3 7 (-21053235603194) box27686_12_gram400 box27686_12_gram401
private theorem box27686_12_gram399_checked : box27686_12_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram398_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram399_run box27686_12_gram399_left_eq box27686_12_gram399_right_eq box27686_12_gram400_checked box27686_12_gram401_checked

private def box27686_12_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram398_right.bind (run row27686Orientation.signs 32 0xa67592a360527632a2735273a653635232a0a273527332a090a3a27332a0a940b79490a3a273973132a0a94098409140632090a350a3b783a273605287a18471a03132a0a940974087a375a381a390a3a2735273a073a3719741a0317031503140313270a940a9839143a07275a173a1a471a371537143717031))).map Grid.toRows)
private def box27686_12_gram402_run0 : Option (Grid 12) := box27686_12_gram402_run0Rows.map Grid.ofRows
private theorem box27686_12_gram402_run0_eq : (box27686_12_gram398_right.bind (run row27686Orientation.signs 32 0xa67592a360527632a2735273a653635232a0a273527332a090a3a27332a0a940b79490a3a273973132a0a94098409140632090a350a3b783a273605287a18471a03132a0a940974087a375a381a390a3a2735273a073a3719741a0317031503140313270a940a9839143a07275a173a1a471a371537143717031)) = box27686_12_gram402_run0 := by decide +kernel

private def box27686_12_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram402_run0.bind (run row27686Orientation.signs 29 0xa67592a360527632a2735273a653635232a0a273527332a090a3a27332a0a940b79490a3a273973132a0a94098409140632090a350a3b783a273))).map Grid.toRows)
private def box27686_12_gram402_run32 : Option (Grid 12) := box27686_12_gram402_run32Rows.map Grid.ofRows
private theorem box27686_12_gram402_run32_eq : (box27686_12_gram402_run0.bind (run row27686Orientation.signs 29 0xa67592a360527632a2735273a653635232a0a273527332a090a3a27332a0a940b79490a3a273973132a0a94098409140632090a350a3b783a273)) = box27686_12_gram402_run32 := by decide +kernel

private theorem box27686_12_gram402_run : box27686_12_gram398_right.bind (run row27686Orientation.signs 61 0xa67592a360527632a2735273a653635232a0a273527332a090a3a27332a0a940b79490a3a273973132a0a94098409140632090a350a3b783a273605287a18471a03132a0a940974087a375a381a390a3a2735273a073a3719741a0317031503140313270a940a9839143a07275a173a1a471a371537143717031) = box27686_12_gram402_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa67592a360527632a2735273a653635232a0a273527332a090a3a27332a0a940b79490a3a273973132a0a94098409140632090a350a3b783a273605287a18471a03132a0a940974087a375a381a390a3a2735273a073a3719741a0317031503140313270a940a9839143a07275a173a1a471a371537143717031 box27686_12_gram402_run0_eq (box27686_12_gram402_run32_eq)

private def box27686_12_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram402_run32 0 0 3 7 (-21037184873109) false).map Grid.toRows)
private def box27686_12_gram402_left : Option (Grid 12) := box27686_12_gram402_leftRows.map Grid.ofRows
private theorem box27686_12_gram402_left_eq : splitChild? row27686Orientation.signs box27686_12_gram402_run32 0 0 3 7 (-21037184873109) false = box27686_12_gram402_left := by decide +kernel

private def box27686_12_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram402_run32 0 0 3 7 (-21037184873109) true).map Grid.toRows)
private def box27686_12_gram402_right : Option (Grid 12) := box27686_12_gram402_rightRows.map Grid.ofRows
private theorem box27686_12_gram402_right_eq : splitChild? row27686Orientation.signs box27686_12_gram402_run32 0 0 3 7 (-21037184873109) true = box27686_12_gram402_right := by decide +kernel

private def box27686_12_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram402_left.bind (run row27686Orientation.signs 32 0x549395629652957154715371437173419731962196a092a0a940974095b661a5a67575a352a371a321a390a370a3b573a273a1732173a073a6539143956263527632a37153714371703196a0))).map Grid.toRows)
private def box27686_12_gram403_run0 : Option (Grid 12) := box27686_12_gram403_run0Rows.map Grid.ofRows
private theorem box27686_12_gram403_run0_eq : (box27686_12_gram402_left.bind (run row27686Orientation.signs 32 0x549395629652957154715371437173419731962196a092a0a940974095b661a5a67575a352a371a321a390a370a3b573a273a1732173a073a6539143956263527632a37153714371703196a0)) = box27686_12_gram403_run0 := by decide +kernel

private def box27686_12_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram403_run0.bind (run row27686Orientation.signs 6 0x549395629652957154715371))).map Grid.toRows)
private def box27686_12_gram403_run32 : Option (Grid 12) := box27686_12_gram403_run32Rows.map Grid.ofRows
private theorem box27686_12_gram403_run32_eq : (box27686_12_gram403_run0.bind (run row27686Orientation.signs 6 0x549395629652957154715371)) = box27686_12_gram403_run32 := by decide +kernel

private theorem box27686_12_gram403_run : box27686_12_gram402_left.bind (run row27686Orientation.signs 38 0x549395629652957154715371437173419731962196a092a0a940974095b661a5a67575a352a371a321a390a370a3b573a273a1732173a073a6539143956263527632a37153714371703196a0) = box27686_12_gram403_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x549395629652957154715371437173419731962196a092a0a940974095b661a5a67575a352a371a321a390a370a3b573a273a1732173a073a6539143956263527632a37153714371703196a0 box27686_12_gram403_run0_eq (box27686_12_gram403_run32_eq)

def box27686_12_gram403 : Tree 12 := .close 38 0x549395629652957154715371437173419731962196a092a0a940974095b661a5a67575a352a371a321a390a370a3b573a273a1732173a073a6539143956263527632a37153714371703196a0
private theorem box27686_12_gram403_checked : box27686_12_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram403_run (by decide +kernel)

private def box27686_12_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram402_right.bind (run row27686Orientation.signs 32 0x765176906190961060a996b861a5a67597a390a39873a65376926352605276329731a031862196a092a032a0a9409740914086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0))).map Grid.toRows)
private def box27686_12_gram404_run0 : Option (Grid 12) := box27686_12_gram404_run0Rows.map Grid.ofRows
private theorem box27686_12_gram404_run0_eq : (box27686_12_gram402_right.bind (run row27686Orientation.signs 32 0x765176906190961060a996b861a5a67597a390a39873a65376926352605276329731a031862196a092a032a0a9409740914086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0)) = box27686_12_gram404_run0 := by decide +kernel

private def box27686_12_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram404_run0.bind (run row27686Orientation.signs 15 0x765176906190961060a996b861a5a67597a390a39873a653769263526052))).map Grid.toRows)
private def box27686_12_gram404_run32 : Option (Grid 12) := box27686_12_gram404_run32Rows.map Grid.ofRows
private theorem box27686_12_gram404_run32_eq : (box27686_12_gram404_run0.bind (run row27686Orientation.signs 15 0x765176906190961060a996b861a5a67597a390a39873a653769263526052)) = box27686_12_gram404_run32 := by decide +kernel

private theorem box27686_12_gram404_run : box27686_12_gram402_right.bind (run row27686Orientation.signs 47 0x765176906190961060a996b861a5a67597a390a39873a65376926352605276329731a031862196a092a032a0a9409740914086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0) = box27686_12_gram404_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x765176906190961060a996b861a5a67597a390a39873a65376926352605276329731a031862196a092a032a0a9409740914086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0 box27686_12_gram404_run0_eq (box27686_12_gram404_run32_eq)

def box27686_12_gram404 : Tree 12 := .close 47 0x765176906190961060a996b861a5a67597a390a39873a65376926352605276329731a031862196a092a032a0a9409740914086b961a5a67587a375a352a381a321a390a39873a27382735273a1732173a073a6536352a371703196a032a0
private theorem box27686_12_gram404_checked : box27686_12_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram402_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram404_run (by decide +kernel)

def box27686_12_gram402 : Tree 12 := .split 61 0xa67592a360527632a2735273a653635232a0a273527332a090a3a27332a0a940b79490a3a273973132a0a94098409140632090a350a3b783a273605287a18471a03132a0a940974087a375a381a390a3a2735273a073a3719741a0317031503140313270a940a9839143a07275a173a1a471a371537143717031 3 7 (-21037184873109) box27686_12_gram403 box27686_12_gram404
private theorem box27686_12_gram402_checked : box27686_12_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram398_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram402_run box27686_12_gram402_left_eq box27686_12_gram402_right_eq box27686_12_gram403_checked box27686_12_gram404_checked

def box27686_12_gram398 : Tree 12 := .split 7 0xa031a34184a787a387a1a471a341 1 7 (-97757781748215) box27686_12_gram399 box27686_12_gram402
private theorem box27686_12_gram398_checked : box27686_12_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram397_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram398_run box27686_12_gram398_left_eq box27686_12_gram398_right_eq box27686_12_gram399_checked box27686_12_gram402_checked

private def box27686_12_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram397_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_12_gram405_run0 : Option (Grid 12) := box27686_12_gram405_run0Rows.map Grid.ofRows
private theorem box27686_12_gram405_run0_eq : (box27686_12_gram397_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_12_gram405_run0 := by decide +kernel

private theorem box27686_12_gram405_run : box27686_12_gram397_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_12_gram405_run0 :=
  box27686_12_gram405_run0_eq

def box27686_12_gram405 : Tree 12 := .close 1 0xa531
private theorem box27686_12_gram405_checked : box27686_12_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram397_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram405_run (by decide +kernel)

def box27686_12_gram397 : Tree 12 := .split 13 0x981080a3807391434371a931a03170319230437575a371a3a173 1 10 (175786332415739) box27686_12_gram398 box27686_12_gram405
theorem box27686_12_gram397_checked : box27686_12_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram396_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram397_run box27686_12_gram397_left_eq box27686_12_gram397_right_eq box27686_12_gram398_checked box27686_12_gram405_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
