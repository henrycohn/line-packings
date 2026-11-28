module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram375_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box17503_0_gram395_run0 : Option (Grid 11) := box17503_0_gram395_run0Rows.map Grid.ofRows
private theorem box17503_0_gram395_run0_eq : (box17503_0_gram375_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_0_gram395_run0 := by decide +kernel

private theorem box17503_0_gram395_run : box17503_0_gram375_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_0_gram395_run0 :=
  box17503_0_gram395_run0_eq

private def box17503_0_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram395_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram395_left : Option (Grid 11) := box17503_0_gram395_leftRows.map Grid.ofRows
private theorem box17503_0_gram395_left_eq : splitChild? row17503Orientation.signs box17503_0_gram395_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram395_left := by decide +kernel

private def box17503_0_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram395_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram395_right : Option (Grid 11) := box17503_0_gram395_rightRows.map Grid.ofRows
private theorem box17503_0_gram395_right_eq : splitChild? row17503Orientation.signs box17503_0_gram395_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram395_right := by decide +kernel

private def box17503_0_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram395_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_0_gram396_run0 : Option (Grid 11) := box17503_0_gram396_run0Rows.map Grid.ofRows
private theorem box17503_0_gram396_run0_eq : (box17503_0_gram395_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_0_gram396_run0 := by decide +kernel

private theorem box17503_0_gram396_run : box17503_0_gram395_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_0_gram396_run0 :=
  box17503_0_gram396_run0_eq

private def box17503_0_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram396_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram396_left : Option (Grid 11) := box17503_0_gram396_leftRows.map Grid.ofRows
private theorem box17503_0_gram396_left_eq : splitChild? row17503Orientation.signs box17503_0_gram396_run0 0 0 1 8 (119229662738392) false = box17503_0_gram396_left := by decide +kernel

private def box17503_0_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram396_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram396_right : Option (Grid 11) := box17503_0_gram396_rightRows.map Grid.ofRows
private theorem box17503_0_gram396_right_eq : splitChild? row17503Orientation.signs box17503_0_gram396_run0 0 0 1 8 (119229662738392) true = box17503_0_gram396_right := by decide +kernel

private def box17503_0_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram396_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_0_gram397_run0 : Option (Grid 11) := box17503_0_gram397_run0Rows.map Grid.ofRows
private theorem box17503_0_gram397_run0_eq : (box17503_0_gram396_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_0_gram397_run0 := by decide +kernel

private theorem box17503_0_gram397_run : box17503_0_gram396_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_0_gram397_run0 :=
  box17503_0_gram397_run0_eq

private def box17503_0_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram397_run0 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram397_left : Option (Grid 11) := box17503_0_gram397_leftRows.map Grid.ofRows
private theorem box17503_0_gram397_left_eq : splitChild? row17503Orientation.signs box17503_0_gram397_run0 0 0 1 10 (129615691845372) false = box17503_0_gram397_left := by decide +kernel

private def box17503_0_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram397_run0 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram397_right : Option (Grid 11) := box17503_0_gram397_rightRows.map Grid.ofRows
private theorem box17503_0_gram397_right_eq : splitChild? row17503Orientation.signs box17503_0_gram397_run0 0 0 1 10 (129615691845372) true = box17503_0_gram397_right := by decide +kernel

private def box17503_0_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram397_left.bind (run row17503Orientation.signs 3 0x9041a081a041))).map Grid.toRows)
private def box17503_0_gram398_run0 : Option (Grid 11) := box17503_0_gram398_run0Rows.map Grid.ofRows
private theorem box17503_0_gram398_run0_eq : (box17503_0_gram397_left.bind (run row17503Orientation.signs 3 0x9041a081a041)) = box17503_0_gram398_run0 := by decide +kernel

private theorem box17503_0_gram398_run : box17503_0_gram397_left.bind (run row17503Orientation.signs 3 0x9041a081a041) = box17503_0_gram398_run0 :=
  box17503_0_gram398_run0_eq

private def box17503_0_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram398_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram398_left : Option (Grid 11) := box17503_0_gram398_leftRows.map Grid.ofRows
private theorem box17503_0_gram398_left_eq : splitChild? row17503Orientation.signs box17503_0_gram398_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram398_left := by decide +kernel

private def box17503_0_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram398_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram398_right : Option (Grid 11) := box17503_0_gram398_rightRows.map Grid.ofRows
private theorem box17503_0_gram398_right_eq : splitChild? row17503Orientation.signs box17503_0_gram398_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram398_right := by decide +kernel

private def box17503_0_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram398_left.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762978192817281873182a0648064a7729697a491846152605287a175a174a192a14081a251218075a851a850a882a571a474a1748184a0a980))).map Grid.toRows)
private def box17503_0_gram399_run0 : Option (Grid 11) := box17503_0_gram399_run0Rows.map Grid.ofRows
private theorem box17503_0_gram399_run0_eq : (box17503_0_gram398_left.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762978192817281873182a0648064a7729697a491846152605287a175a174a192a14081a251218075a851a850a882a571a474a1748184a0a980)) = box17503_0_gram399_run0 := by decide +kernel

private def box17503_0_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram399_run0.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762978192817281873182a0648064a7729697a491846152605287a175a174a192a14081a251218075a8))).map Grid.toRows)
private def box17503_0_gram399_run8 : Option (Grid 11) := box17503_0_gram399_run8Rows.map Grid.ofRows
private theorem box17503_0_gram399_run8_eq : (box17503_0_gram399_run0.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762978192817281873182a0648064a7729697a491846152605287a175a174a192a14081a251218075a8)) = box17503_0_gram399_run8 := by decide +kernel

private def box17503_0_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram399_run8.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762978192817281873182a0648064a7729697a4918461526052))).map Grid.toRows)
private def box17503_0_gram399_run16 : Option (Grid 11) := box17503_0_gram399_run16Rows.map Grid.ofRows
private theorem box17503_0_gram399_run16_eq : (box17503_0_gram399_run8.bind (run row17503Orientation.signs 8 0x217672a5a285619491729762978192817281873182a0648064a7729697a4918461526052)) = box17503_0_gram399_run16 := by decide +kernel

private def box17503_0_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram399_run16.bind (run row17503Orientation.signs 8 0x217672a5a2856194917297629781928172818731))).map Grid.toRows)
private def box17503_0_gram399_run24 : Option (Grid 11) := box17503_0_gram399_run24Rows.map Grid.ofRows
private theorem box17503_0_gram399_run24_eq : (box17503_0_gram399_run16.bind (run row17503Orientation.signs 8 0x217672a5a2856194917297629781928172818731)) = box17503_0_gram399_run24 := by decide +kernel

private def box17503_0_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram399_run24.bind (run row17503Orientation.signs 2 0x217672a5))).map Grid.toRows)
private def box17503_0_gram399_run32 : Option (Grid 11) := box17503_0_gram399_run32Rows.map Grid.ofRows
private theorem box17503_0_gram399_run32_eq : (box17503_0_gram399_run24.bind (run row17503Orientation.signs 2 0x217672a5)) = box17503_0_gram399_run32 := by decide +kernel

private theorem box17503_0_gram399_run : box17503_0_gram398_left.bind (run row17503Orientation.signs 34 0x217672a5a285619491729762978192817281873182a0648064a7729697a491846152605287a175a174a192a14081a251218075a851a850a882a571a474a1748184a0a980) = box17503_0_gram399_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x217672a5a285619491729762978192817281873182a0648064a7729697a491846152605287a175a174a192a14081a251218075a851a850a882a571a474a1748184a0a980 box17503_0_gram399_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x217672a5a285619491729762978192817281873182a0648064a7729697a491846152605287a175a174a192a14081a251218075a8 box17503_0_gram399_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x217672a5a285619491729762978192817281873182a0648064a7729697a4918461526052 box17503_0_gram399_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x217672a5a2856194917297629781928172818731 box17503_0_gram399_run24_eq (box17503_0_gram399_run32_eq))))

def box17503_0_gram399 : Tree 11 := .close 34 0x217672a5a285619491729762978192817281873182a0648064a7729697a491846152605287a175a174a192a14081a251218075a851a850a882a571a474a1748184a0a980
private theorem box17503_0_gram399_checked : box17503_0_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram398_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram399_run (by decide +kernel)

private def box17503_0_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram398_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728597a4918487a175a174a182a1a9817481a251825184a02180215075a851a850a8918487a384a1a381a081408184a0))).map Grid.toRows)
private def box17503_0_gram400_run0 : Option (Grid 11) := box17503_0_gram400_run0Rows.map Grid.ofRows
private theorem box17503_0_gram400_run0_eq : (box17503_0_gram398_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728597a4918487a175a174a182a1a9817481a251825184a02180215075a851a850a8918487a384a1a381a081408184a0)) = box17503_0_gram400_run0 := by decide +kernel

private def box17503_0_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram400_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728597a4918487a175a174a182a1a9817481a251825184a02180215075a851a8))).map Grid.toRows)
private def box17503_0_gram400_run8 : Option (Grid 11) := box17503_0_gram400_run8Rows.map Grid.ofRows
private theorem box17503_0_gram400_run8_eq : (box17503_0_gram400_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728597a4918487a175a174a182a1a9817481a251825184a02180215075a851a8)) = box17503_0_gram400_run8 := by decide +kernel

private def box17503_0_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram400_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728597a4918487a175a174a182a1a981))).map Grid.toRows)
private def box17503_0_gram400_run16 : Option (Grid 11) := box17503_0_gram400_run16Rows.map Grid.ofRows
private theorem box17503_0_gram400_run16_eq : (box17503_0_gram400_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285728597a4918487a175a174a182a1a981)) = box17503_0_gram400_run16 := by decide +kernel

private def box17503_0_gram400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram400_run16.bind (run row17503Orientation.signs 5 0x312021a932a89276a285))).map Grid.toRows)
private def box17503_0_gram400_run24 : Option (Grid 11) := box17503_0_gram400_run24Rows.map Grid.ofRows
private theorem box17503_0_gram400_run24_eq : (box17503_0_gram400_run16.bind (run row17503Orientation.signs 5 0x312021a932a89276a285)) = box17503_0_gram400_run24 := by decide +kernel

private theorem box17503_0_gram400_run : box17503_0_gram398_right.bind (run row17503Orientation.signs 29 0x312021a932a89276a285728597a4918487a175a174a182a1a9817481a251825184a02180215075a851a850a8918487a384a1a381a081408184a0) = box17503_0_gram400_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312021a932a89276a285728597a4918487a175a174a182a1a9817481a251825184a02180215075a851a850a8918487a384a1a381a081408184a0 box17503_0_gram400_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a932a89276a285728597a4918487a175a174a182a1a9817481a251825184a02180215075a851a8 box17503_0_gram400_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a932a89276a285728597a4918487a175a174a182a1a981 box17503_0_gram400_run16_eq (box17503_0_gram400_run24_eq)))

def box17503_0_gram400 : Tree 11 := .close 29 0x312021a932a89276a285728597a4918487a175a174a182a1a9817481a251825184a02180215075a851a850a8918487a384a1a381a081408184a0
private theorem box17503_0_gram400_checked : box17503_0_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram398_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram400_run (by decide +kernel)

def box17503_0_gram398 : Tree 11 := .split 3 0x9041a081a041 8 10 (-129615691845373) box17503_0_gram399 box17503_0_gram400
private theorem box17503_0_gram398_checked : box17503_0_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram397_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram398_run box17503_0_gram398_left_eq box17503_0_gram398_right_eq box17503_0_gram399_checked box17503_0_gram400_checked

private def box17503_0_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram397_right.bind (run row17503Orientation.signs 5 0xa0419031938191a451a4))).map Grid.toRows)
private def box17503_0_gram401_run0 : Option (Grid 11) := box17503_0_gram401_run0Rows.map Grid.ofRows
private theorem box17503_0_gram401_run0_eq : (box17503_0_gram397_right.bind (run row17503Orientation.signs 5 0xa0419031938191a451a4)) = box17503_0_gram401_run0 := by decide +kernel

private theorem box17503_0_gram401_run : box17503_0_gram397_right.bind (run row17503Orientation.signs 5 0xa0419031938191a451a4) = box17503_0_gram401_run0 :=
  box17503_0_gram401_run0_eq

private def box17503_0_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram401_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram401_left : Option (Grid 11) := box17503_0_gram401_leftRows.map Grid.ofRows
private theorem box17503_0_gram401_left_eq : splitChild? row17503Orientation.signs box17503_0_gram401_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram401_left := by decide +kernel

private def box17503_0_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram401_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram401_right : Option (Grid 11) := box17503_0_gram401_rightRows.map Grid.ofRows
private theorem box17503_0_gram401_right_eq : splitChild? row17503Orientation.signs box17503_0_gram401_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram401_right := by decide +kernel

private def box17503_0_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram401_left.bind (run row17503Orientation.signs 8 0x82919281823191802130321021a932a8a2859052928182a0a98095439062605254a192a19081a251218053a851a850a882a590a1a981a3814381a081))).map Grid.toRows)
private def box17503_0_gram402_run0 : Option (Grid 11) := box17503_0_gram402_run0Rows.map Grid.ofRows
private theorem box17503_0_gram402_run0_eq : (box17503_0_gram401_left.bind (run row17503Orientation.signs 8 0x82919281823191802130321021a932a8a2859052928182a0a98095439062605254a192a19081a251218053a851a850a882a590a1a981a3814381a081)) = box17503_0_gram402_run0 := by decide +kernel

private def box17503_0_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram402_run0.bind (run row17503Orientation.signs 8 0x82919281823191802130321021a932a8a2859052928182a0a98095439062605254a192a19081a251218053a8))).map Grid.toRows)
private def box17503_0_gram402_run8 : Option (Grid 11) := box17503_0_gram402_run8Rows.map Grid.ofRows
private theorem box17503_0_gram402_run8_eq : (box17503_0_gram402_run0.bind (run row17503Orientation.signs 8 0x82919281823191802130321021a932a8a2859052928182a0a98095439062605254a192a19081a251218053a8)) = box17503_0_gram402_run8 := by decide +kernel

private def box17503_0_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram402_run8.bind (run row17503Orientation.signs 8 0x82919281823191802130321021a932a8a2859052928182a0a9809543))).map Grid.toRows)
private def box17503_0_gram402_run16 : Option (Grid 11) := box17503_0_gram402_run16Rows.map Grid.ofRows
private theorem box17503_0_gram402_run16_eq : (box17503_0_gram402_run8.bind (run row17503Orientation.signs 8 0x82919281823191802130321021a932a8a2859052928182a0a9809543)) = box17503_0_gram402_run16 := by decide +kernel

private def box17503_0_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram402_run16.bind (run row17503Orientation.signs 6 0x829192818231918021303210))).map Grid.toRows)
private def box17503_0_gram402_run24 : Option (Grid 11) := box17503_0_gram402_run24Rows.map Grid.ofRows
private theorem box17503_0_gram402_run24_eq : (box17503_0_gram402_run16.bind (run row17503Orientation.signs 6 0x829192818231918021303210)) = box17503_0_gram402_run24 := by decide +kernel

private theorem box17503_0_gram402_run : box17503_0_gram401_left.bind (run row17503Orientation.signs 30 0x82919281823191802130321021a932a8a2859052928182a0a98095439062605254a192a19081a251218053a851a850a882a590a1a981a3814381a081) = box17503_0_gram402_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x82919281823191802130321021a932a8a2859052928182a0a98095439062605254a192a19081a251218053a851a850a882a590a1a981a3814381a081 box17503_0_gram402_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x82919281823191802130321021a932a8a2859052928182a0a98095439062605254a192a19081a251218053a8 box17503_0_gram402_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x82919281823191802130321021a932a8a2859052928182a0a9809543 box17503_0_gram402_run16_eq (box17503_0_gram402_run24_eq)))

def box17503_0_gram402 : Tree 11 := .close 30 0x82919281823191802130321021a932a8a2859052928182a0a98095439062605254a192a19081a251218053a851a850a882a590a1a981a3814381a081
private theorem box17503_0_gram402_checked : box17503_0_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram401_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram402_run (by decide +kernel)

private def box17503_0_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram401_right.bind (run row17503Orientation.signs 8 0x8094908290529281408184a082a02180a28592859543438182a054a1a2512180215053a851a850a8a381a081))).map Grid.toRows)
private def box17503_0_gram403_run0 : Option (Grid 11) := box17503_0_gram403_run0Rows.map Grid.ofRows
private theorem box17503_0_gram403_run0_eq : (box17503_0_gram401_right.bind (run row17503Orientation.signs 8 0x8094908290529281408184a082a02180a28592859543438182a054a1a2512180215053a851a850a8a381a081)) = box17503_0_gram403_run0 := by decide +kernel

private def box17503_0_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram403_run0.bind (run row17503Orientation.signs 8 0x8094908290529281408184a082a02180a28592859543438182a054a1))).map Grid.toRows)
private def box17503_0_gram403_run8 : Option (Grid 11) := box17503_0_gram403_run8Rows.map Grid.ofRows
private theorem box17503_0_gram403_run8_eq : (box17503_0_gram403_run0.bind (run row17503Orientation.signs 8 0x8094908290529281408184a082a02180a28592859543438182a054a1)) = box17503_0_gram403_run8 := by decide +kernel

private def box17503_0_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram403_run8.bind (run row17503Orientation.signs 6 0x8094908290529281408184a0))).map Grid.toRows)
private def box17503_0_gram403_run16 : Option (Grid 11) := box17503_0_gram403_run16Rows.map Grid.ofRows
private theorem box17503_0_gram403_run16_eq : (box17503_0_gram403_run8.bind (run row17503Orientation.signs 6 0x8094908290529281408184a0)) = box17503_0_gram403_run16 := by decide +kernel

private theorem box17503_0_gram403_run : box17503_0_gram401_right.bind (run row17503Orientation.signs 22 0x8094908290529281408184a082a02180a28592859543438182a054a1a2512180215053a851a850a8a381a081) = box17503_0_gram403_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094908290529281408184a082a02180a28592859543438182a054a1a2512180215053a851a850a8a381a081 box17503_0_gram403_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094908290529281408184a082a02180a28592859543438182a054a1 box17503_0_gram403_run8_eq (box17503_0_gram403_run16_eq))

def box17503_0_gram403 : Tree 11 := .close 22 0x8094908290529281408184a082a02180a28592859543438182a054a1a2512180215053a851a850a8a381a081
private theorem box17503_0_gram403_checked : box17503_0_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram401_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram403_run (by decide +kernel)

def box17503_0_gram401 : Tree 11 := .split 5 0xa0419031938191a451a4 8 10 (-129615691845373) box17503_0_gram402 box17503_0_gram403
private theorem box17503_0_gram401_checked : box17503_0_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram397_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram401_run box17503_0_gram401_left_eq box17503_0_gram401_right_eq box17503_0_gram402_checked box17503_0_gram403_checked

def box17503_0_gram397 : Tree 11 := .split 3 0x408184a18031 1 10 (129615691845372) box17503_0_gram398 box17503_0_gram401
private theorem box17503_0_gram397_checked : box17503_0_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram396_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram397_run box17503_0_gram397_left_eq box17503_0_gram397_right_eq box17503_0_gram398_checked box17503_0_gram401_checked

private theorem box17503_0_gram404_run : box17503_0_gram396_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram396_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram396_right

private def box17503_0_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram396_right 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram404_left : Option (Grid 11) := box17503_0_gram404_leftRows.map Grid.ofRows
private theorem box17503_0_gram404_left_eq : splitChild? row17503Orientation.signs box17503_0_gram396_right 0 0 1 10 (129615691845372) false = box17503_0_gram404_left := by decide +kernel

private def box17503_0_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram396_right 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram404_right : Option (Grid 11) := box17503_0_gram404_rightRows.map Grid.ofRows
private theorem box17503_0_gram404_right_eq : splitChild? row17503Orientation.signs box17503_0_gram396_right 0 0 1 10 (129615691845372) true = box17503_0_gram404_right := by decide +kernel

private def box17503_0_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram404_left.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_0_gram405_run0 : Option (Grid 11) := box17503_0_gram405_run0Rows.map Grid.ofRows
private theorem box17503_0_gram405_run0_eq : (box17503_0_gram404_left.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_0_gram405_run0 := by decide +kernel

private theorem box17503_0_gram405_run : box17503_0_gram404_left.bind (run row17503Orientation.signs 1 0x40a1) = box17503_0_gram405_run0 :=
  box17503_0_gram405_run0_eq

private def box17503_0_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram405_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram405_left : Option (Grid 11) := box17503_0_gram405_leftRows.map Grid.ofRows
private theorem box17503_0_gram405_left_eq : splitChild? row17503Orientation.signs box17503_0_gram405_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram405_left := by decide +kernel

private def box17503_0_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram405_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram405_right : Option (Grid 11) := box17503_0_gram405_rightRows.map Grid.ofRows
private theorem box17503_0_gram405_right_eq : splitChild? row17503Orientation.signs box17503_0_gram405_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram405_right := by decide +kernel

private def box17503_0_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram405_left.bind (run row17503Orientation.signs 8 0x9031504354a19381438153a891a851a882a584a1a381))).map Grid.toRows)
private def box17503_0_gram406_run0 : Option (Grid 11) := box17503_0_gram406_run0Rows.map Grid.ofRows
private theorem box17503_0_gram406_run0_eq : (box17503_0_gram405_left.bind (run row17503Orientation.signs 8 0x9031504354a19381438153a891a851a882a584a1a381)) = box17503_0_gram406_run0 := by decide +kernel

private def box17503_0_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram406_run0.bind (run row17503Orientation.signs 3 0x9031504354a1))).map Grid.toRows)
private def box17503_0_gram406_run8 : Option (Grid 11) := box17503_0_gram406_run8Rows.map Grid.ofRows
private theorem box17503_0_gram406_run8_eq : (box17503_0_gram406_run0.bind (run row17503Orientation.signs 3 0x9031504354a1)) = box17503_0_gram406_run8 := by decide +kernel

private theorem box17503_0_gram406_run : box17503_0_gram405_left.bind (run row17503Orientation.signs 11 0x9031504354a19381438153a891a851a882a584a1a381) = box17503_0_gram406_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9031504354a19381438153a891a851a882a584a1a381 box17503_0_gram406_run0_eq (box17503_0_gram406_run8_eq)

private def box17503_0_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram406_run8 0 0 1 8 (131799318781384) false).map Grid.toRows)
private def box17503_0_gram406_left : Option (Grid 11) := box17503_0_gram406_leftRows.map Grid.ofRows
private theorem box17503_0_gram406_left_eq : splitChild? row17503Orientation.signs box17503_0_gram406_run8 0 0 1 8 (131799318781384) false = box17503_0_gram406_left := by decide +kernel

private def box17503_0_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram406_run8 0 0 1 8 (131799318781384) true).map Grid.toRows)
private def box17503_0_gram406_right : Option (Grid 11) := box17503_0_gram406_rightRows.map Grid.ofRows
private theorem box17503_0_gram406_right_eq : splitChild? row17503Orientation.signs box17503_0_gram406_run8 0 0 1 8 (131799318781384) true = box17503_0_gram406_right := by decide +kernel

private def box17503_0_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram406_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180a25050a897a1a981a0818031))).map Grid.toRows)
private def box17503_0_gram407_run0 : Option (Grid 11) := box17503_0_gram407_run0Rows.map Grid.ofRows
private theorem box17503_0_gram407_run0_eq : (box17503_0_gram406_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180a25050a897a1a981a0818031)) = box17503_0_gram407_run0 := by decide +kernel

private def box17503_0_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram407_run0.bind (run row17503Orientation.signs 4 0x21a77296a28592a1))).map Grid.toRows)
private def box17503_0_gram407_run8 : Option (Grid 11) := box17503_0_gram407_run8Rows.map Grid.ofRows
private theorem box17503_0_gram407_run8_eq : (box17503_0_gram407_run0.bind (run row17503Orientation.signs 4 0x21a77296a28592a1)) = box17503_0_gram407_run8 := by decide +kernel

private theorem box17503_0_gram407_run : box17503_0_gram406_left.bind (run row17503Orientation.signs 12 0x21a77296a28592a182a02180a25050a897a1a981a0818031) = box17503_0_gram407_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592a182a02180a25050a897a1a981a0818031 box17503_0_gram407_run0_eq (box17503_0_gram407_run8_eq)

def box17503_0_gram407 : Tree 11 := .close 12 0x21a77296a28592a182a02180a25050a897a1a981a0818031
private theorem box17503_0_gram407_checked : box17503_0_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram406_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram407_run (by decide +kernel)

private def box17503_0_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram406_right.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a941215075a891a851a850a8519871837083954387a184a193814381a081908140818031))).map Grid.toRows)
private def box17503_0_gram408_run0 : Option (Grid 11) := box17503_0_gram408_run0Rows.map Grid.ofRows
private theorem box17503_0_gram408_run0_eq : (box17503_0_gram406_right.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a941215075a891a851a850a8519871837083954387a184a193814381a081908140818031)) = box17503_0_gram408_run0 := by decide +kernel

private def box17503_0_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram408_run0.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a941215075a891a851a850a85198718370839543))).map Grid.toRows)
private def box17503_0_gram408_run8 : Option (Grid 11) := box17503_0_gram408_run8Rows.map Grid.ofRows
private theorem box17503_0_gram408_run8_eq : (box17503_0_gram408_run0.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a941215075a891a851a850a85198718370839543)) = box17503_0_gram408_run8 := by decide +kernel

private def box17503_0_gram408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram408_run8.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a9412150))).map Grid.toRows)
private def box17503_0_gram408_run16 : Option (Grid 11) := box17503_0_gram408_run16Rows.map Grid.ofRows
private theorem box17503_0_gram408_run16_eq : (box17503_0_gram408_run8.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a9412150)) = box17503_0_gram408_run16 := by decide +kernel

private def box17503_0_gram408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram408_run16.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a1))).map Grid.toRows)
private def box17503_0_gram408_run24 : Option (Grid 11) := box17503_0_gram408_run24Rows.map Grid.ofRows
private theorem box17503_0_gram408_run24_eq : (box17503_0_gram408_run16.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a1)) = box17503_0_gram408_run24 := by decide +kernel

private def box17503_0_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram408_run24.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8))).map Grid.toRows)
private def box17503_0_gram408_run32 : Option (Grid 11) := box17503_0_gram408_run32Rows.map Grid.ofRows
private theorem box17503_0_gram408_run32_eq : (box17503_0_gram408_run24.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8)) = box17503_0_gram408_run32 := by decide +kernel

private def box17503_0_gram408_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram408_run32.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a251))).map Grid.toRows)
private def box17503_0_gram408_run40 : Option (Grid 11) := box17503_0_gram408_run40Rows.map Grid.ofRows
private theorem box17503_0_gram408_run40_eq : (box17503_0_gram408_run32.bind (run row17503Orientation.signs 8 0x60946084409364538692659260926372907260729762905254a192a13281a271a251)) = box17503_0_gram408_run40 := by decide +kernel

private def box17503_0_gram408_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram408_run40.bind (run row17503Orientation.signs 8 0x609460844093645386926592609263729072))).map Grid.toRows)
private def box17503_0_gram408_run48 : Option (Grid 11) := box17503_0_gram408_run48Rows.map Grid.ofRows
private theorem box17503_0_gram408_run48_eq : (box17503_0_gram408_run40.bind (run row17503Orientation.signs 8 0x609460844093645386926592609263729072)) = box17503_0_gram408_run48 := by decide +kernel

private def box17503_0_gram408_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram408_run48.bind (run row17503Orientation.signs 1 0x6094))).map Grid.toRows)
private def box17503_0_gram408_run56 : Option (Grid 11) := box17503_0_gram408_run56Rows.map Grid.ofRows
private theorem box17503_0_gram408_run56_eq : (box17503_0_gram408_run48.bind (run row17503Orientation.signs 1 0x6094)) = box17503_0_gram408_run56 := by decide +kernel

private theorem box17503_0_gram408_run : box17503_0_gram406_right.bind (run row17503Orientation.signs 57 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a941215075a891a851a850a8519871837083954387a184a193814381a081908140818031) = box17503_0_gram408_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a941215075a891a851a850a8519871837083954387a184a193814381a081908140818031 box17503_0_gram408_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a941215075a891a851a850a85198718370839543 box17503_0_gram408_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a9412150 box17503_0_gram408_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a1 box17503_0_gram408_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8 box17503_0_gram408_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x60946084409364538692659260926372907260729762905254a192a13281a271a251 box17503_0_gram408_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x609460844093645386926592609263729072 box17503_0_gram408_run48_eq (box17503_0_gram408_run56_eq)))))))

def box17503_0_gram408 : Tree 11 := .close 57 0x60946084409364538692659260926372907260729762905254a192a13281a271a2517251a9418231703121802150321091a8519872969276a98571a4954397a175a174a154a192a17451a2517251a941215075a891a851a850a8519871837083954387a184a193814381a081908140818031
private theorem box17503_0_gram408_checked : box17503_0_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram406_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram408_run (by decide +kernel)

def box17503_0_gram406 : Tree 11 := .split 11 0x9031504354a19381438153a891a851a882a584a1a381 1 8 (131799318781384) box17503_0_gram407 box17503_0_gram408
private theorem box17503_0_gram406_checked : box17503_0_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram405_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram406_run box17503_0_gram406_left_eq box17503_0_gram406_right_eq box17503_0_gram407_checked box17503_0_gram408_checked

private def box17503_0_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram405_right.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251a98571a474539543504375a154a193814381a25175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram409_run0 : Option (Grid 11) := box17503_0_gram409_run0Rows.map Grid.ofRows
private theorem box17503_0_gram409_run0_eq : (box17503_0_gram405_right.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251a98571a474539543504375a154a193814381a25175a853a891a851a884a1a381)) = box17503_0_gram409_run0 := by decide +kernel

private def box17503_0_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram409_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251a98571a474539543504375a154a19381))).map Grid.toRows)
private def box17503_0_gram409_run8 : Option (Grid 11) := box17503_0_gram409_run8Rows.map Grid.ofRows
private theorem box17503_0_gram409_run8_eq : (box17503_0_gram409_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251a98571a474539543504375a154a19381)) = box17503_0_gram409_run8 := by decide +kernel

private def box17503_0_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram409_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251))).map Grid.toRows)
private def box17503_0_gram409_run16 : Option (Grid 11) := box17503_0_gram409_run16Rows.map Grid.ofRows
private theorem box17503_0_gram409_run16_eq : (box17503_0_gram409_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251)) = box17503_0_gram409_run16 := by decide +kernel

private def box17503_0_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram409_run16.bind (run row17503Orientation.signs 3 0x905292a1a291))).map Grid.toRows)
private def box17503_0_gram409_run24 : Option (Grid 11) := box17503_0_gram409_run24Rows.map Grid.ofRows
private theorem box17503_0_gram409_run24_eq : (box17503_0_gram409_run16.bind (run row17503Orientation.signs 3 0x905292a1a291)) = box17503_0_gram409_run24 := by decide +kernel

private theorem box17503_0_gram409_run : box17503_0_gram405_right.bind (run row17503Orientation.signs 27 0x905292a1a291a98190819031927697a491a474a17251a98571a474539543504375a154a193814381a25175a853a891a851a884a1a381) = box17503_0_gram409_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a1a291a98190819031927697a491a474a17251a98571a474539543504375a154a193814381a25175a853a891a851a884a1a381 box17503_0_gram409_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a291a98190819031927697a491a474a17251a98571a474539543504375a154a19381 box17503_0_gram409_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a291a98190819031927697a491a474a17251 box17503_0_gram409_run16_eq (box17503_0_gram409_run24_eq)))

def box17503_0_gram409 : Tree 11 := .close 27 0x905292a1a291a98190819031927697a491a474a17251a98571a474539543504375a154a193814381a25175a853a891a851a884a1a381
private theorem box17503_0_gram409_checked : box17503_0_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram405_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram409_run (by decide +kernel)

def box17503_0_gram405 : Tree 11 := .split 1 0x40a1 8 10 (-129615691845373) box17503_0_gram406 box17503_0_gram409
private theorem box17503_0_gram405_checked : box17503_0_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram404_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram405_run box17503_0_gram405_left_eq box17503_0_gram405_right_eq box17503_0_gram406_checked box17503_0_gram409_checked

private def box17503_0_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram404_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a891a451a484a140a1a371))).map Grid.toRows)
private def box17503_0_gram410_run0 : Option (Grid 11) := box17503_0_gram410_run0Rows.map Grid.ofRows
private theorem box17503_0_gram410_run0_eq : (box17503_0_gram404_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a891a451a484a140a1a371)) = box17503_0_gram410_run0 := by decide +kernel

private def box17503_0_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram410_run0.bind (run row17503Orientation.signs 2 0x504354a1))).map Grid.toRows)
private def box17503_0_gram410_run8 : Option (Grid 11) := box17503_0_gram410_run8Rows.map Grid.ofRows
private theorem box17503_0_gram410_run8_eq : (box17503_0_gram410_run0.bind (run row17503Orientation.signs 2 0x504354a1)) = box17503_0_gram410_run8 := by decide +kernel

private theorem box17503_0_gram410_run : box17503_0_gram404_right.bind (run row17503Orientation.signs 10 0x504354a1438153a851a891a451a484a140a1a371) = box17503_0_gram410_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x504354a1438153a851a891a451a484a140a1a371 box17503_0_gram410_run0_eq (box17503_0_gram410_run8_eq)

private def box17503_0_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram410_run8 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram410_left : Option (Grid 11) := box17503_0_gram410_leftRows.map Grid.ofRows
private theorem box17503_0_gram410_left_eq : splitChild? row17503Orientation.signs box17503_0_gram410_run8 0 0 8 10 (-129615691845373) false = box17503_0_gram410_left := by decide +kernel

private def box17503_0_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram410_run8 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram410_right : Option (Grid 11) := box17503_0_gram410_rightRows.map Grid.ofRows
private theorem box17503_0_gram410_right_eq : splitChild? row17503Orientation.signs box17503_0_gram410_run8 0 0 8 10 (-129615691845373) true = box17503_0_gram410_right := by decide +kernel

private def box17503_0_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram410_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1))).map Grid.toRows)
private def box17503_0_gram411_run0 : Option (Grid 11) := box17503_0_gram411_run0Rows.map Grid.ofRows
private theorem box17503_0_gram411_run0_eq : (box17503_0_gram410_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1)) = box17503_0_gram411_run0 := by decide +kernel

private def box17503_0_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram411_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1519871a4954374a154a19381438175a8))).map Grid.toRows)
private def box17503_0_gram411_run8 : Option (Grid 11) := box17503_0_gram411_run8Rows.map Grid.ofRows
private theorem box17503_0_gram411_run8_eq : (box17503_0_gram411_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1519871a4954374a154a19381438175a8)) = box17503_0_gram411_run8 := by decide +kernel

private def box17503_0_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram411_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1))).map Grid.toRows)
private def box17503_0_gram411_run16 : Option (Grid 11) := box17503_0_gram411_run16Rows.map Grid.ofRows
private theorem box17503_0_gram411_run16_eq : (box17503_0_gram411_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1)) = box17503_0_gram411_run16 := by decide +kernel

private def box17503_0_gram411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram411_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a3717251a941))).map Grid.toRows)
private def box17503_0_gram411_run24 : Option (Grid 11) := box17503_0_gram411_run24Rows.map Grid.ofRows
private theorem box17503_0_gram411_run24_eq : (box17503_0_gram411_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a4a3717251a941)) = box17503_0_gram411_run24 := by decide +kernel

private def box17503_0_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram411_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_0_gram411_run32 : Option (Grid 11) := box17503_0_gram411_run32Rows.map Grid.ofRows
private theorem box17503_0_gram411_run32_eq : (box17503_0_gram411_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_0_gram411_run32 := by decide +kernel

private theorem box17503_0_gram411_run : box17503_0_gram410_left.bind (run row17503Orientation.signs 33 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1) = box17503_0_gram411_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1 box17503_0_gram411_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1519871a4954374a154a19381438175a8 box17503_0_gram411_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1 box17503_0_gram411_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9927697a491a4a3717251a941 box17503_0_gram411_run24_eq (box17503_0_gram411_run32_eq))))

def box17503_0_gram411 : Tree 11 := .close 33 0x321032a921a9927697a491a4a3717251a94191a8a9857183954387a175a174a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1
private theorem box17503_0_gram411_checked : box17503_0_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram410_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram411_run (by decide +kernel)

private def box17503_0_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram410_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381))).map Grid.toRows)
private def box17503_0_gram412_run0 : Option (Grid 11) := box17503_0_gram412_run0Rows.map Grid.ofRows
private theorem box17503_0_gram412_run0_eq : (box17503_0_gram410_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381)) = box17503_0_gram412_run0 := by decide +kernel

private theorem box17503_0_gram412_run : box17503_0_gram410_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381) = box17503_0_gram412_run0 :=
  box17503_0_gram412_run0_eq

private def box17503_0_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram412_run0 0 0 1 8 (131799318781384) false).map Grid.toRows)
private def box17503_0_gram412_left : Option (Grid 11) := box17503_0_gram412_leftRows.map Grid.ofRows
private theorem box17503_0_gram412_left_eq : splitChild? row17503Orientation.signs box17503_0_gram412_run0 0 0 1 8 (131799318781384) false = box17503_0_gram412_left := by decide +kernel

private def box17503_0_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram412_run0 0 0 1 8 (131799318781384) true).map Grid.toRows)
private def box17503_0_gram412_right : Option (Grid 11) := box17503_0_gram412_rightRows.map Grid.ofRows
private theorem box17503_0_gram412_right_eq : splitChild? row17503Orientation.signs box17503_0_gram412_run0 0 0 1 8 (131799318781384) true = box17503_0_gram412_right := by decide +kernel

private def box17503_0_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram412_left.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a4954375a174a154a1748182a0a250215075a853a851a850a8a98587a39543a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram413_run0 : Option (Grid 11) := box17503_0_gram413_run0Rows.map Grid.ofRows
private theorem box17503_0_gram413_run0_eq : (box17503_0_gram412_left.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a4954375a174a154a1748182a0a250215075a853a851a850a8a98587a39543a38193814381a0818031)) = box17503_0_gram413_run0 := by decide +kernel

private def box17503_0_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram413_run0.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a4954375a174a154a1748182a0a250215075a853a851a850a8))).map Grid.toRows)
private def box17503_0_gram413_run8 : Option (Grid 11) := box17503_0_gram413_run8Rows.map Grid.ofRows
private theorem box17503_0_gram413_run8_eq : (box17503_0_gram413_run0.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a4954375a174a154a1748182a0a250215075a853a851a850a8)) = box17503_0_gram413_run8 := by decide +kernel

private def box17503_0_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram413_run8.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a4954375a174a154a1))).map Grid.toRows)
private def box17503_0_gram413_run16 : Option (Grid 11) := box17503_0_gram413_run16Rows.map Grid.ofRows
private theorem box17503_0_gram413_run16_eq : (box17503_0_gram413_run8.bind (run row17503Orientation.signs 8 0x21a77296927672a5a285928597a4954375a174a154a1)) = box17503_0_gram413_run16 := by decide +kernel

private def box17503_0_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram413_run16.bind (run row17503Orientation.signs 3 0x21a772969276))).map Grid.toRows)
private def box17503_0_gram413_run24 : Option (Grid 11) := box17503_0_gram413_run24Rows.map Grid.ofRows
private theorem box17503_0_gram413_run24_eq : (box17503_0_gram413_run16.bind (run row17503Orientation.signs 3 0x21a772969276)) = box17503_0_gram413_run24 := by decide +kernel

private theorem box17503_0_gram413_run : box17503_0_gram412_left.bind (run row17503Orientation.signs 27 0x21a77296927672a5a285928597a4954375a174a154a1748182a0a250215075a853a851a850a8a98587a39543a38193814381a0818031) = box17503_0_gram413_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a77296927672a5a285928597a4954375a174a154a1748182a0a250215075a853a851a850a8a98587a39543a38193814381a0818031 box17503_0_gram413_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296927672a5a285928597a4954375a174a154a1748182a0a250215075a853a851a850a8 box17503_0_gram413_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296927672a5a285928597a4954375a174a154a1 box17503_0_gram413_run16_eq (box17503_0_gram413_run24_eq)))

def box17503_0_gram413 : Tree 11 := .close 27 0x21a77296927672a5a285928597a4954375a174a154a1748182a0a250215075a853a851a850a8a98587a39543a38193814381a0818031
private theorem box17503_0_gram413_checked : box17503_0_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram412_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram413_run (by decide +kernel)

private def box17503_0_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram412_right.bind (run row17503Orientation.signs 8 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a2517251a941215075a891a851a850a85198a9857183954387a193814381a0818031))).map Grid.toRows)
private def box17503_0_gram414_run0 : Option (Grid 11) := box17503_0_gram414_run0Rows.map Grid.ofRows
private theorem box17503_0_gram414_run0_eq : (box17503_0_gram412_right.bind (run row17503Orientation.signs 8 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a2517251a941215075a891a851a850a85198a9857183954387a193814381a0818031)) = box17503_0_gram414_run0 := by decide +kernel

private def box17503_0_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram414_run0.bind (run row17503Orientation.signs 8 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a2517251a941215075a891a851a850a85198))).map Grid.toRows)
private def box17503_0_gram414_run8 : Option (Grid 11) := box17503_0_gram414_run8Rows.map Grid.ofRows
private theorem box17503_0_gram414_run8_eq : (box17503_0_gram414_run0.bind (run row17503Orientation.signs 8 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a2517251a941215075a891a851a850a85198)) = box17503_0_gram414_run8 := by decide +kernel

private def box17503_0_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram414_run8.bind (run row17503Orientation.signs 8 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a251))).map Grid.toRows)
private def box17503_0_gram414_run16 : Option (Grid 11) := box17503_0_gram414_run16Rows.map Grid.ofRows
private theorem box17503_0_gram414_run16_eq : (box17503_0_gram414_run8.bind (run row17503Orientation.signs 8 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a251)) = box17503_0_gram414_run16 := by decide +kernel

private def box17503_0_gram414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram414_run16.bind (run row17503Orientation.signs 8 0xa941a921218082302130321021a991a821989276a985))).map Grid.toRows)
private def box17503_0_gram414_run24 : Option (Grid 11) := box17503_0_gram414_run24Rows.map Grid.ofRows
private theorem box17503_0_gram414_run24_eq : (box17503_0_gram414_run16.bind (run row17503Orientation.signs 8 0xa941a921218082302130321021a991a821989276a985)) = box17503_0_gram414_run24 := by decide +kernel

private def box17503_0_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram414_run24.bind (run row17503Orientation.signs 3 0xa941a9212180))).map Grid.toRows)
private def box17503_0_gram414_run32 : Option (Grid 11) := box17503_0_gram414_run32Rows.map Grid.ofRows
private theorem box17503_0_gram414_run32_eq : (box17503_0_gram414_run24.bind (run row17503Orientation.signs 3 0xa941a9212180)) = box17503_0_gram414_run32 := by decide +kernel

private theorem box17503_0_gram414_run : box17503_0_gram412_right.bind (run row17503Orientation.signs 35 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a2517251a941215075a891a851a850a85198a9857183954387a193814381a0818031) = box17503_0_gram414_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a2517251a941215075a891a851a850a85198a9857183954387a193814381a0818031 box17503_0_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a2517251a941215075a891a851a850a85198 box17503_0_gram414_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a251 box17503_0_gram414_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa941a921218082302130321021a991a821989276a985 box17503_0_gram414_run24_eq (box17503_0_gram414_run32_eq))))

def box17503_0_gram414 : Tree 11 := .close 35 0xa941a921218082302130321021a991a821989276a98597a491a4954374a154a192a17451a2517251a941215075a891a851a850a85198a9857183954387a193814381a0818031
private theorem box17503_0_gram414_checked : box17503_0_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram412_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram414_run (by decide +kernel)

def box17503_0_gram412 : Tree 11 := .split 5 0x54a153a891a851a8a381 1 8 (131799318781384) box17503_0_gram413 box17503_0_gram414
private theorem box17503_0_gram412_checked : box17503_0_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram410_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram412_run box17503_0_gram412_left_eq box17503_0_gram412_right_eq box17503_0_gram413_checked box17503_0_gram414_checked

def box17503_0_gram410 : Tree 11 := .split 10 0x504354a1438153a851a891a451a484a140a1a371 8 10 (-129615691845373) box17503_0_gram411 box17503_0_gram412
private theorem box17503_0_gram410_checked : box17503_0_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram404_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram410_run box17503_0_gram410_left_eq box17503_0_gram410_right_eq box17503_0_gram411_checked box17503_0_gram412_checked

def box17503_0_gram404 : Tree 11 := .split 0 0x0 1 10 (129615691845372) box17503_0_gram405 box17503_0_gram410
private theorem box17503_0_gram404_checked : box17503_0_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram396_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram404_run box17503_0_gram404_left_eq box17503_0_gram404_right_eq box17503_0_gram405_checked box17503_0_gram410_checked

def box17503_0_gram396 : Tree 11 := .split 1 0x82a5 1 8 (119229662738392) box17503_0_gram397 box17503_0_gram404
private theorem box17503_0_gram396_checked : box17503_0_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram395_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram396_run box17503_0_gram396_left_eq box17503_0_gram396_right_eq box17503_0_gram397_checked box17503_0_gram404_checked

private theorem box17503_0_gram415_run : box17503_0_gram395_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram395_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram395_right

private def box17503_0_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram395_right 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram415_left : Option (Grid 11) := box17503_0_gram415_leftRows.map Grid.ofRows
private theorem box17503_0_gram415_left_eq : splitChild? row17503Orientation.signs box17503_0_gram395_right 0 0 1 8 (119229662738392) false = box17503_0_gram415_left := by decide +kernel

private def box17503_0_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram395_right 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram415_right : Option (Grid 11) := box17503_0_gram415_rightRows.map Grid.ofRows
private theorem box17503_0_gram415_right_eq : splitChild? row17503Orientation.signs box17503_0_gram395_right 0 0 1 8 (119229662738392) true = box17503_0_gram415_right := by decide +kernel

private def box17503_0_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram415_left.bind (run row17503Orientation.signs 8 0x4081904184a0a0814081a08384a1a38187318031))).map Grid.toRows)
private def box17503_0_gram416_run0 : Option (Grid 11) := box17503_0_gram416_run0Rows.map Grid.ofRows
private theorem box17503_0_gram416_run0_eq : (box17503_0_gram415_left.bind (run row17503Orientation.signs 8 0x4081904184a0a0814081a08384a1a38187318031)) = box17503_0_gram416_run0 := by decide +kernel

private def box17503_0_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram416_run0.bind (run row17503Orientation.signs 2 0x40819041))).map Grid.toRows)
private def box17503_0_gram416_run8 : Option (Grid 11) := box17503_0_gram416_run8Rows.map Grid.ofRows
private theorem box17503_0_gram416_run8_eq : (box17503_0_gram416_run0.bind (run row17503Orientation.signs 2 0x40819041)) = box17503_0_gram416_run8 := by decide +kernel

private theorem box17503_0_gram416_run : box17503_0_gram415_left.bind (run row17503Orientation.signs 10 0x4081904184a0a0814081a08384a1a38187318031) = box17503_0_gram416_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4081904184a0a0814081a08384a1a38187318031 box17503_0_gram416_run0_eq (box17503_0_gram416_run8_eq)

private def box17503_0_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram416_run8 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram416_left : Option (Grid 11) := box17503_0_gram416_leftRows.map Grid.ofRows
private theorem box17503_0_gram416_left_eq : splitChild? row17503Orientation.signs box17503_0_gram416_run8 0 0 1 10 (129615691845372) false = box17503_0_gram416_left := by decide +kernel

private def box17503_0_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram416_run8 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram416_right : Option (Grid 11) := box17503_0_gram416_rightRows.map Grid.ofRows
private theorem box17503_0_gram416_right_eq : splitChild? row17503Orientation.signs box17503_0_gram416_run8 0 0 1 10 (129615691845372) true = box17503_0_gram416_right := by decide +kernel

private def box17503_0_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram416_left.bind (run row17503Orientation.signs 8 0x906260526571619892769184908475a197818671725184a0612075a8518771a461949184605287a175a174a17481408184a075a851a850a887a3a381a081))).map Grid.toRows)
private def box17503_0_gram417_run0 : Option (Grid 11) := box17503_0_gram417_run0Rows.map Grid.ofRows
private theorem box17503_0_gram417_run0_eq : (box17503_0_gram416_left.bind (run row17503Orientation.signs 8 0x906260526571619892769184908475a197818671725184a0612075a8518771a461949184605287a175a174a17481408184a075a851a850a887a3a381a081)) = box17503_0_gram417_run0 := by decide +kernel

private def box17503_0_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram417_run0.bind (run row17503Orientation.signs 8 0x906260526571619892769184908475a197818671725184a0612075a8518771a461949184605287a175a174a17481))).map Grid.toRows)
private def box17503_0_gram417_run8 : Option (Grid 11) := box17503_0_gram417_run8Rows.map Grid.ofRows
private theorem box17503_0_gram417_run8_eq : (box17503_0_gram417_run0.bind (run row17503Orientation.signs 8 0x906260526571619892769184908475a197818671725184a0612075a8518771a461949184605287a175a174a17481)) = box17503_0_gram417_run8 := by decide +kernel

private def box17503_0_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram417_run8.bind (run row17503Orientation.signs 8 0x906260526571619892769184908475a197818671725184a0612075a85187))).map Grid.toRows)
private def box17503_0_gram417_run16 : Option (Grid 11) := box17503_0_gram417_run16Rows.map Grid.ofRows
private theorem box17503_0_gram417_run16_eq : (box17503_0_gram417_run8.bind (run row17503Orientation.signs 8 0x906260526571619892769184908475a197818671725184a0612075a85187)) = box17503_0_gram417_run16 := by decide +kernel

private def box17503_0_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram417_run16.bind (run row17503Orientation.signs 7 0x9062605265716198927691849084))).map Grid.toRows)
private def box17503_0_gram417_run24 : Option (Grid 11) := box17503_0_gram417_run24Rows.map Grid.ofRows
private theorem box17503_0_gram417_run24_eq : (box17503_0_gram417_run16.bind (run row17503Orientation.signs 7 0x9062605265716198927691849084)) = box17503_0_gram417_run24 := by decide +kernel

private theorem box17503_0_gram417_run : box17503_0_gram416_left.bind (run row17503Orientation.signs 31 0x906260526571619892769184908475a197818671725184a0612075a8518771a461949184605287a175a174a17481408184a075a851a850a887a3a381a081) = box17503_0_gram417_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x906260526571619892769184908475a197818671725184a0612075a8518771a461949184605287a175a174a17481408184a075a851a850a887a3a381a081 box17503_0_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x906260526571619892769184908475a197818671725184a0612075a8518771a461949184605287a175a174a17481 box17503_0_gram417_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x906260526571619892769184908475a197818671725184a0612075a85187 box17503_0_gram417_run16_eq (box17503_0_gram417_run24_eq)))

def box17503_0_gram417 : Tree 11 := .close 31 0x906260526571619892769184908475a197818671725184a0612075a8518771a461949184605287a175a174a17481408184a075a851a850a887a3a381a081
private theorem box17503_0_gram417_checked : box17503_0_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram416_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram417_run (by decide +kernel)

private def box17503_0_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram416_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_0_gram418_run0 : Option (Grid 11) := box17503_0_gram418_run0Rows.map Grid.ofRows
private theorem box17503_0_gram418_run0_eq : (box17503_0_gram416_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram418_run0 := by decide +kernel

private theorem box17503_0_gram418_run : box17503_0_gram416_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram418_run0 :=
  box17503_0_gram418_run0_eq

private def box17503_0_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram418_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram418_left : Option (Grid 11) := box17503_0_gram418_leftRows.map Grid.ofRows
private theorem box17503_0_gram418_left_eq : splitChild? row17503Orientation.signs box17503_0_gram418_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram418_left := by decide +kernel

private def box17503_0_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram418_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram418_right : Option (Grid 11) := box17503_0_gram418_rightRows.map Grid.ofRows
private theorem box17503_0_gram418_right_eq : splitChild? row17503Orientation.signs box17503_0_gram418_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram418_right := by decide +kernel

private def box17503_0_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram418_left.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a075a8a985954387a174a154a19381a2512150743053a851a870a850a8918487a3a381438184a0))).map Grid.toRows)
private def box17503_0_gram419_run0 : Option (Grid 11) := box17503_0_gram419_run0Rows.map Grid.ofRows
private theorem box17503_0_gram419_run0_eq : (box17503_0_gram418_left.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a075a8a985954387a174a154a19381a2512150743053a851a870a850a8918487a3a381438184a0)) = box17503_0_gram419_run0 := by decide +kernel

private def box17503_0_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram419_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a075a8a985954387a174a154a19381a2512150743053a8))).map Grid.toRows)
private def box17503_0_gram419_run8 : Option (Grid 11) := box17503_0_gram419_run8Rows.map Grid.ofRows
private theorem box17503_0_gram419_run8_eq : (box17503_0_gram419_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a075a8a985954387a174a154a19381a2512150743053a8)) = box17503_0_gram419_run8 := by decide +kernel

private def box17503_0_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram419_run8.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a075a8a9859543))).map Grid.toRows)
private def box17503_0_gram419_run16 : Option (Grid 11) := box17503_0_gram419_run16Rows.map Grid.ofRows
private theorem box17503_0_gram419_run16_eq : (box17503_0_gram419_run8.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a075a8a9859543)) = box17503_0_gram419_run16 := by decide +kernel

private def box17503_0_gram419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram419_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_0_gram419_run24 : Option (Grid 11) := box17503_0_gram419_run24Rows.map Grid.ofRows
private theorem box17503_0_gram419_run24_eq : (box17503_0_gram419_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_0_gram419_run24 := by decide +kernel

private theorem box17503_0_gram419_run : box17503_0_gram418_left.bind (run row17503Orientation.signs 26 0x21a77296a2859285728597a482a075a8a985954387a174a154a19381a2512150743053a851a870a850a8918487a3a381438184a0) = box17503_0_gram419_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a77296a2859285728597a482a075a8a985954387a174a154a19381a2512150743053a851a870a850a8918487a3a381438184a0 box17503_0_gram419_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a2859285728597a482a075a8a985954387a174a154a19381a2512150743053a8 box17503_0_gram419_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a2859285728597a482a075a8a9859543 box17503_0_gram419_run16_eq (box17503_0_gram419_run24_eq)))

def box17503_0_gram419 : Tree 11 := .close 26 0x21a77296a2859285728597a482a075a8a985954387a174a154a19381a2512150743053a851a870a850a8918487a3a381438184a0
private theorem box17503_0_gram419_checked : box17503_0_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram418_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram419_run (by decide +kernel)

private def box17503_0_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram418_right.bind (run row17503Orientation.signs 8 0x9276928572859543978182a087a175a154a193814381a25175a853a851a8918487a3a381a08184a0))).map Grid.toRows)
private def box17503_0_gram420_run0 : Option (Grid 11) := box17503_0_gram420_run0Rows.map Grid.ofRows
private theorem box17503_0_gram420_run0_eq : (box17503_0_gram418_right.bind (run row17503Orientation.signs 8 0x9276928572859543978182a087a175a154a193814381a25175a853a851a8918487a3a381a08184a0)) = box17503_0_gram420_run0 := by decide +kernel

private def box17503_0_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram420_run0.bind (run row17503Orientation.signs 8 0x9276928572859543978182a087a175a154a193814381a251))).map Grid.toRows)
private def box17503_0_gram420_run8 : Option (Grid 11) := box17503_0_gram420_run8Rows.map Grid.ofRows
private theorem box17503_0_gram420_run8_eq : (box17503_0_gram420_run0.bind (run row17503Orientation.signs 8 0x9276928572859543978182a087a175a154a193814381a251)) = box17503_0_gram420_run8 := by decide +kernel

private def box17503_0_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram420_run8.bind (run row17503Orientation.signs 4 0x9276928572859543))).map Grid.toRows)
private def box17503_0_gram420_run16 : Option (Grid 11) := box17503_0_gram420_run16Rows.map Grid.ofRows
private theorem box17503_0_gram420_run16_eq : (box17503_0_gram420_run8.bind (run row17503Orientation.signs 4 0x9276928572859543)) = box17503_0_gram420_run16 := by decide +kernel

private theorem box17503_0_gram420_run : box17503_0_gram418_right.bind (run row17503Orientation.signs 20 0x9276928572859543978182a087a175a154a193814381a25175a853a851a8918487a3a381a08184a0) = box17503_0_gram420_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276928572859543978182a087a175a154a193814381a25175a853a851a8918487a3a381a08184a0 box17503_0_gram420_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276928572859543978182a087a175a154a193814381a251 box17503_0_gram420_run8_eq (box17503_0_gram420_run16_eq))

def box17503_0_gram420 : Tree 11 := .close 20 0x9276928572859543978182a087a175a154a193814381a25175a853a851a8918487a3a381a08184a0
private theorem box17503_0_gram420_checked : box17503_0_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram418_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram420_run (by decide +kernel)

def box17503_0_gram418 : Tree 11 := .split 1 0xa041 8 10 (-103602928984983) box17503_0_gram419 box17503_0_gram420
private theorem box17503_0_gram418_checked : box17503_0_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram416_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram418_run box17503_0_gram418_left_eq box17503_0_gram418_right_eq box17503_0_gram419_checked box17503_0_gram420_checked

def box17503_0_gram416 : Tree 11 := .split 10 0x4081904184a0a0814081a08384a1a38187318031 1 10 (129615691845372) box17503_0_gram417 box17503_0_gram418
private theorem box17503_0_gram416_checked : box17503_0_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram415_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram416_run box17503_0_gram416_left_eq box17503_0_gram416_right_eq box17503_0_gram417_checked box17503_0_gram418_checked

private def box17503_0_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram415_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram421_run0 : Option (Grid 11) := box17503_0_gram421_run0Rows.map Grid.ofRows
private theorem box17503_0_gram421_run0_eq : (box17503_0_gram415_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram421_run0 := by decide +kernel

private theorem box17503_0_gram421_run : box17503_0_gram415_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram421_run0 :=
  box17503_0_gram421_run0_eq

private def box17503_0_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram421_run0 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram421_left : Option (Grid 11) := box17503_0_gram421_leftRows.map Grid.ofRows
private theorem box17503_0_gram421_left_eq : splitChild? row17503Orientation.signs box17503_0_gram421_run0 0 0 1 10 (129615691845372) false = box17503_0_gram421_left := by decide +kernel

private def box17503_0_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram421_run0 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram421_right : Option (Grid 11) := box17503_0_gram421_rightRows.map Grid.ofRows
private theorem box17503_0_gram421_right_eq : splitChild? row17503Orientation.signs box17503_0_gram421_run0 0 0 1 10 (129615691845372) true = box17503_0_gram421_right := by decide +kernel

private def box17503_0_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram421_left.bind (run row17503Orientation.signs 5 0x4381a03184a1a381a371))).map Grid.toRows)
private def box17503_0_gram422_run0 : Option (Grid 11) := box17503_0_gram422_run0Rows.map Grid.ofRows
private theorem box17503_0_gram422_run0_eq : (box17503_0_gram421_left.bind (run row17503Orientation.signs 5 0x4381a03184a1a381a371)) = box17503_0_gram422_run0 := by decide +kernel

private theorem box17503_0_gram422_run : box17503_0_gram421_left.bind (run row17503Orientation.signs 5 0x4381a03184a1a381a371) = box17503_0_gram422_run0 :=
  box17503_0_gram422_run0_eq

private def box17503_0_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram422_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram422_left : Option (Grid 11) := box17503_0_gram422_leftRows.map Grid.ofRows
private theorem box17503_0_gram422_left_eq : splitChild? row17503Orientation.signs box17503_0_gram422_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram422_left := by decide +kernel

private def box17503_0_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram422_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram422_right : Option (Grid 11) := box17503_0_gram422_rightRows.map Grid.ofRows
private theorem box17503_0_gram422_right_eq : splitChild? row17503Orientation.signs box17503_0_gram422_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram422_right := by decide +kernel

private def box17503_0_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram422_left.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453954375a154a193814381a251215075a853a891a851a850a884a1a981a381a081))).map Grid.toRows)
private def box17503_0_gram423_run0 : Option (Grid 11) := box17503_0_gram423_run0Rows.map Grid.ofRows
private theorem box17503_0_gram423_run0_eq : (box17503_0_gram422_left.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453954375a154a193814381a251215075a853a891a851a850a884a1a981a381a081)) = box17503_0_gram423_run0 := by decide +kernel

private def box17503_0_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram423_run0.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453954375a154a193814381a251215075a8))).map Grid.toRows)
private def box17503_0_gram423_run8 : Option (Grid 11) := box17503_0_gram423_run8Rows.map Grid.ofRows
private theorem box17503_0_gram423_run8_eq : (box17503_0_gram423_run0.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453954375a154a193814381a251215075a8)) = box17503_0_gram423_run8 := by decide +kernel

private def box17503_0_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram423_run8.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453))).map Grid.toRows)
private def box17503_0_gram423_run16 : Option (Grid 11) := box17503_0_gram423_run16Rows.map Grid.ofRows
private theorem box17503_0_gram423_run16_eq : (box17503_0_gram423_run8.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453)) = box17503_0_gram423_run16 := by decide +kernel

private def box17503_0_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram423_run16.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a285928597a491a4))).map Grid.toRows)
private def box17503_0_gram423_run24 : Option (Grid 11) := box17503_0_gram423_run24Rows.map Grid.ofRows
private theorem box17503_0_gram423_run24_eq : (box17503_0_gram423_run16.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a842989276a285928597a491a4)) = box17503_0_gram423_run24 := by decide +kernel

private def box17503_0_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram423_run24.bind (run row17503Orientation.signs 4 0xa24142a021303210))).map Grid.toRows)
private def box17503_0_gram423_run32 : Option (Grid 11) := box17503_0_gram423_run32Rows.map Grid.ofRows
private theorem box17503_0_gram423_run32_eq : (box17503_0_gram423_run24.bind (run row17503Orientation.signs 4 0xa24142a021303210)) = box17503_0_gram423_run32 := by decide +kernel

private theorem box17503_0_gram423_run : box17503_0_gram422_left.bind (run row17503Orientation.signs 36 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453954375a154a193814381a251215075a853a891a851a850a884a1a981a381a081) = box17503_0_gram423_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453954375a154a193814381a251215075a853a891a851a850a884a1a981a381a081 box17503_0_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453954375a154a193814381a251215075a8 box17503_0_gram423_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453 box17503_0_gram423_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa24142a02130321021a932a842989276a285928597a491a4 box17503_0_gram423_run24_eq (box17503_0_gram423_run32_eq))))

def box17503_0_gram423 : Tree 11 := .close 36 0xa24142a02130321021a932a842989276a285928597a491a474a1a371725182a082a5a98571a47453954375a154a193814381a251215075a853a891a851a850a884a1a981a381a081
private theorem box17503_0_gram423_checked : box17503_0_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram422_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram423_run (by decide +kernel)

private def box17503_0_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram422_right.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a0a985954387a175a174a154a174819381a25175a853a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram424_run0 : Option (Grid 11) := box17503_0_gram424_run0Rows.map Grid.ofRows
private theorem box17503_0_gram424_run0_eq : (box17503_0_gram422_right.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a0a985954387a175a174a154a174819381a25175a853a851a8918487a384a1a381a081)) = box17503_0_gram424_run0 := by decide +kernel

private def box17503_0_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram424_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a0a985954387a175a174a154a174819381a251))).map Grid.toRows)
private def box17503_0_gram424_run8 : Option (Grid 11) := box17503_0_gram424_run8Rows.map Grid.ofRows
private theorem box17503_0_gram424_run8_eq : (box17503_0_gram424_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a0a985954387a175a174a154a174819381a251)) = box17503_0_gram424_run8 := by decide +kernel

private def box17503_0_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram424_run8.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a0a985))).map Grid.toRows)
private def box17503_0_gram424_run16 : Option (Grid 11) := box17503_0_gram424_run16Rows.map Grid.ofRows
private theorem box17503_0_gram424_run16_eq : (box17503_0_gram424_run8.bind (run row17503Orientation.signs 8 0x21a77296a2859285728597a482a0a985)) = box17503_0_gram424_run16 := by decide +kernel

private theorem box17503_0_gram424_run : box17503_0_gram422_right.bind (run row17503Orientation.signs 24 0x21a77296a2859285728597a482a0a985954387a175a174a154a174819381a25175a853a851a8918487a384a1a381a081) = box17503_0_gram424_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a2859285728597a482a0a985954387a175a174a154a174819381a25175a853a851a8918487a384a1a381a081 box17503_0_gram424_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a2859285728597a482a0a985954387a175a174a154a174819381a251 box17503_0_gram424_run8_eq (box17503_0_gram424_run16_eq))

def box17503_0_gram424 : Tree 11 := .close 24 0x21a77296a2859285728597a482a0a985954387a175a174a154a174819381a25175a853a851a8918487a384a1a381a081
private theorem box17503_0_gram424_checked : box17503_0_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram422_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram424_run (by decide +kernel)

def box17503_0_gram422 : Tree 11 := .split 5 0x4381a03184a1a381a371 8 10 (-103602928984983) box17503_0_gram423 box17503_0_gram424
private theorem box17503_0_gram422_checked : box17503_0_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram421_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram422_run box17503_0_gram422_left_eq box17503_0_gram422_right_eq box17503_0_gram423_checked box17503_0_gram424_checked

private def box17503_0_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram421_right.bind (run row17503Orientation.signs 7 0xa9819381438191a451a484a1a371))).map Grid.toRows)
private def box17503_0_gram425_run0 : Option (Grid 11) := box17503_0_gram425_run0Rows.map Grid.ofRows
private theorem box17503_0_gram425_run0_eq : (box17503_0_gram421_right.bind (run row17503Orientation.signs 7 0xa9819381438191a451a484a1a371)) = box17503_0_gram425_run0 := by decide +kernel

private theorem box17503_0_gram425_run : box17503_0_gram421_right.bind (run row17503Orientation.signs 7 0xa9819381438191a451a484a1a371) = box17503_0_gram425_run0 :=
  box17503_0_gram425_run0_eq

private def box17503_0_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram425_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram425_left : Option (Grid 11) := box17503_0_gram425_leftRows.map Grid.ofRows
private theorem box17503_0_gram425_left_eq : splitChild? row17503Orientation.signs box17503_0_gram425_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram425_left := by decide +kernel

private def box17503_0_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram425_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram425_right : Option (Grid 11) := box17503_0_gram425_rightRows.map Grid.ofRows
private theorem box17503_0_gram425_right_eq : splitChild? row17503Orientation.signs box17503_0_gram425_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram425_right := by decide +kernel

private def box17503_0_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram425_left.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251a98574539543504375a154a193814381408175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram426_run0 : Option (Grid 11) := box17503_0_gram426_run0Rows.map Grid.ofRows
private theorem box17503_0_gram426_run0_eq : (box17503_0_gram425_left.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251a98574539543504375a154a193814381408175a853a891a851a884a1a381)) = box17503_0_gram426_run0 := by decide +kernel

private def box17503_0_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram426_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251a98574539543504375a154a19381))).map Grid.toRows)
private def box17503_0_gram426_run8 : Option (Grid 11) := box17503_0_gram426_run8Rows.map Grid.ofRows
private theorem box17503_0_gram426_run8_eq : (box17503_0_gram426_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a17251a98574539543504375a154a19381)) = box17503_0_gram426_run8 := by decide +kernel

private def box17503_0_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram426_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a1))).map Grid.toRows)
private def box17503_0_gram426_run16 : Option (Grid 11) := box17503_0_gram426_run16Rows.map Grid.ofRows
private theorem box17503_0_gram426_run16_eq : (box17503_0_gram426_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a98190819031927697a491a474a1)) = box17503_0_gram426_run16 := by decide +kernel

private def box17503_0_gram426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram426_run16.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_0_gram426_run24 : Option (Grid 11) := box17503_0_gram426_run24Rows.map Grid.ofRows
private theorem box17503_0_gram426_run24_eq : (box17503_0_gram426_run16.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_0_gram426_run24 := by decide +kernel

private theorem box17503_0_gram426_run : box17503_0_gram425_left.bind (run row17503Orientation.signs 26 0x905292a1a291a98190819031927697a491a474a17251a98574539543504375a154a193814381408175a853a891a851a884a1a381) = box17503_0_gram426_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292a1a291a98190819031927697a491a474a17251a98574539543504375a154a193814381408175a853a891a851a884a1a381 box17503_0_gram426_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1a291a98190819031927697a491a474a17251a98574539543504375a154a19381 box17503_0_gram426_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a291a98190819031927697a491a474a1 box17503_0_gram426_run16_eq (box17503_0_gram426_run24_eq)))

def box17503_0_gram426 : Tree 11 := .close 26 0x905292a1a291a98190819031927697a491a474a17251a98574539543504375a154a193814381408175a853a891a851a884a1a381
private theorem box17503_0_gram426_checked : box17503_0_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram425_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram426_run (by decide +kernel)

private def box17503_0_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram425_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a491a474a1725182a0a9857453954375a154a1a251215075a853a851a850a8a381a081))).map Grid.toRows)
private def box17503_0_gram427_run0 : Option (Grid 11) := box17503_0_gram427_run0Rows.map Grid.ofRows
private theorem box17503_0_gram427_run0_eq : (box17503_0_gram425_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a491a474a1725182a0a9857453954375a154a1a251215075a853a851a850a8a381a081)) = box17503_0_gram427_run0 := by decide +kernel

private def box17503_0_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram427_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a491a474a1725182a0a9857453954375a154a1))).map Grid.toRows)
private def box17503_0_gram427_run8 : Option (Grid 11) := box17503_0_gram427_run8Rows.map Grid.ofRows
private theorem box17503_0_gram427_run8_eq : (box17503_0_gram427_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a491a474a1725182a0a9857453954375a154a1)) = box17503_0_gram427_run8 := by decide +kernel

private def box17503_0_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram427_run8.bind (run row17503Orientation.signs 7 0x312021a932a89276a28597a491a4))).map Grid.toRows)
private def box17503_0_gram427_run16 : Option (Grid 11) := box17503_0_gram427_run16Rows.map Grid.ofRows
private theorem box17503_0_gram427_run16_eq : (box17503_0_gram427_run8.bind (run row17503Orientation.signs 7 0x312021a932a89276a28597a491a4)) = box17503_0_gram427_run16 := by decide +kernel

private theorem box17503_0_gram427_run : box17503_0_gram425_right.bind (run row17503Orientation.signs 23 0x312021a932a89276a28597a491a474a1725182a0a9857453954375a154a1a251215075a853a851a850a8a381a081) = box17503_0_gram427_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312021a932a89276a28597a491a474a1725182a0a9857453954375a154a1a251215075a853a851a850a8a381a081 box17503_0_gram427_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a932a89276a28597a491a474a1725182a0a9857453954375a154a1 box17503_0_gram427_run8_eq (box17503_0_gram427_run16_eq))

def box17503_0_gram427 : Tree 11 := .close 23 0x312021a932a89276a28597a491a474a1725182a0a9857453954375a154a1a251215075a853a851a850a8a381a081
private theorem box17503_0_gram427_checked : box17503_0_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram425_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram427_run (by decide +kernel)

def box17503_0_gram425 : Tree 11 := .split 7 0xa9819381438191a451a484a1a371 8 10 (-103602928984983) box17503_0_gram426 box17503_0_gram427
private theorem box17503_0_gram425_checked : box17503_0_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram421_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram425_run box17503_0_gram425_left_eq box17503_0_gram425_right_eq box17503_0_gram426_checked box17503_0_gram427_checked

def box17503_0_gram421 : Tree 11 := .split 1 0x8031 1 10 (129615691845372) box17503_0_gram422 box17503_0_gram425
private theorem box17503_0_gram421_checked : box17503_0_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram415_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram421_run box17503_0_gram421_left_eq box17503_0_gram421_right_eq box17503_0_gram422_checked box17503_0_gram425_checked

def box17503_0_gram415 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram416 box17503_0_gram421
private theorem box17503_0_gram415_checked : box17503_0_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram395_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram415_run box17503_0_gram415_left_eq box17503_0_gram415_right_eq box17503_0_gram416_checked box17503_0_gram421_checked

def box17503_0_gram395 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-116609310415178) box17503_0_gram396 box17503_0_gram415
theorem box17503_0_gram395_checked : box17503_0_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram375_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram395_run box17503_0_gram395_left_eq box17503_0_gram395_right_eq box17503_0_gram396_checked box17503_0_gram415_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
