module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram739_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_8_gram740_run0 : Option (Grid 12) := box27686_8_gram740_run0Rows.map Grid.ofRows
private theorem box27686_8_gram740_run0_eq : (box27686_8_gram739_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_8_gram740_run0 := by decide +kernel

private theorem box27686_8_gram740_run : box27686_8_gram739_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_8_gram740_run0 :=
  box27686_8_gram740_run0_eq

private def box27686_8_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram740_run0 0 0 1 10 (182007169120735) false).map Grid.toRows)
private def box27686_8_gram740_left : Option (Grid 12) := box27686_8_gram740_leftRows.map Grid.ofRows
private theorem box27686_8_gram740_left_eq : splitChild? row27686Orientation.signs box27686_8_gram740_run0 0 0 1 10 (182007169120735) false = box27686_8_gram740_left := by decide +kernel

private def box27686_8_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram740_run0 0 0 1 10 (182007169120735) true).map Grid.toRows)
private def box27686_8_gram740_right : Option (Grid 12) := box27686_8_gram740_rightRows.map Grid.ofRows
private theorem box27686_8_gram740_right_eq : splitChild? row27686Orientation.signs box27686_8_gram740_run0 0 0 1 10 (182007169120735) true = box27686_8_gram740_right := by decide +kernel

private def box27686_8_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram740_left.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27686_8_gram741_run0 : Option (Grid 12) := box27686_8_gram741_run0Rows.map Grid.ofRows
private theorem box27686_8_gram741_run0_eq : (box27686_8_gram740_left.bind (run row27686Orientation.signs 1 0xa931)) = box27686_8_gram741_run0 := by decide +kernel

private theorem box27686_8_gram741_run : box27686_8_gram740_left.bind (run row27686Orientation.signs 1 0xa931) = box27686_8_gram741_run0 :=
  box27686_8_gram741_run0_eq

private def box27686_8_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram741_run0 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram741_left : Option (Grid 12) := box27686_8_gram741_leftRows.map Grid.ofRows
private theorem box27686_8_gram741_left_eq : splitChild? row27686Orientation.signs box27686_8_gram741_run0 0 0 1 7 (-88234466724836) false = box27686_8_gram741_left := by decide +kernel

private def box27686_8_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram741_run0 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram741_right : Option (Grid 12) := box27686_8_gram741_rightRows.map Grid.ofRows
private theorem box27686_8_gram741_right_eq : splitChild? row27686Orientation.signs box27686_8_gram741_run0 0 0 1 7 (-88234466724836) true = box27686_8_gram741_right := by decide +kernel

private def box27686_8_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram741_left.bind (run row27686Orientation.signs 6 0x9230a3419574a47154714371))).map Grid.toRows)
private def box27686_8_gram742_run0 : Option (Grid 12) := box27686_8_gram742_run0Rows.map Grid.ofRows
private theorem box27686_8_gram742_run0_eq : (box27686_8_gram741_left.bind (run row27686Orientation.signs 6 0x9230a3419574a47154714371)) = box27686_8_gram742_run0 := by decide +kernel

private theorem box27686_8_gram742_run : box27686_8_gram741_left.bind (run row27686Orientation.signs 6 0x9230a3419574a47154714371) = box27686_8_gram742_run0 :=
  box27686_8_gram742_run0_eq

private def box27686_8_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram742_run0 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram742_left : Option (Grid 12) := box27686_8_gram742_leftRows.map Grid.ofRows
private theorem box27686_8_gram742_left_eq : splitChild? row27686Orientation.signs box27686_8_gram742_run0 0 0 3 7 (24712096802127) false = box27686_8_gram742_left := by decide +kernel

private def box27686_8_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram742_run0 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram742_right : Option (Grid 12) := box27686_8_gram742_rightRows.map Grid.ofRows
private theorem box27686_8_gram742_right_eq : splitChild? row27686Orientation.signs box27686_8_gram742_run0 0 0 3 7 (24712096802127) true = box27686_8_gram742_right := by decide +kernel

private def box27686_8_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram742_left.bind (run row27686Orientation.signs 6 0x97a3a940a05187a350737031))).map Grid.toRows)
private def box27686_8_gram743_run0 : Option (Grid 12) := box27686_8_gram743_run0Rows.map Grid.ofRows
private theorem box27686_8_gram743_run0_eq : (box27686_8_gram742_left.bind (run row27686Orientation.signs 6 0x97a3a940a05187a350737031)) = box27686_8_gram743_run0 := by decide +kernel

private theorem box27686_8_gram743_run : box27686_8_gram742_left.bind (run row27686Orientation.signs 6 0x97a3a940a05187a350737031) = box27686_8_gram743_run0 :=
  box27686_8_gram743_run0_eq

private def box27686_8_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram743_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram743_left : Option (Grid 12) := box27686_8_gram743_leftRows.map Grid.ofRows
private theorem box27686_8_gram743_left_eq : splitChild? row27686Orientation.signs box27686_8_gram743_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram743_left := by decide +kernel

private def box27686_8_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram743_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram743_right : Option (Grid 12) := box27686_8_gram743_rightRows.map Grid.ofRows
private theorem box27686_8_gram743_right_eq : splitChild? row27686Orientation.signs box27686_8_gram743_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram743_right := by decide +kernel

private def box27686_8_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram743_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a3b573ba32b7a8b398b2658793ba83b7839873b573527392a09740b7a8b39875a38793b783987390735371974087a375a392a38793a983a273a34140313270a94097409810a07380739143a47143717031))).map Grid.toRows)
private def box27686_8_gram744_run0 : Option (Grid 12) := box27686_8_gram744_run0Rows.map Grid.ofRows
private theorem box27686_8_gram744_run0_eq : (box27686_8_gram743_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a3b573ba32b7a8b398b2658793ba83b7839873b573527392a09740b7a8b39875a38793b783987390735371974087a375a392a38793a983a273a34140313270a94097409810a07380739143a47143717031)) = box27686_8_gram744_run0 := by decide +kernel

private def box27686_8_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram744_run0.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a3b573ba32b7a8b398b2658793ba83b783))).map Grid.toRows)
private def box27686_8_gram744_run32 : Option (Grid 12) := box27686_8_gram744_run32Rows.map Grid.ofRows
private theorem box27686_8_gram744_run32_eq : (box27686_8_gram744_run0.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a3b573ba32b7a8b398b2658793ba83b783)) = box27686_8_gram744_run32 := by decide +kernel

private theorem box27686_8_gram744_run : box27686_8_gram743_left.bind (run row27686Orientation.signs 51 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a3b573ba32b7a8b398b2658793ba83b7839873b573527392a09740b7a8b39875a38793b783987390735371974087a375a392a38793a983a273a34140313270a94097409810a07380739143a47143717031) = box27686_8_gram744_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a3b573ba32b7a8b398b2658793ba83b7839873b573527392a09740b7a8b39875a38793b783987390735371974087a375a392a38793a983a273a34140313270a94097409810a07380739143a47143717031 box27686_8_gram744_run0_eq (box27686_8_gram744_run32_eq)

def box27686_8_gram744 : Tree 12 := .close 51 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a3b573ba32b7a8b398b2658793ba83b7839873b573527392a09740b7a8b39875a38793b783987390735371974087a375a392a38793a983a273a34140313270a94097409810a07380739143a47143717031
private theorem box27686_8_gram744_checked : box27686_8_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram743_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram744_run (by decide +kernel)

private def box27686_8_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram743_right.bind (run row27686Orientation.signs 32 0x769396737692967263729762769196b861a5a651a621862186b996b861a592a39671a651a621862192a09740914061a590a39873827376a2a621a940974061a590a387939873a621a940974061a5a675a6536352a051503163205273605253715273984087a375a3a2732173a073807384715371a3414031327084a7914375a1a471637143717031))).map Grid.toRows)
private def box27686_8_gram745_run0 : Option (Grid 12) := box27686_8_gram745_run0Rows.map Grid.ofRows
private theorem box27686_8_gram745_run0_eq : (box27686_8_gram743_right.bind (run row27686Orientation.signs 32 0x769396737692967263729762769196b861a5a651a621862186b996b861a592a39671a651a621862192a09740914061a590a39873827376a2a621a940974061a590a387939873a621a940974061a5a675a6536352a051503163205273605253715273984087a375a3a2732173a073807384715371a3414031327084a7914375a1a471637143717031)) = box27686_8_gram745_run0 := by decide +kernel

private def box27686_8_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram745_run0.bind (run row27686Orientation.signs 32 0x769396737692967263729762769196b861a5a651a621862186b996b861a592a39671a651a621862192a09740914061a590a39873827376a2a621a940974061a590a387939873a621))).map Grid.toRows)
private def box27686_8_gram745_run32 : Option (Grid 12) := box27686_8_gram745_run32Rows.map Grid.ofRows
private theorem box27686_8_gram745_run32_eq : (box27686_8_gram745_run0.bind (run row27686Orientation.signs 32 0x769396737692967263729762769196b861a5a651a621862186b996b861a592a39671a651a621862192a09740914061a590a39873827376a2a621a940974061a590a387939873a621)) = box27686_8_gram745_run32 := by decide +kernel

private def box27686_8_gram745_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram745_run32.bind (run row27686Orientation.signs 4 0x7693967376929672))).map Grid.toRows)
private def box27686_8_gram745_run64 : Option (Grid 12) := box27686_8_gram745_run64Rows.map Grid.ofRows
private theorem box27686_8_gram745_run64_eq : (box27686_8_gram745_run32.bind (run row27686Orientation.signs 4 0x7693967376929672)) = box27686_8_gram745_run64 := by decide +kernel

private theorem box27686_8_gram745_run : box27686_8_gram743_right.bind (run row27686Orientation.signs 68 0x769396737692967263729762769196b861a5a651a621862186b996b861a592a39671a651a621862192a09740914061a590a39873827376a2a621a940974061a590a387939873a621a940974061a5a675a6536352a051503163205273605253715273984087a375a3a2732173a073807384715371a3414031327084a7914375a1a471637143717031) = box27686_8_gram745_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x769396737692967263729762769196b861a5a651a621862186b996b861a592a39671a651a621862192a09740914061a590a39873827376a2a621a940974061a590a387939873a621a940974061a5a675a6536352a051503163205273605253715273984087a375a3a2732173a073807384715371a3414031327084a7914375a1a471637143717031 box27686_8_gram745_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x769396737692967263729762769196b861a5a651a621862186b996b861a592a39671a651a621862192a09740914061a590a39873827376a2a621a940974061a590a387939873a621 box27686_8_gram745_run32_eq (box27686_8_gram745_run64_eq))

def box27686_8_gram745 : Tree 12 := .close 68 0x769396737692967263729762769196b861a5a651a621862186b996b861a592a39671a651a621862192a09740914061a590a39873827376a2a621a940974061a590a387939873a621a940974061a5a675a6536352a051503163205273605253715273984087a375a3a2732173a073807384715371a3414031327084a7914375a1a471637143717031
private theorem box27686_8_gram745_checked : box27686_8_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram745_run (by decide +kernel)

def box27686_8_gram743 : Tree 12 := .split 6 0x97a3a940a05187a350737031 1 7 (-99956054524324) box27686_8_gram744 box27686_8_gram745
private theorem box27686_8_gram743_checked : box27686_8_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram743_run box27686_8_gram743_left_eq box27686_8_gram743_right_eq box27686_8_gram744_checked box27686_8_gram745_checked

private def box27686_8_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram742_right.bind (run row27686Orientation.signs 10 0x84a797a387a3a3414031a940a073507343717031))).map Grid.toRows)
private def box27686_8_gram746_run0 : Option (Grid 12) := box27686_8_gram746_run0Rows.map Grid.ofRows
private theorem box27686_8_gram746_run0_eq : (box27686_8_gram742_right.bind (run row27686Orientation.signs 10 0x84a797a387a3a3414031a940a073507343717031)) = box27686_8_gram746_run0 := by decide +kernel

private theorem box27686_8_gram746_run : box27686_8_gram742_right.bind (run row27686Orientation.signs 10 0x84a797a387a3a3414031a940a073507343717031) = box27686_8_gram746_run0 :=
  box27686_8_gram746_run0_eq

private def box27686_8_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram746_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram746_left : Option (Grid 12) := box27686_8_gram746_leftRows.map Grid.ofRows
private theorem box27686_8_gram746_left_eq : splitChild? row27686Orientation.signs box27686_8_gram746_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram746_left := by decide +kernel

private def box27686_8_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram746_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram746_right : Option (Grid 12) := box27686_8_gram746_rightRows.map Grid.ofRows
private theorem box27686_8_gram746_right_eq : splitChild? row27686Orientation.signs box27686_8_gram746_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram746_right := by decide +kernel

private def box27686_8_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram746_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba3232a0b7a8b398b265ba83b7839873b573a273527332a09740b7a8b39875a38793b7839873a27390735371974087a375a3879390735371a051a34140313270984097408073a471847143717031))).map Grid.toRows)
private def box27686_8_gram747_run0 : Option (Grid 12) := box27686_8_gram747_run0Rows.map Grid.ofRows
private theorem box27686_8_gram747_run0_eq : (box27686_8_gram746_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba3232a0b7a8b398b265ba83b7839873b573a273527332a09740b7a8b39875a38793b7839873a27390735371974087a375a3879390735371a051a34140313270984097408073a471847143717031)) = box27686_8_gram747_run0 := by decide +kernel

private def box27686_8_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram747_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573ba3232a0b7a8b398b265ba83b783))).map Grid.toRows)
private def box27686_8_gram747_run32 : Option (Grid 12) := box27686_8_gram747_run32Rows.map Grid.ofRows
private theorem box27686_8_gram747_run32_eq : (box27686_8_gram747_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573ba3232a0b7a8b398b265ba83b783)) = box27686_8_gram747_run32 := by decide +kernel

private theorem box27686_8_gram747_run : box27686_8_gram746_left.bind (run row27686Orientation.signs 42 0x52b6b2a3b573ba3232a0b7a8b398b265ba83b7839873b573a273527332a09740b7a8b39875a38793b7839873a27390735371974087a375a3879390735371a051a34140313270984097408073a471847143717031) = box27686_8_gram747_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b2a3b573ba3232a0b7a8b398b265ba83b7839873b573a273527332a09740b7a8b39875a38793b7839873a27390735371974087a375a3879390735371a051a34140313270984097408073a471847143717031 box27686_8_gram747_run0_eq (box27686_8_gram747_run32_eq)

def box27686_8_gram747 : Tree 12 := .close 42 0x52b6b2a3b573ba3232a0b7a8b398b265ba83b7839873b573a273527332a09740b7a8b39875a38793b7839873a27390735371974087a375a3879390735371a051a34140313270984097408073a471847143717031
private theorem box27686_8_gram747_checked : box27686_8_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram746_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram747_run (by decide +kernel)

private def box27686_8_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram746_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a6218621a9409740914086b996b861a590a38193987376a296715371a651a6218621a9409740914061a581939873827352739073807376a2a0515031a6219740914061a5a67575a39073a6536352537175a38793987352735371974087a375a3a273217363725371a34140313270984075a380739143a47184716371537143717031))).map Grid.toRows)
private def box27686_8_gram748_run0 : Option (Grid 12) := box27686_8_gram748_run0Rows.map Grid.ofRows
private theorem box27686_8_gram748_run0_eq : (box27686_8_gram746_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a6218621a9409740914086b996b861a590a38193987376a296715371a651a6218621a9409740914061a581939873827352739073807376a2a0515031a6219740914061a5a67575a39073a6536352537175a38793987352735371974087a375a3a273217363725371a34140313270984075a380739143a47184716371537143717031)) = box27686_8_gram748_run0 := by decide +kernel

private def box27686_8_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram748_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a6218621a9409740914086b996b861a590a38193987376a296715371a651a6218621a9409740914061a581939873827352739073807376a2a0515031a62197409140))).map Grid.toRows)
private def box27686_8_gram748_run32 : Option (Grid 12) := box27686_8_gram748_run32Rows.map Grid.ofRows
private theorem box27686_8_gram748_run32_eq : (box27686_8_gram748_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a6218621a9409740914086b996b861a590a38193987376a296715371a651a6218621a9409740914061a581939873827352739073807376a2a0515031a62197409140)) = box27686_8_gram748_run32 := by decide +kernel

private def box27686_8_gram748_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram748_run32.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a621))).map Grid.toRows)
private def box27686_8_gram748_run64 : Option (Grid 12) := box27686_8_gram748_run64Rows.map Grid.ofRows
private theorem box27686_8_gram748_run64_eq : (box27686_8_gram748_run32.bind (run row27686Orientation.signs 32 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a621)) = box27686_8_gram748_run64 := by decide +kernel

private def box27686_8_gram748_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram748_run64.bind (run row27686Orientation.signs 1 0xa096))).map Grid.toRows)
private def box27686_8_gram748_run96 : Option (Grid 12) := box27686_8_gram748_run96Rows.map Grid.ofRows
private theorem box27686_8_gram748_run96_eq : (box27686_8_gram748_run64.bind (run row27686Orientation.signs 1 0xa096)) = box27686_8_gram748_run96 := by decide +kernel

private theorem box27686_8_gram748_run : box27686_8_gram746_right.bind (run row27686Orientation.signs 97 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a6218621a9409740914086b996b861a590a38193987376a296715371a651a6218621a9409740914061a581939873827352739073807376a2a0515031a6219740914061a5a67575a39073a6536352537175a38793987352735371974087a375a3a273217363725371a34140313270984075a380739143a47184716371537143717031) = box27686_8_gram748_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a6218621a9409740914086b996b861a590a38193987376a296715371a651a6218621a9409740914061a581939873827352739073807376a2a0515031a6219740914061a5a67575a39073a6536352537175a38793987352735371974087a375a3a273217363725371a34140313270984075a380739143a47184716371537143717031 box27686_8_gram748_run0_eq (run_from_eq row27686Orientation.signs 32 33 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a6218621a9409740914086b996b861a590a38193987376a296715371a651a6218621a9409740914061a581939873827352739073807376a2a0515031a62197409140 box27686_8_gram748_run32_eq (run_from_eq row27686Orientation.signs 32 1 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a621 box27686_8_gram748_run64_eq (box27686_8_gram748_run96_eq)))

def box27686_8_gram748 : Tree 12 := .close 97 0xa09696a5a695a96590a3a69396839573637260729562769196816081a651a621862192a0a9409740914086b996b861a592a390a3819398739671a651a0515031a6218621a9409740914086b996b861a590a38193987376a296715371a651a6218621a9409740914061a581939873827352739073807376a2a0515031a6219740914061a5a67575a39073a6536352537175a38793987352735371974087a375a3a273217363725371a34140313270984075a380739143a47184716371537143717031
private theorem box27686_8_gram748_checked : box27686_8_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram748_run (by decide +kernel)

def box27686_8_gram746 : Tree 12 := .split 10 0x84a797a387a3a3414031a940a073507343717031 1 7 (-99956054524324) box27686_8_gram747 box27686_8_gram748
private theorem box27686_8_gram746_checked : box27686_8_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram746_run box27686_8_gram746_left_eq box27686_8_gram746_right_eq box27686_8_gram747_checked box27686_8_gram748_checked

def box27686_8_gram742 : Tree 12 := .split 6 0x9230a3419574a47154714371 3 7 (24712096802127) box27686_8_gram743 box27686_8_gram746
private theorem box27686_8_gram742_checked : box27686_8_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram741_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram742_run box27686_8_gram742_left_eq box27686_8_gram742_right_eq box27686_8_gram743_checked box27686_8_gram746_checked

private def box27686_8_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram741_right.bind (run row27686Orientation.signs 9 0x9230a341327043a787a1a471a37143717031))).map Grid.toRows)
private def box27686_8_gram749_run0 : Option (Grid 12) := box27686_8_gram749_run0Rows.map Grid.ofRows
private theorem box27686_8_gram749_run0_eq : (box27686_8_gram741_right.bind (run row27686Orientation.signs 9 0x9230a341327043a787a1a471a37143717031)) = box27686_8_gram749_run0 := by decide +kernel

private theorem box27686_8_gram749_run : box27686_8_gram741_right.bind (run row27686Orientation.signs 9 0x9230a341327043a787a1a471a37143717031) = box27686_8_gram749_run0 :=
  box27686_8_gram749_run0_eq

private def box27686_8_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram749_run0 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram749_left : Option (Grid 12) := box27686_8_gram749_leftRows.map Grid.ofRows
private theorem box27686_8_gram749_left_eq : splitChild? row27686Orientation.signs box27686_8_gram749_run0 0 0 3 7 (24712096802127) false = box27686_8_gram749_left := by decide +kernel

private def box27686_8_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram749_run0 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram749_right : Option (Grid 12) := box27686_8_gram749_rightRows.map Grid.ofRows
private theorem box27686_8_gram749_right_eq : splitChild? row27686Orientation.signs box27686_8_gram749_run0 0 0 3 7 (24712096802127) true = box27686_8_gram749_right := by decide +kernel

private def box27686_8_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram749_left.bind (run row27686Orientation.signs 31 0x82a132a0a2735273217332a0a27332a087a375a3a273a07332a0a9405371a341a031403184a743a787a375a3a2736372a34132a0a273a073537143717031))).map Grid.toRows)
private def box27686_8_gram750_run0 : Option (Grid 12) := box27686_8_gram750_run0Rows.map Grid.ofRows
private theorem box27686_8_gram750_run0_eq : (box27686_8_gram749_left.bind (run row27686Orientation.signs 31 0x82a132a0a2735273217332a0a27332a087a375a3a273a07332a0a9405371a341a031403184a743a787a375a3a2736372a34132a0a273a073537143717031)) = box27686_8_gram750_run0 := by decide +kernel

private theorem box27686_8_gram750_run : box27686_8_gram749_left.bind (run row27686Orientation.signs 31 0x82a132a0a2735273217332a0a27332a087a375a3a273a07332a0a9405371a341a031403184a743a787a375a3a2736372a34132a0a273a073537143717031) = box27686_8_gram750_run0 :=
  box27686_8_gram750_run0_eq

private def box27686_8_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram750_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram750_left : Option (Grid 12) := box27686_8_gram750_leftRows.map Grid.ofRows
private theorem box27686_8_gram750_left_eq : splitChild? row27686Orientation.signs box27686_8_gram750_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram750_left := by decide +kernel

private def box27686_8_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram750_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram750_right : Option (Grid 12) := box27686_8_gram750_rightRows.map Grid.ofRows
private theorem box27686_8_gram750_right_eq : splitChild? row27686Orientation.signs box27686_8_gram750_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram750_right := by decide +kernel

private def box27686_8_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram750_left.bind (run row27686Orientation.signs 32 0xa965a97495749754a693a953975395626352967195715471a651762192a032a0a9409740914096b861a575a392a390a39873a273527321739143956296715371a051a34150314031a621862132a0a940974043a761a5a67597a387a375a392a390a3a27382732173a073914376a25371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031))).map Grid.toRows)
private def box27686_8_gram751_run0 : Option (Grid 12) := box27686_8_gram751_run0Rows.map Grid.ofRows
private theorem box27686_8_gram751_run0_eq : (box27686_8_gram750_left.bind (run row27686Orientation.signs 32 0xa965a97495749754a693a953975395626352967195715471a651762192a032a0a9409740914096b861a575a392a390a39873a273527321739143956296715371a051a34150314031a621862132a0a940974043a761a5a67597a387a375a392a390a3a27382732173a073914376a25371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031)) = box27686_8_gram751_run0 := by decide +kernel

private def box27686_8_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram751_run0.bind (run row27686Orientation.signs 32 0xa965a97495749754a693a953975395626352967195715471a651762192a032a0a9409740914096b861a575a392a390a39873a273527321739143956296715371a051a34150314031a621862132a0a940974043a761a5a67597a387a375a3))).map Grid.toRows)
private def box27686_8_gram751_run32 : Option (Grid 12) := box27686_8_gram751_run32Rows.map Grid.ofRows
private theorem box27686_8_gram751_run32_eq : (box27686_8_gram751_run0.bind (run row27686Orientation.signs 32 0xa965a97495749754a693a953975395626352967195715471a651762192a032a0a9409740914096b861a575a392a390a39873a273527321739143956296715371a051a34150314031a621862132a0a940974043a761a5a67597a387a375a3)) = box27686_8_gram751_run32 := by decide +kernel

private def box27686_8_gram751_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram751_run32.bind (run row27686Orientation.signs 15 0xa965a97495749754a693a953975395626352967195715471a651762192a0))).map Grid.toRows)
private def box27686_8_gram751_run64 : Option (Grid 12) := box27686_8_gram751_run64Rows.map Grid.ofRows
private theorem box27686_8_gram751_run64_eq : (box27686_8_gram751_run32.bind (run row27686Orientation.signs 15 0xa965a97495749754a693a953975395626352967195715471a651762192a0)) = box27686_8_gram751_run64 := by decide +kernel

private theorem box27686_8_gram751_run : box27686_8_gram750_left.bind (run row27686Orientation.signs 79 0xa965a97495749754a693a953975395626352967195715471a651762192a032a0a9409740914096b861a575a392a390a39873a273527321739143956296715371a051a34150314031a621862132a0a940974043a761a5a67597a387a375a392a390a3a27382732173a073914376a25371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031) = box27686_8_gram751_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xa965a97495749754a693a953975395626352967195715471a651762192a032a0a9409740914096b861a575a392a390a39873a273527321739143956296715371a051a34150314031a621862132a0a940974043a761a5a67597a387a375a392a390a3a27382732173a073914376a25371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031 box27686_8_gram751_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xa965a97495749754a693a953975395626352967195715471a651762192a032a0a9409740914096b861a575a392a390a39873a273527321739143956296715371a051a34150314031a621862132a0a940974043a761a5a67597a387a375a3 box27686_8_gram751_run32_eq (box27686_8_gram751_run64_eq))

def box27686_8_gram751 : Tree 12 := .close 79 0xa965a97495749754a693a953975395626352967195715471a651762192a032a0a9409740914096b861a575a392a390a39873a273527321739143956296715371a051a34150314031a621862132a0a940974043a761a5a67597a387a375a392a390a3a27382732173a073914376a25371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031
private theorem box27686_8_gram751_checked : box27686_8_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram750_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram751_run (by decide +kernel)

private def box27686_8_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram750_right.bind (run row27686Orientation.signs 32 0x62959675976592659574975475a3527397539562965296719571547153719741a3419731762192a032a0a9409540914061a5a675957475a392a390a3a27352732173a0735073914376a2a47154715371a051a34150314031a62132a0a9402130321043a761a575a390a3a273a1732173a0735073a6536352a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram752_run0 : Option (Grid 12) := box27686_8_gram752_run0Rows.map Grid.ofRows
private theorem box27686_8_gram752_run0_eq : (box27686_8_gram750_right.bind (run row27686Orientation.signs 32 0x62959675976592659574975475a3527397539562965296719571547153719741a3419731762192a032a0a9409540914061a5a675957475a392a390a3a27352732173a0735073914376a2a47154715371a051a34150314031a62132a0a9402130321043a761a575a390a3a273a1732173a0735073a6536352a471a371537143717031)) = box27686_8_gram752_run0 := by decide +kernel

private def box27686_8_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram752_run0.bind (run row27686Orientation.signs 32 0x62959675976592659574975475a3527397539562965296719571547153719741a3419731762192a032a0a9409540914061a5a675957475a392a390a3a27352732173))).map Grid.toRows)
private def box27686_8_gram752_run32 : Option (Grid 12) := box27686_8_gram752_run32Rows.map Grid.ofRows
private theorem box27686_8_gram752_run32_eq : (box27686_8_gram752_run0.bind (run row27686Orientation.signs 32 0x62959675976592659574975475a3527397539562965296719571547153719741a3419731762192a032a0a9409540914061a5a675957475a392a390a3a27352732173)) = box27686_8_gram752_run32 := by decide +kernel

private def box27686_8_gram752_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram752_run32.bind (run row27686Orientation.signs 1 0x6295))).map Grid.toRows)
private def box27686_8_gram752_run64 : Option (Grid 12) := box27686_8_gram752_run64Rows.map Grid.ofRows
private theorem box27686_8_gram752_run64_eq : (box27686_8_gram752_run32.bind (run row27686Orientation.signs 1 0x6295)) = box27686_8_gram752_run64 := by decide +kernel

private theorem box27686_8_gram752_run : box27686_8_gram750_right.bind (run row27686Orientation.signs 65 0x62959675976592659574975475a3527397539562965296719571547153719741a3419731762192a032a0a9409540914061a5a675957475a392a390a3a27352732173a0735073914376a2a47154715371a051a34150314031a62132a0a9402130321043a761a575a390a3a273a1732173a0735073a6536352a471a371537143717031) = box27686_8_gram752_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x62959675976592659574975475a3527397539562965296719571547153719741a3419731762192a032a0a9409540914061a5a675957475a392a390a3a27352732173a0735073914376a2a47154715371a051a34150314031a62132a0a9402130321043a761a575a390a3a273a1732173a0735073a6536352a471a371537143717031 box27686_8_gram752_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x62959675976592659574975475a3527397539562965296719571547153719741a3419731762192a032a0a9409540914061a5a675957475a392a390a3a27352732173 box27686_8_gram752_run32_eq (box27686_8_gram752_run64_eq))

def box27686_8_gram752 : Tree 12 := .close 65 0x62959675976592659574975475a3527397539562965296719571547153719741a3419731762192a032a0a9409540914061a5a675957475a392a390a3a27352732173a0735073914376a2a47154715371a051a34150314031a62132a0a9402130321043a761a575a390a3a273a1732173a0735073a6536352a471a371537143717031
private theorem box27686_8_gram752_checked : box27686_8_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram750_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram752_run (by decide +kernel)

def box27686_8_gram750 : Tree 12 := .split 31 0x82a132a0a2735273217332a0a27332a087a375a3a273a07332a0a9405371a341a031403184a743a787a375a3a2736372a34132a0a273a073537143717031 1 7 (-76512878925349) box27686_8_gram751 box27686_8_gram752
private theorem box27686_8_gram750_checked : box27686_8_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram749_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram750_run box27686_8_gram750_left_eq box27686_8_gram750_right_eq box27686_8_gram751_checked box27686_8_gram752_checked

private def box27686_8_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram749_right.bind (run row27686Orientation.signs 24 0x637232a0a27332a0a273a051504132a0984075a380a3a273914354715371403132a084a743a787a375a3a273a0737031))).map Grid.toRows)
private def box27686_8_gram753_run0 : Option (Grid 12) := box27686_8_gram753_run0Rows.map Grid.ofRows
private theorem box27686_8_gram753_run0_eq : (box27686_8_gram749_right.bind (run row27686Orientation.signs 24 0x637232a0a27332a0a273a051504132a0984075a380a3a273914354715371403132a084a743a787a375a3a273a0737031)) = box27686_8_gram753_run0 := by decide +kernel

private theorem box27686_8_gram753_run : box27686_8_gram749_right.bind (run row27686Orientation.signs 24 0x637232a0a27332a0a273a051504132a0984075a380a3a273914354715371403132a084a743a787a375a3a273a0737031) = box27686_8_gram753_run0 :=
  box27686_8_gram753_run0_eq

private def box27686_8_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram753_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram753_left : Option (Grid 12) := box27686_8_gram753_leftRows.map Grid.ofRows
private theorem box27686_8_gram753_left_eq : splitChild? row27686Orientation.signs box27686_8_gram753_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram753_left := by decide +kernel

private def box27686_8_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram753_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram753_right : Option (Grid 12) := box27686_8_gram753_rightRows.map Grid.ofRows
private theorem box27686_8_gram753_right_eq : splitChild? row27686Orientation.signs box27686_8_gram753_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram753_right := by decide +kernel

private def box27686_8_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram753_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621974086b996b861a590a39873827376929671a6218621a9409740914061a5a67587a375a392a382a390a3a27382732173914376a24031a62132a0a94043a761a5a2732173a65363525371a051a341503140313270984084a743a7a67575a3849352738073a072a4715371437197317031))).map Grid.toRows)
private def box27686_8_gram754_run0 : Option (Grid 12) := box27686_8_gram754_run0Rows.map Grid.ofRows
private theorem box27686_8_gram754_run0_eq : (box27686_8_gram753_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621974086b996b861a590a39873827376929671a6218621a9409740914061a5a67587a375a392a382a390a3a27382732173914376a24031a62132a0a94043a761a5a2732173a65363525371a051a341503140313270984084a743a7a67575a3849352738073a072a4715371437197317031)) = box27686_8_gram754_run0 := by decide +kernel

private def box27686_8_gram754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram754_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621974086b996b861a590a39873827376929671a6218621a9409740914061a5a67587a375a392a382a390a3a27382732173))).map Grid.toRows)
private def box27686_8_gram754_run32 : Option (Grid 12) := box27686_8_gram754_run32Rows.map Grid.ofRows
private theorem box27686_8_gram754_run32_eq : (box27686_8_gram754_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621974086b996b861a590a39873827376929671a6218621a9409740914061a5a67587a375a392a382a390a3a27382732173)) = box27686_8_gram754_run32 := by decide +kernel

private theorem box27686_8_gram754_run : box27686_8_gram753_left.bind (run row27686Orientation.signs 64 0x63b996b8b39898b66375967186217621974086b996b861a590a39873827376929671a6218621a9409740914061a5a67587a375a392a382a390a3a27382732173914376a24031a62132a0a94043a761a5a2732173a65363525371a051a341503140313270984084a743a7a67575a3849352738073a072a4715371437197317031) = box27686_8_gram754_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b996b8b39898b66375967186217621974086b996b861a590a39873827376929671a6218621a9409740914061a5a67587a375a392a382a390a3a27382732173914376a24031a62132a0a94043a761a5a2732173a65363525371a051a341503140313270984084a743a7a67575a3849352738073a072a4715371437197317031 box27686_8_gram754_run0_eq (box27686_8_gram754_run32_eq)

def box27686_8_gram754 : Tree 12 := .close 64 0x63b996b8b39898b66375967186217621974086b996b861a590a39873827376929671a6218621a9409740914061a5a67587a375a392a382a390a3a27382732173914376a24031a62132a0a94043a761a5a2732173a65363525371a051a341503140313270984084a743a7a67575a3849352738073a072a4715371437197317031
private theorem box27686_8_gram754_checked : box27686_8_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram753_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram754_run (by decide +kernel)

private def box27686_8_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram753_right.bind (run row27686Orientation.signs 32 0x9765957497549753956296715471762196b8617592a39873a27352732173914376929731862196a092a032a0a94098409740914061a5a67597a387a375a392a390a3a27382732173a6536352605282a184715371a051a3415031403132a0a94084a743a787a375a352732173a072a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram755_run0 : Option (Grid 12) := box27686_8_gram755_run0Rows.map Grid.ofRows
private theorem box27686_8_gram755_run0_eq : (box27686_8_gram753_right.bind (run row27686Orientation.signs 32 0x9765957497549753956296715471762196b8617592a39873a27352732173914376929731862196a092a032a0a94098409740914061a5a67597a387a375a392a390a3a27382732173a6536352605282a184715371a051a3415031403132a0a94084a743a787a375a352732173a072a471a371537143717031)) = box27686_8_gram755_run0 := by decide +kernel

private def box27686_8_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram755_run0.bind (run row27686Orientation.signs 28 0x9765957497549753956296715471762196b8617592a39873a27352732173914376929731862196a092a032a0a94098409740914061a5a675))).map Grid.toRows)
private def box27686_8_gram755_run32 : Option (Grid 12) := box27686_8_gram755_run32Rows.map Grid.ofRows
private theorem box27686_8_gram755_run32_eq : (box27686_8_gram755_run0.bind (run row27686Orientation.signs 28 0x9765957497549753956296715471762196b8617592a39873a27352732173914376929731862196a092a032a0a94098409740914061a5a675)) = box27686_8_gram755_run32 := by decide +kernel

private theorem box27686_8_gram755_run : box27686_8_gram753_right.bind (run row27686Orientation.signs 60 0x9765957497549753956296715471762196b8617592a39873a27352732173914376929731862196a092a032a0a94098409740914061a5a67597a387a375a392a390a3a27382732173a6536352605282a184715371a051a3415031403132a0a94084a743a787a375a352732173a072a471a371537143717031) = box27686_8_gram755_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x9765957497549753956296715471762196b8617592a39873a27352732173914376929731862196a092a032a0a94098409740914061a5a67597a387a375a392a390a3a27382732173a6536352605282a184715371a051a3415031403132a0a94084a743a787a375a352732173a072a471a371537143717031 box27686_8_gram755_run0_eq (box27686_8_gram755_run32_eq)

def box27686_8_gram755 : Tree 12 := .close 60 0x9765957497549753956296715471762196b8617592a39873a27352732173914376929731862196a092a032a0a94098409740914061a5a67597a387a375a392a390a3a27382732173a6536352605282a184715371a051a3415031403132a0a94084a743a787a375a352732173a072a471a371537143717031
private theorem box27686_8_gram755_checked : box27686_8_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram753_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram755_run (by decide +kernel)

def box27686_8_gram753 : Tree 12 := .split 24 0x637232a0a27332a0a273a051504132a0984075a380a3a273914354715371403132a084a743a787a375a3a273a0737031 1 7 (-76512878925349) box27686_8_gram754 box27686_8_gram755
private theorem box27686_8_gram753_checked : box27686_8_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram749_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram753_run box27686_8_gram753_left_eq box27686_8_gram753_right_eq box27686_8_gram754_checked box27686_8_gram755_checked

def box27686_8_gram749 : Tree 12 := .split 9 0x9230a341327043a787a1a471a37143717031 3 7 (24712096802127) box27686_8_gram750 box27686_8_gram753
private theorem box27686_8_gram749_checked : box27686_8_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram741_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram749_run box27686_8_gram749_left_eq box27686_8_gram749_right_eq box27686_8_gram750_checked box27686_8_gram753_checked

def box27686_8_gram741 : Tree 12 := .split 1 0xa931 1 7 (-88234466724836) box27686_8_gram742 box27686_8_gram749
private theorem box27686_8_gram741_checked : box27686_8_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram740_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram741_run box27686_8_gram741_left_eq box27686_8_gram741_right_eq box27686_8_gram742_checked box27686_8_gram749_checked

private def box27686_8_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram740_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_8_gram756_run0 : Option (Grid 12) := box27686_8_gram756_run0Rows.map Grid.ofRows
private theorem box27686_8_gram756_run0_eq : (box27686_8_gram740_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_8_gram756_run0 := by decide +kernel

private theorem box27686_8_gram756_run : box27686_8_gram740_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_8_gram756_run0 :=
  box27686_8_gram756_run0_eq

def box27686_8_gram756 : Tree 12 := .close 1 0xa031
private theorem box27686_8_gram756_checked : box27686_8_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram740_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram756_run (by decide +kernel)

def box27686_8_gram740 : Tree 12 := .split 2 0x437575a3 1 10 (182007169120735) box27686_8_gram741 box27686_8_gram756
theorem box27686_8_gram740_checked : box27686_8_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram739_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram740_run box27686_8_gram740_left_eq box27686_8_gram740_right_eq box27686_8_gram741_checked box27686_8_gram756_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
