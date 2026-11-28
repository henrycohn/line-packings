module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.Bounds

/-! # Gram checks for row 27785 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram0_left.bind (run row27785Orientation.signs 2 0x42874381))).map Grid.toRows)
private def box27785_7_gram1_run0 : Option (Grid 12) := box27785_7_gram1_run0Rows.map Grid.ofRows
private theorem box27785_7_gram1_run0_eq : (box27785_7_gram0_left.bind (run row27785Orientation.signs 2 0x42874381)) = box27785_7_gram1_run0 := by decide +kernel

private theorem box27785_7_gram1_run : box27785_7_gram0_left.bind (run row27785Orientation.signs 2 0x42874381) = box27785_7_gram1_run0 :=
  box27785_7_gram1_run0_eq

private def box27785_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram1_run0 0 0 3 4 (93316520114696) false).map Grid.toRows)
private def box27785_7_gram1_left : Option (Grid 12) := box27785_7_gram1_leftRows.map Grid.ofRows
private theorem box27785_7_gram1_left_eq : splitChild? row27785Orientation.signs box27785_7_gram1_run0 0 0 3 4 (93316520114696) false = box27785_7_gram1_left := by decide +kernel

private def box27785_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram1_run0 0 0 3 4 (93316520114696) true).map Grid.toRows)
private def box27785_7_gram1_right : Option (Grid 12) := box27785_7_gram1_rightRows.map Grid.ofRows
private theorem box27785_7_gram1_right_eq : splitChild? row27785Orientation.signs box27785_7_gram1_run0 0 0 3 4 (93316520114696) true = box27785_7_gram1_right := by decide +kernel

private def box27785_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram1_left.bind (run row27785Orientation.signs 12 0xb481a095b19395415031b38491434351534154a350435431))).map Grid.toRows)
private def box27785_7_gram2_run0 : Option (Grid 12) := box27785_7_gram2_run0Rows.map Grid.ofRows
private theorem box27785_7_gram2_run0_eq : (box27785_7_gram1_left.bind (run row27785Orientation.signs 12 0xb481a095b19395415031b38491434351534154a350435431)) = box27785_7_gram2_run0 := by decide +kernel

private theorem box27785_7_gram2_run : box27785_7_gram1_left.bind (run row27785Orientation.signs 12 0xb481a095b19395415031b38491434351534154a350435431) = box27785_7_gram2_run0 :=
  box27785_7_gram2_run0_eq

private def box27785_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram2_run0 0 0 4 8 (-138611667960676) false).map Grid.toRows)
private def box27785_7_gram2_left : Option (Grid 12) := box27785_7_gram2_leftRows.map Grid.ofRows
private theorem box27785_7_gram2_left_eq : splitChild? row27785Orientation.signs box27785_7_gram2_run0 0 0 4 8 (-138611667960676) false = box27785_7_gram2_left := by decide +kernel

private def box27785_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram2_run0 0 0 4 8 (-138611667960676) true).map Grid.toRows)
private def box27785_7_gram2_right : Option (Grid 12) := box27785_7_gram2_rightRows.map Grid.ofRows
private theorem box27785_7_gram2_right_eq : splitChild? row27785Orientation.signs box27785_7_gram2_run0 0 0 4 8 (-138611667960676) true = box27785_7_gram2_right := by decide +kernel

private def box27785_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184))).map Grid.toRows)
private def box27785_7_gram3_run0 : Option (Grid 12) := box27785_7_gram3_run0Rows.map Grid.ofRows
private theorem box27785_7_gram3_run0_eq : (box27785_7_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184)) = box27785_7_gram3_run0 := by decide +kernel

private theorem box27785_7_gram3_run : box27785_7_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184) = box27785_7_gram3_run0 :=
  box27785_7_gram3_run0_eq

def box27785_7_gram3 : Tree 12 := .close 3 0x93b1b384b184
private theorem box27785_7_gram3_checked : box27785_7_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram3_run (by decide +kernel)

private def box27785_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram2_right.bind (run row27785Orientation.signs 2 0xba74a784))).map Grid.toRows)
private def box27785_7_gram4_run0 : Option (Grid 12) := box27785_7_gram4_run0Rows.map Grid.ofRows
private theorem box27785_7_gram4_run0_eq : (box27785_7_gram2_right.bind (run row27785Orientation.signs 2 0xba74a784)) = box27785_7_gram4_run0 := by decide +kernel

private theorem box27785_7_gram4_run : box27785_7_gram2_right.bind (run row27785Orientation.signs 2 0xba74a784) = box27785_7_gram4_run0 :=
  box27785_7_gram4_run0_eq

private def box27785_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram4_run0 0 0 3 4 (71084925850427) false).map Grid.toRows)
private def box27785_7_gram4_left : Option (Grid 12) := box27785_7_gram4_leftRows.map Grid.ofRows
private theorem box27785_7_gram4_left_eq : splitChild? row27785Orientation.signs box27785_7_gram4_run0 0 0 3 4 (71084925850427) false = box27785_7_gram4_left := by decide +kernel

private def box27785_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram4_run0 0 0 3 4 (71084925850427) true).map Grid.toRows)
private def box27785_7_gram4_right : Option (Grid 12) := box27785_7_gram4_rightRows.map Grid.ofRows
private theorem box27785_7_gram4_right_eq : splitChild? row27785Orientation.signs box27785_7_gram4_run0 0 0 3 4 (71084925850427) true = box27785_7_gram4_right := by decide +kernel

private def box27785_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram4_left.bind (run row27785Orientation.signs 14 0xa8b484a3ba83a3b8b3a8ba8585a4a35454a3b5939543954153415431))).map Grid.toRows)
private def box27785_7_gram5_run0 : Option (Grid 12) := box27785_7_gram5_run0Rows.map Grid.ofRows
private theorem box27785_7_gram5_run0_eq : (box27785_7_gram4_left.bind (run row27785Orientation.signs 14 0xa8b484a3ba83a3b8b3a8ba8585a4a35454a3b5939543954153415431)) = box27785_7_gram5_run0 := by decide +kernel

private theorem box27785_7_gram5_run : box27785_7_gram4_left.bind (run row27785Orientation.signs 14 0xa8b484a3ba83a3b8b3a8ba8585a4a35454a3b5939543954153415431) = box27785_7_gram5_run0 :=
  box27785_7_gram5_run0_eq

def box27785_7_gram5 : Tree 12 := .close 14 0xa8b484a3ba83a3b8b3a8ba8585a4a35454a3b5939543954153415431
private theorem box27785_7_gram5_checked : box27785_7_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram5_run (by decide +kernel)

private def box27785_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram4_right.bind (run row27785Orientation.signs 11 0xa143b193a193b043a940b3849143a043904380434031))).map Grid.toRows)
private def box27785_7_gram6_run0 : Option (Grid 12) := box27785_7_gram6_run0Rows.map Grid.ofRows
private theorem box27785_7_gram6_run0_eq : (box27785_7_gram4_right.bind (run row27785Orientation.signs 11 0xa143b193a193b043a940b3849143a043904380434031)) = box27785_7_gram6_run0 := by decide +kernel

private theorem box27785_7_gram6_run : box27785_7_gram4_right.bind (run row27785Orientation.signs 11 0xa143b193a193b043a940b3849143a043904380434031) = box27785_7_gram6_run0 :=
  box27785_7_gram6_run0_eq

private def box27785_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram6_run0 0 0 4 8 (-123136358544106) false).map Grid.toRows)
private def box27785_7_gram6_left : Option (Grid 12) := box27785_7_gram6_leftRows.map Grid.ofRows
private theorem box27785_7_gram6_left_eq : splitChild? row27785Orientation.signs box27785_7_gram6_run0 0 0 4 8 (-123136358544106) false = box27785_7_gram6_left := by decide +kernel

private def box27785_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram6_run0 0 0 4 8 (-123136358544106) true).map Grid.toRows)
private def box27785_7_gram6_right : Option (Grid 12) := box27785_7_gram6_rightRows.map Grid.ofRows
private theorem box27785_7_gram6_right_eq : splitChild? row27785Orientation.signs box27785_7_gram6_run0 0 0 4 8 (-123136358544106) true = box27785_7_gram6_right := by decide +kernel

private def box27785_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram6_left.bind (run row27785Orientation.signs 13 0x52b65273b543b490b240324073a8428775a473a4a784b384b084))).map Grid.toRows)
private def box27785_7_gram7_run0 : Option (Grid 12) := box27785_7_gram7_run0Rows.map Grid.ofRows
private theorem box27785_7_gram7_run0_eq : (box27785_7_gram6_left.bind (run row27785Orientation.signs 13 0x52b65273b543b490b240324073a8428775a473a4a784b384b084)) = box27785_7_gram7_run0 := by decide +kernel

private theorem box27785_7_gram7_run : box27785_7_gram6_left.bind (run row27785Orientation.signs 13 0x52b65273b543b490b240324073a8428775a473a4a784b384b084) = box27785_7_gram7_run0 :=
  box27785_7_gram7_run0_eq

def box27785_7_gram7 : Tree 12 := .close 13 0x52b65273b543b490b240324073a8428775a473a4a784b384b084
private theorem box27785_7_gram7_checked : box27785_7_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram7_run (by decide +kernel)

private def box27785_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram6_right.bind (run row27785Orientation.signs 32 0x706276b1b7a8617560b475a471a475326451b490ba40324064b752b6617554a35273b543a14376b2b0727351a051534142b0b490b240a3b861a5a68573b485a475a471a470a4ba7454a3a143a043b072a3b8b7a870a4ba74ba40a05142b0b490327070a4a7847384a184b084))).map Grid.toRows)
private def box27785_7_gram8_run0 : Option (Grid 12) := box27785_7_gram8_run0Rows.map Grid.ofRows
private theorem box27785_7_gram8_run0_eq : (box27785_7_gram6_right.bind (run row27785Orientation.signs 32 0x706276b1b7a8617560b475a471a475326451b490ba40324064b752b6617554a35273b543a14376b2b0727351a051534142b0b490b240a3b861a5a68573b485a475a471a470a4ba7454a3a143a043b072a3b8b7a870a4ba74ba40a05142b0b490327070a4a7847384a184b084)) = box27785_7_gram8_run0 := by decide +kernel

private def box27785_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram8_run0.bind (run row27785Orientation.signs 22 0x706276b1b7a8617560b475a471a475326451b490ba40324064b752b6617554a35273b543a14376b2b0727351))).map Grid.toRows)
private def box27785_7_gram8_run32 : Option (Grid 12) := box27785_7_gram8_run32Rows.map Grid.ofRows
private theorem box27785_7_gram8_run32_eq : (box27785_7_gram8_run0.bind (run row27785Orientation.signs 22 0x706276b1b7a8617560b475a471a475326451b490ba40324064b752b6617554a35273b543a14376b2b0727351)) = box27785_7_gram8_run32 := by decide +kernel

private theorem box27785_7_gram8_run : box27785_7_gram6_right.bind (run row27785Orientation.signs 54 0x706276b1b7a8617560b475a471a475326451b490ba40324064b752b6617554a35273b543a14376b2b0727351a051534142b0b490b240a3b861a5a68573b485a475a471a470a4ba7454a3a143a043b072a3b8b7a870a4ba74ba40a05142b0b490327070a4a7847384a184b084) = box27785_7_gram8_run32 :=
  run_from_eq row27785Orientation.signs 32 22 0x706276b1b7a8617560b475a471a475326451b490ba40324064b752b6617554a35273b543a14376b2b0727351a051534142b0b490b240a3b861a5a68573b485a475a471a470a4ba7454a3a143a043b072a3b8b7a870a4ba74ba40a05142b0b490327070a4a7847384a184b084 box27785_7_gram8_run0_eq (box27785_7_gram8_run32_eq)

def box27785_7_gram8 : Tree 12 := .close 54 0x706276b1b7a8617560b475a471a475326451b490ba40324064b752b6617554a35273b543a14376b2b0727351a051534142b0b490b240a3b861a5a68573b485a475a471a470a4ba7454a3a143a043b072a3b8b7a870a4ba74ba40a05142b0b490327070a4a7847384a184b084
private theorem box27785_7_gram8_checked : box27785_7_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram8_run (by decide +kernel)

def box27785_7_gram6 : Tree 12 := .split 11 0xa143b193a193b043a940b3849143a043904380434031 4 8 (-123136358544106) box27785_7_gram7 box27785_7_gram8
private theorem box27785_7_gram6_checked : box27785_7_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram6_run box27785_7_gram6_left_eq box27785_7_gram6_right_eq box27785_7_gram7_checked box27785_7_gram8_checked

def box27785_7_gram4 : Tree 12 := .split 2 0xba74a784 3 4 (71084925850427) box27785_7_gram5 box27785_7_gram6
private theorem box27785_7_gram4_checked : box27785_7_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram4_run box27785_7_gram4_left_eq box27785_7_gram4_right_eq box27785_7_gram5_checked box27785_7_gram6_checked

def box27785_7_gram2 : Tree 12 := .split 12 0xb481a095b19395415031b38491434351534154a350435431 4 8 (-138611667960676) box27785_7_gram3 box27785_7_gram4
private theorem box27785_7_gram2_checked : box27785_7_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram2_run box27785_7_gram2_left_eq box27785_7_gram2_right_eq box27785_7_gram3_checked box27785_7_gram4_checked

private def box27785_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram1_right.bind (run row27785Orientation.signs 32 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083527391436072b78175816481b54154314031b4903270ba40b240843043b9a3b8a1b864b742b773b481b471b480b470b4a7847384ba74a27475a354a3b493b193b0839143b043a043904380434031843043b9a3b8b7a8ba98a098a08780b470b475a473a4a78498b3ba93b493b043804354314031843043b9b384b48380434031))).map Grid.toRows)
private def box27785_7_gram9_run0 : Option (Grid 12) := box27785_7_gram9_run0Rows.map Grid.ofRows
private theorem box27785_7_gram9_run0_eq : (box27785_7_gram1_right.bind (run row27785Orientation.signs 32 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083527391436072b78175816481b54154314031b4903270ba40b240843043b9a3b8a1b864b742b773b481b471b480b470b4a7847384ba74a27475a354a3b493b193b0839143b043a043904380434031843043b9a3b8b7a8ba98a098a08780b470b475a473a4a78498b3ba93b493b043804354314031843043b9b384b48380434031)) = box27785_7_gram9_run0 := by decide +kernel

private def box27785_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram9_run0.bind (run row27785Orientation.signs 32 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083527391436072b78175816481b54154314031b4903270ba40b240843043b9a3b8a1b864b742b773b481b471b480b470b4a7847384ba74a27475a354a3b493b193))).map Grid.toRows)
private def box27785_7_gram9_run32 : Option (Grid 12) := box27785_7_gram9_run32Rows.map Grid.ofRows
private theorem box27785_7_gram9_run32_eq : (box27785_7_gram9_run0.bind (run row27785Orientation.signs 32 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083527391436072b78175816481b54154314031b4903270ba40b240843043b9a3b8a1b864b742b773b481b471b480b470b4a7847384ba74a27475a354a3b493b193)) = box27785_7_gram9_run32 := by decide +kernel

private def box27785_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram9_run32.bind (run row27785Orientation.signs 32 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083))).map Grid.toRows)
private def box27785_7_gram9_run64 : Option (Grid 12) := box27785_7_gram9_run64Rows.map Grid.ofRows
private theorem box27785_7_gram9_run64_eq : (box27785_7_gram9_run32.bind (run row27785Orientation.signs 32 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083)) = box27785_7_gram9_run64 := by decide +kernel

private def box27785_7_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram9_run64.bind (run row27785Orientation.signs 18 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a25391438043))).map Grid.toRows)
private def box27785_7_gram9_run96 : Option (Grid 12) := box27785_7_gram9_run96Rows.map Grid.ofRows
private theorem box27785_7_gram9_run96_eq : (box27785_7_gram9_run64.bind (run row27785Orientation.signs 18 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a25391438043)) = box27785_7_gram9_run96 := by decide +kernel

private theorem box27785_7_gram9_run : box27785_7_gram1_right.bind (run row27785Orientation.signs 114 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083527391436072b78175816481b54154314031b4903270ba40b240843043b9a3b8a1b864b742b773b481b471b480b470b4a7847384ba74a27475a354a3b493b193b0839143b043a043904380434031843043b9a3b8b7a8ba98a098a08780b470b475a473a4a78498b3ba93b493b043804354314031843043b9b384b48380434031) = box27785_7_gram9_run96 :=
  run_from_eq row27785Orientation.signs 32 82 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083527391436072b78175816481b54154314031b4903270ba40b240843043b9a3b8a1b864b742b773b481b471b480b470b4a7847384ba74a27475a354a3b493b193b0839143b043a043904380434031843043b9a3b8b7a8ba98a098a08780b470b475a473a4a78498b3ba93b493b043804354314031843043b9b384b48380434031 box27785_7_gram9_run0_eq (run_from_eq row27785Orientation.signs 32 50 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083527391436072b78175816481b54154314031b4903270ba40b240843043b9a3b8a1b864b742b773b481b471b480b470b4a7847384ba74a27475a354a3b493b193 box27785_7_gram9_run32_eq (run_from_eq row27785Orientation.signs 32 18 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083 box27785_7_gram9_run64_eq (box27785_7_gram9_run96_eq)))

def box27785_7_gram9 : Tree 12 := .close 114 0xb62121b0b24042b761b721b76175b26571a4a78475a352a3b193b083a273a253914380437532b571a251b54154314031b490b270324084302130762043b9a3b8a1b8b7a842b761b752b673b481b480b470b460b471a470a4a7847384ba7475a3b193b083527391436072b78175816481b54154314031b4903270ba40b240843043b9a3b8a1b864b742b773b481b471b480b470b4a7847384ba74a27475a354a3b493b193b0839143b043a043904380434031843043b9a3b8b7a8ba98a098a08780b470b475a473a4a78498b3ba93b493b043804354314031843043b9b384b48380434031
private theorem box27785_7_gram9_checked : box27785_7_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram9_run (by decide +kernel)

def box27785_7_gram1 : Tree 12 := .split 2 0x42874381 3 4 (93316520114696) box27785_7_gram2 box27785_7_gram9
theorem box27785_7_gram1_checked : box27785_7_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram1_run box27785_7_gram1_left_eq box27785_7_gram1_right_eq box27785_7_gram2_checked box27785_7_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
