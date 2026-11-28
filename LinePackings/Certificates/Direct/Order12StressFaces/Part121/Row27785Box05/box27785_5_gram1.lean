module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.Bounds

/-! # Gram checks for row 27785 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram0_left.bind (run row27785Orientation.signs 5 0x42878430b38464814381))).map Grid.toRows)
private def box27785_5_gram1_run0 : Option (Grid 12) := box27785_5_gram1_run0Rows.map Grid.ofRows
private theorem box27785_5_gram1_run0_eq : (box27785_5_gram0_left.bind (run row27785Orientation.signs 5 0x42878430b38464814381)) = box27785_5_gram1_run0 := by decide +kernel

private theorem box27785_5_gram1_run : box27785_5_gram0_left.bind (run row27785Orientation.signs 5 0x42878430b38464814381) = box27785_5_gram1_run0 :=
  box27785_5_gram1_run0_eq

private def box27785_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram1_run0 0 0 3 4 (93100388434929) false).map Grid.toRows)
private def box27785_5_gram1_left : Option (Grid 12) := box27785_5_gram1_leftRows.map Grid.ofRows
private theorem box27785_5_gram1_left_eq : splitChild? row27785Orientation.signs box27785_5_gram1_run0 0 0 3 4 (93100388434929) false = box27785_5_gram1_left := by decide +kernel

private def box27785_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram1_run0 0 0 3 4 (93100388434929) true).map Grid.toRows)
private def box27785_5_gram1_right : Option (Grid 12) := box27785_5_gram1_rightRows.map Grid.ofRows
private theorem box27785_5_gram1_right_eq : splitChild? row27785Orientation.signs box27785_5_gram1_run0 0 0 3 4 (93100388434929) true = box27785_5_gram1_right := by decide +kernel

private def box27785_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram1_left.bind (run row27785Orientation.signs 8 0xa05350435341a15454a3b19391435431))).map Grid.toRows)
private def box27785_5_gram2_run0 : Option (Grid 12) := box27785_5_gram2_run0Rows.map Grid.ofRows
private theorem box27785_5_gram2_run0_eq : (box27785_5_gram1_left.bind (run row27785Orientation.signs 8 0xa05350435341a15454a3b19391435431)) = box27785_5_gram2_run0 := by decide +kernel

private theorem box27785_5_gram2_run : box27785_5_gram1_left.bind (run row27785Orientation.signs 8 0xa05350435341a15454a3b19391435431) = box27785_5_gram2_run0 :=
  box27785_5_gram2_run0_eq

private def box27785_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram2_run0 0 0 4 8 (-140026571733571) false).map Grid.toRows)
private def box27785_5_gram2_left : Option (Grid 12) := box27785_5_gram2_leftRows.map Grid.ofRows
private theorem box27785_5_gram2_left_eq : splitChild? row27785Orientation.signs box27785_5_gram2_run0 0 0 4 8 (-140026571733571) false = box27785_5_gram2_left := by decide +kernel

private def box27785_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram2_run0 0 0 4 8 (-140026571733571) true).map Grid.toRows)
private def box27785_5_gram2_right : Option (Grid 12) := box27785_5_gram2_rightRows.map Grid.ofRows
private theorem box27785_5_gram2_right_eq : splitChild? row27785Orientation.signs box27785_5_gram2_run0 0 0 4 8 (-140026571733571) true = box27785_5_gram2_right := by decide +kernel

private def box27785_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram2_left.bind (run row27785Orientation.signs 3 0xb193b384b184))).map Grid.toRows)
private def box27785_5_gram3_run0 : Option (Grid 12) := box27785_5_gram3_run0Rows.map Grid.ofRows
private theorem box27785_5_gram3_run0_eq : (box27785_5_gram2_left.bind (run row27785Orientation.signs 3 0xb193b384b184)) = box27785_5_gram3_run0 := by decide +kernel

private theorem box27785_5_gram3_run : box27785_5_gram2_left.bind (run row27785Orientation.signs 3 0xb193b384b184) = box27785_5_gram3_run0 :=
  box27785_5_gram3_run0_eq

def box27785_5_gram3 : Tree 12 := .close 3 0xb193b384b184
private theorem box27785_5_gram3_checked : box27785_5_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram3_run (by decide +kernel)

private def box27785_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram2_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_5_gram4_run0 : Option (Grid 12) := box27785_5_gram4_run0Rows.map Grid.ofRows
private theorem box27785_5_gram4_run0_eq : (box27785_5_gram2_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_5_gram4_run0 := by decide +kernel

private theorem box27785_5_gram4_run : box27785_5_gram2_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_5_gram4_run0 :=
  box27785_5_gram4_run0_eq

private def box27785_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram4_run0 0 0 3 4 (72152235132539) false).map Grid.toRows)
private def box27785_5_gram4_left : Option (Grid 12) := box27785_5_gram4_leftRows.map Grid.ofRows
private theorem box27785_5_gram4_left_eq : splitChild? row27785Orientation.signs box27785_5_gram4_run0 0 0 3 4 (72152235132539) false = box27785_5_gram4_left := by decide +kernel

private def box27785_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram4_run0 0 0 3 4 (72152235132539) true).map Grid.toRows)
private def box27785_5_gram4_right : Option (Grid 12) := box27785_5_gram4_rightRows.map Grid.ofRows
private theorem box27785_5_gram4_right_eq : splitChild? row27785Orientation.signs box27785_5_gram4_run0 0 0 3 4 (72152235132539) true = box27785_5_gram4_right := by decide +kernel

private def box27785_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram4_left.bind (run row27785Orientation.signs 27 0xb064b493b043607276b164514351b7a8b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b593a0434051954153415431))).map Grid.toRows)
private def box27785_5_gram5_run0 : Option (Grid 12) := box27785_5_gram5_run0Rows.map Grid.ofRows
private theorem box27785_5_gram5_run0_eq : (box27785_5_gram4_left.bind (run row27785Orientation.signs 27 0xb064b493b043607276b164514351b7a8b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b593a0434051954153415431)) = box27785_5_gram5_run0 := by decide +kernel

private theorem box27785_5_gram5_run : box27785_5_gram4_left.bind (run row27785Orientation.signs 27 0xb064b493b043607276b164514351b7a8b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b593a0434051954153415431) = box27785_5_gram5_run0 :=
  box27785_5_gram5_run0_eq

def box27785_5_gram5 : Tree 12 := .close 27 0xb064b493b043607276b164514351b7a8b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b593a0434051954153415431
private theorem box27785_5_gram5_checked : box27785_5_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram5_run (by decide +kernel)

private def box27785_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram4_right.bind (run row27785Orientation.signs 14 0xba40b490b083b043a051b490b384b084b083a143a043904380434031))).map Grid.toRows)
private def box27785_5_gram6_run0 : Option (Grid 12) := box27785_5_gram6_run0Rows.map Grid.ofRows
private theorem box27785_5_gram6_run0_eq : (box27785_5_gram4_right.bind (run row27785Orientation.signs 14 0xba40b490b083b043a051b490b384b084b083a143a043904380434031)) = box27785_5_gram6_run0 := by decide +kernel

private theorem box27785_5_gram6_run : box27785_5_gram4_right.bind (run row27785Orientation.signs 14 0xba40b490b083b043a051b490b384b084b083a143a043904380434031) = box27785_5_gram6_run0 :=
  box27785_5_gram6_run0_eq

private def box27785_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram6_run0 0 0 4 8 (-123576200575481) false).map Grid.toRows)
private def box27785_5_gram6_left : Option (Grid 12) := box27785_5_gram6_leftRows.map Grid.ofRows
private theorem box27785_5_gram6_left_eq : splitChild? row27785Orientation.signs box27785_5_gram6_run0 0 0 4 8 (-123576200575481) false = box27785_5_gram6_left := by decide +kernel

private def box27785_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram6_run0 0 0 4 8 (-123576200575481) true).map Grid.toRows)
private def box27785_5_gram6_right : Option (Grid 12) := box27785_5_gram6_rightRows.map Grid.ofRows
private theorem box27785_5_gram6_right_eq : splitChild? row27785Orientation.signs box27785_5_gram6_run0 0 0 4 8 (-123576200575481) true = box27785_5_gram6_right := by decide +kernel

private def box27785_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram6_left.bind (run row27785Orientation.signs 9 0x52b65273b543b2403240428775a473a4a784))).map Grid.toRows)
private def box27785_5_gram7_run0 : Option (Grid 12) := box27785_5_gram7_run0Rows.map Grid.ofRows
private theorem box27785_5_gram7_run0_eq : (box27785_5_gram6_left.bind (run row27785Orientation.signs 9 0x52b65273b543b2403240428775a473a4a784)) = box27785_5_gram7_run0 := by decide +kernel

private theorem box27785_5_gram7_run : box27785_5_gram6_left.bind (run row27785Orientation.signs 9 0x52b65273b543b2403240428775a473a4a784) = box27785_5_gram7_run0 :=
  box27785_5_gram7_run0_eq

def box27785_5_gram7 : Tree 12 := .close 9 0x52b65273b543b2403240428775a473a4a784
private theorem box27785_5_gram7_checked : box27785_5_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram7_run (by decide +kernel)

private def box27785_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram6_right.bind (run row27785Orientation.signs 32 0xb76575a454a3b58385735372b56276527352753273517620a3b8b7a852b660b485a475a4ba7454a35273b5436072b490b2403240a3b864b773b470a4ba74b0727351a05142b03270b7a875a473a470a4a784a184))).map Grid.toRows)
private def box27785_5_gram8_run0 : Option (Grid 12) := box27785_5_gram8_run0Rows.map Grid.ofRows
private theorem box27785_5_gram8_run0_eq : (box27785_5_gram6_right.bind (run row27785Orientation.signs 32 0xb76575a454a3b58385735372b56276527352753273517620a3b8b7a852b660b485a475a4ba7454a35273b5436072b490b2403240a3b864b773b470a4ba74b0727351a05142b03270b7a875a473a470a4a784a184)) = box27785_5_gram8_run0 := by decide +kernel

private def box27785_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram8_run0.bind (run row27785Orientation.signs 10 0xb76575a454a3b58385735372b562765273527532))).map Grid.toRows)
private def box27785_5_gram8_run32 : Option (Grid 12) := box27785_5_gram8_run32Rows.map Grid.ofRows
private theorem box27785_5_gram8_run32_eq : (box27785_5_gram8_run0.bind (run row27785Orientation.signs 10 0xb76575a454a3b58385735372b562765273527532)) = box27785_5_gram8_run32 := by decide +kernel

private theorem box27785_5_gram8_run : box27785_5_gram6_right.bind (run row27785Orientation.signs 42 0xb76575a454a3b58385735372b56276527352753273517620a3b8b7a852b660b485a475a4ba7454a35273b5436072b490b2403240a3b864b773b470a4ba74b0727351a05142b03270b7a875a473a470a4a784a184) = box27785_5_gram8_run32 :=
  run_from_eq row27785Orientation.signs 32 10 0xb76575a454a3b58385735372b56276527352753273517620a3b8b7a852b660b485a475a4ba7454a35273b5436072b490b2403240a3b864b773b470a4ba74b0727351a05142b03270b7a875a473a470a4a784a184 box27785_5_gram8_run0_eq (box27785_5_gram8_run32_eq)

def box27785_5_gram8 : Tree 12 := .close 42 0xb76575a454a3b58385735372b56276527352753273517620a3b8b7a852b660b485a475a4ba7454a35273b5436072b490b2403240a3b864b773b470a4ba74b0727351a05142b03270b7a875a473a470a4a784a184
private theorem box27785_5_gram8_checked : box27785_5_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram8_run (by decide +kernel)

def box27785_5_gram6 : Tree 12 := .split 14 0xba40b490b083b043a051b490b384b084b083a143a043904380434031 4 8 (-123576200575481) box27785_5_gram7 box27785_5_gram8
private theorem box27785_5_gram6_checked : box27785_5_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram6_run box27785_5_gram6_left_eq box27785_5_gram6_right_eq box27785_5_gram7_checked box27785_5_gram8_checked

def box27785_5_gram4 : Tree 12 := .split 1 0xa784 3 4 (72152235132539) box27785_5_gram5 box27785_5_gram6
private theorem box27785_5_gram4_checked : box27785_5_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram4_run box27785_5_gram4_left_eq box27785_5_gram4_right_eq box27785_5_gram5_checked box27785_5_gram6_checked

def box27785_5_gram2 : Tree 12 := .split 8 0xa05350435341a15454a3b19391435431 4 8 (-140026571733571) box27785_5_gram3 box27785_5_gram4
private theorem box27785_5_gram2_checked : box27785_5_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram2_run box27785_5_gram2_left_eq box27785_5_gram2_right_eq box27785_5_gram3_checked box27785_5_gram4_checked

private def box27785_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram1_right.bind (run row27785Orientation.signs 32 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b473a4ba84a784ba74b193b0839143a04390434031b490843043b9a3b8a09880b4ba84a784ba74b0839843b0439043804384b1b78175814031b49043b981b471b4a784b184b193b0839143b0438043a0414031b490843043b9a1b875a4a784ba93b193b083804354314031b49043b9b384b184b084b483b0839143804340318430))).map Grid.toRows)
private def box27785_5_gram9_run0 : Option (Grid 12) := box27785_5_gram9_run0Rows.map Grid.ofRows
private theorem box27785_5_gram9_run0_eq : (box27785_5_gram1_right.bind (run row27785Orientation.signs 32 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b473a4ba84a784ba74b193b0839143a04390434031b490843043b9a3b8a09880b4ba84a784ba74b0839843b0439043804384b1b78175814031b49043b981b471b4a784b184b193b0839143b0438043a0414031b490843043b9a1b875a4a784ba93b193b083804354314031b49043b9b384b184b084b483b0839143804340318430)) = box27785_5_gram9_run0 := by decide +kernel

private def box27785_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram9_run0.bind (run row27785Orientation.signs 32 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b473a4ba84a784ba74b193b0839143a04390434031b490843043b9a3b8a09880b4ba84a784ba74b0839843b0439043804384b1b78175814031b49043b981b471b4))).map Grid.toRows)
private def box27785_5_gram9_run32 : Option (Grid 12) := box27785_5_gram9_run32Rows.map Grid.ofRows
private theorem box27785_5_gram9_run32_eq : (box27785_5_gram9_run0.bind (run row27785Orientation.signs 32 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b473a4ba84a784ba74b193b0839143a04390434031b490843043b9a3b8a09880b4ba84a784ba74b0839843b0439043804384b1b78175814031b49043b981b471b4)) = box27785_5_gram9_run32 := by decide +kernel

private def box27785_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram9_run32.bind (run row27785Orientation.signs 32 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b4))).map Grid.toRows)
private def box27785_5_gram9_run64 : Option (Grid 12) := box27785_5_gram9_run64Rows.map Grid.ofRows
private theorem box27785_5_gram9_run64_eq : (box27785_5_gram9_run32.bind (run row27785Orientation.signs 32 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b4)) = box27785_5_gram9_run64 := by decide +kernel

private def box27785_5_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram9_run64.bind (run row27785Orientation.signs 32 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240))).map Grid.toRows)
private def box27785_5_gram9_run96 : Option (Grid 12) := box27785_5_gram9_run96Rows.map Grid.ofRows
private theorem box27785_5_gram9_run96_eq : (box27785_5_gram9_run64.bind (run row27785Orientation.signs 32 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240)) = box27785_5_gram9_run96 := by decide +kernel

private def box27785_5_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram9_run96.bind (run row27785Orientation.signs 24 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784))).map Grid.toRows)
private def box27785_5_gram9_run128 : Option (Grid 12) := box27785_5_gram9_run128Rows.map Grid.ofRows
private theorem box27785_5_gram9_run128_eq : (box27785_5_gram9_run96.bind (run row27785Orientation.signs 24 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784)) = box27785_5_gram9_run128 := by decide +kernel

private theorem box27785_5_gram9_run : box27785_5_gram1_right.bind (run row27785Orientation.signs 152 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b473a4ba84a784ba74b193b0839143a04390434031b490843043b9a3b8a09880b4ba84a784ba74b0839843b0439043804384b1b78175814031b49043b981b471b4a784b184b193b0839143b0438043a0414031b490843043b9a1b875a4a784ba93b193b083804354314031b49043b9b384b184b084b483b0839143804340318430) = box27785_5_gram9_run128 :=
  run_from_eq row27785Orientation.signs 32 120 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b473a4ba84a784ba74b193b0839143a04390434031b490843043b9a3b8a09880b4ba84a784ba74b0839843b0439043804384b1b78175814031b49043b981b471b4a784b184b193b0839143b0438043a0414031b490843043b9a1b875a4a784ba93b193b083804354314031b49043b9b384b184b084b483b0839143804340318430 box27785_5_gram9_run0_eq (run_from_eq row27785Orientation.signs 32 88 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b473a4ba84a784ba74b193b0839143a04390434031b490843043b9a3b8a09880b4ba84a784ba74b0839843b0439043804384b1b78175814031b49043b981b471b4 box27785_5_gram9_run32_eq (run_from_eq row27785Orientation.signs 32 56 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b4 box27785_5_gram9_run64_eq (run_from_eq row27785Orientation.signs 32 24 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240 box27785_5_gram9_run96_eq (box27785_5_gram9_run128_eq))))

def box27785_5_gram9 : Tree 12 := .close 152 0x2175216571a475a352a3a273a753a253537273527532a2513240213043b9a3b8a1b842b761b752b6b27671b473a4a784b184ba7475a34031b490b24032408430762043b9a3b8b7a873a842b7b27680b470b460b473a4a784ba74b083527376b26072b54154314031b4903270ba40b240843043b9a3b8b7a873a864b742b780b470b473a4a784ba7475a354a3b193b0839143a0439043804376b2b7814031b490ba40b240843043b9a3b881b471b480b473a4ba84a784ba74b193b0839143a04390434031b490843043b9a3b8a09880b4ba84a784ba74b0839843b0439043804384b1b78175814031b49043b981b471b4a784b184b193b0839143b0438043a0414031b490843043b9a1b875a4a784ba93b193b083804354314031b49043b9b384b184b084b483b0839143804340318430
private theorem box27785_5_gram9_checked : box27785_5_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram9_run (by decide +kernel)

def box27785_5_gram1 : Tree 12 := .split 5 0x42878430b38464814381 3 4 (93100388434929) box27785_5_gram2 box27785_5_gram9
theorem box27785_5_gram1_checked : box27785_5_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram1_run box27785_5_gram1_left_eq box27785_5_gram1_right_eq box27785_5_gram2_checked box27785_5_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
