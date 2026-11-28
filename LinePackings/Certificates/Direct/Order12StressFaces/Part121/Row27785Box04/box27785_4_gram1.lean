module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box04.Bounds

/-! # Gram checks for row 27785 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram0_left.bind (run row27785Orientation.signs 4 0x4287843064814381))).map Grid.toRows)
private def box27785_4_gram1_run0 : Option (Grid 12) := box27785_4_gram1_run0Rows.map Grid.ofRows
private theorem box27785_4_gram1_run0_eq : (box27785_4_gram0_left.bind (run row27785Orientation.signs 4 0x4287843064814381)) = box27785_4_gram1_run0 := by decide +kernel

private theorem box27785_4_gram1_run : box27785_4_gram0_left.bind (run row27785Orientation.signs 4 0x4287843064814381) = box27785_4_gram1_run0 :=
  box27785_4_gram1_run0_eq

private def box27785_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram1_run0 0 0 3 4 (92989388745598) false).map Grid.toRows)
private def box27785_4_gram1_left : Option (Grid 12) := box27785_4_gram1_leftRows.map Grid.ofRows
private theorem box27785_4_gram1_left_eq : splitChild? row27785Orientation.signs box27785_4_gram1_run0 0 0 3 4 (92989388745598) false = box27785_4_gram1_left := by decide +kernel

private def box27785_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram1_run0 0 0 3 4 (92989388745598) true).map Grid.toRows)
private def box27785_4_gram1_right : Option (Grid 12) := box27785_4_gram1_rightRows.map Grid.ofRows
private theorem box27785_4_gram1_right_eq : splitChild? row27785Orientation.signs box27785_4_gram1_run0 0 0 3 4 (92989388745598) true = box27785_4_gram1_right := by decide +kernel

private def box27785_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram1_left.bind (run row27785Orientation.signs 8 0xb193a051b38491435043a15454a35431))).map Grid.toRows)
private def box27785_4_gram2_run0 : Option (Grid 12) := box27785_4_gram2_run0Rows.map Grid.ofRows
private theorem box27785_4_gram2_run0_eq : (box27785_4_gram1_left.bind (run row27785Orientation.signs 8 0xb193a051b38491435043a15454a35431)) = box27785_4_gram2_run0 := by decide +kernel

private theorem box27785_4_gram2_run : box27785_4_gram1_left.bind (run row27785Orientation.signs 8 0xb193a051b38491435043a15454a35431) = box27785_4_gram2_run0 :=
  box27785_4_gram2_run0_eq

private def box27785_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram2_run0 0 0 4 8 (-140602135036034) false).map Grid.toRows)
private def box27785_4_gram2_left : Option (Grid 12) := box27785_4_gram2_leftRows.map Grid.ofRows
private theorem box27785_4_gram2_left_eq : splitChild? row27785Orientation.signs box27785_4_gram2_run0 0 0 4 8 (-140602135036034) false = box27785_4_gram2_left := by decide +kernel

private def box27785_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram2_run0 0 0 4 8 (-140602135036034) true).map Grid.toRows)
private def box27785_4_gram2_right : Option (Grid 12) := box27785_4_gram2_rightRows.map Grid.ofRows
private theorem box27785_4_gram2_right_eq : splitChild? row27785Orientation.signs box27785_4_gram2_run0 0 0 4 8 (-140602135036034) true = box27785_4_gram2_right := by decide +kernel

private def box27785_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram2_left.bind (run row27785Orientation.signs 3 0xb193b384b184))).map Grid.toRows)
private def box27785_4_gram3_run0 : Option (Grid 12) := box27785_4_gram3_run0Rows.map Grid.ofRows
private theorem box27785_4_gram3_run0_eq : (box27785_4_gram2_left.bind (run row27785Orientation.signs 3 0xb193b384b184)) = box27785_4_gram3_run0 := by decide +kernel

private theorem box27785_4_gram3_run : box27785_4_gram2_left.bind (run row27785Orientation.signs 3 0xb193b384b184) = box27785_4_gram3_run0 :=
  box27785_4_gram3_run0_eq

def box27785_4_gram3 : Tree 12 := .close 3 0xb193b384b184
private theorem box27785_4_gram3_checked : box27785_4_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram3_run (by decide +kernel)

private def box27785_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram2_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_4_gram4_run0 : Option (Grid 12) := box27785_4_gram4_run0Rows.map Grid.ofRows
private theorem box27785_4_gram4_run0_eq : (box27785_4_gram2_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_4_gram4_run0 := by decide +kernel

private theorem box27785_4_gram4_run : box27785_4_gram2_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_4_gram4_run0 :=
  box27785_4_gram4_run0_eq

private def box27785_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram4_run0 0 0 3 4 (72791875926357) false).map Grid.toRows)
private def box27785_4_gram4_left : Option (Grid 12) := box27785_4_gram4_leftRows.map Grid.ofRows
private theorem box27785_4_gram4_left_eq : splitChild? row27785Orientation.signs box27785_4_gram4_run0 0 0 3 4 (72791875926357) false = box27785_4_gram4_left := by decide +kernel

private def box27785_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram4_run0 0 0 3 4 (72791875926357) true).map Grid.toRows)
private def box27785_4_gram4_right : Option (Grid 12) := box27785_4_gram4_rightRows.map Grid.ofRows
private theorem box27785_4_gram4_right_eq : splitChild? row27785Orientation.signs box27785_4_gram4_run0 0 0 3 4 (72791875926357) true = box27785_4_gram4_right := by decide +kernel

private def box27785_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram4_left.bind (run row27785Orientation.signs 26 0xb064b493b043607276b164514351b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b593a0434051954153415431))).map Grid.toRows)
private def box27785_4_gram5_run0 : Option (Grid 12) := box27785_4_gram5_run0Rows.map Grid.ofRows
private theorem box27785_4_gram5_run0_eq : (box27785_4_gram4_left.bind (run row27785Orientation.signs 26 0xb064b493b043607276b164514351b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b593a0434051954153415431)) = box27785_4_gram5_run0 := by decide +kernel

private theorem box27785_4_gram5_run : box27785_4_gram4_left.bind (run row27785Orientation.signs 26 0xb064b493b043607276b164514351b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b593a0434051954153415431) = box27785_4_gram5_run0 :=
  box27785_4_gram5_run0_eq

def box27785_4_gram5 : Tree 12 := .close 26 0xb064b493b043607276b164514351b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b593a0434051954153415431
private theorem box27785_4_gram5_checked : box27785_4_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram5_run (by decide +kernel)

private def box27785_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram4_right.bind (run row27785Orientation.signs 32 0xa3b860b46450ba4060b46072a051503164b770a4a15454a3a0515341a3b8b7a8ba74a15454a3a143ba40a3b8b7a8a051ba40ba74a15454a3a143a051a3b8b7a8ba40ba74a154a05454a3a143a043a3b8b7a8ba40ba74b490b193b083b043a051b490b384b084b083a1439143a043904380434031))).map Grid.toRows)
private def box27785_4_gram6_run0 : Option (Grid 12) := box27785_4_gram6_run0Rows.map Grid.ofRows
private theorem box27785_4_gram6_run0_eq : (box27785_4_gram4_right.bind (run row27785Orientation.signs 32 0xa3b860b46450ba4060b46072a051503164b770a4a15454a3a0515341a3b8b7a8ba74a15454a3a143ba40a3b8b7a8a051ba40ba74a15454a3a143a051a3b8b7a8ba40ba74a154a05454a3a143a043a3b8b7a8ba40ba74b490b193b083b043a051b490b384b084b083a1439143a043904380434031)) = box27785_4_gram6_run0 := by decide +kernel

private def box27785_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram6_run0.bind (run row27785Orientation.signs 26 0xa3b860b46450ba4060b46072a051503164b770a4a15454a3a0515341a3b8b7a8ba74a15454a3a143ba40a3b8b7a8a051ba40ba74))).map Grid.toRows)
private def box27785_4_gram6_run32 : Option (Grid 12) := box27785_4_gram6_run32Rows.map Grid.ofRows
private theorem box27785_4_gram6_run32_eq : (box27785_4_gram6_run0.bind (run row27785Orientation.signs 26 0xa3b860b46450ba4060b46072a051503164b770a4a15454a3a0515341a3b8b7a8ba74a15454a3a143ba40a3b8b7a8a051ba40ba74)) = box27785_4_gram6_run32 := by decide +kernel

private theorem box27785_4_gram6_run : box27785_4_gram4_right.bind (run row27785Orientation.signs 58 0xa3b860b46450ba4060b46072a051503164b770a4a15454a3a0515341a3b8b7a8ba74a15454a3a143ba40a3b8b7a8a051ba40ba74a15454a3a143a051a3b8b7a8ba40ba74a154a05454a3a143a043a3b8b7a8ba40ba74b490b193b083b043a051b490b384b084b083a1439143a043904380434031) = box27785_4_gram6_run32 :=
  run_from_eq row27785Orientation.signs 32 26 0xa3b860b46450ba4060b46072a051503164b770a4a15454a3a0515341a3b8b7a8ba74a15454a3a143ba40a3b8b7a8a051ba40ba74a15454a3a143a051a3b8b7a8ba40ba74a154a05454a3a143a043a3b8b7a8ba40ba74b490b193b083b043a051b490b384b084b083a1439143a043904380434031 box27785_4_gram6_run0_eq (box27785_4_gram6_run32_eq)

private def box27785_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram6_run32 0 0 4 8 (-123727203044686) false).map Grid.toRows)
private def box27785_4_gram6_left : Option (Grid 12) := box27785_4_gram6_leftRows.map Grid.ofRows
private theorem box27785_4_gram6_left_eq : splitChild? row27785Orientation.signs box27785_4_gram6_run32 0 0 4 8 (-123727203044686) false = box27785_4_gram6_left := by decide +kernel

private def box27785_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram6_run32 0 0 4 8 (-123727203044686) true).map Grid.toRows)
private def box27785_4_gram6_right : Option (Grid 12) := box27785_4_gram6_rightRows.map Grid.ofRows
private theorem box27785_4_gram6_right_eq : splitChild? row27785Orientation.signs box27785_4_gram6_run32 0 0 4 8 (-123727203044686) true = box27785_4_gram6_right := by decide +kernel

private def box27785_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram6_left.bind (run row27785Orientation.signs 11 0x52b652a3a273a253b5435243b2403240428773a4a784))).map Grid.toRows)
private def box27785_4_gram7_run0 : Option (Grid 12) := box27785_4_gram7_run0Rows.map Grid.ofRows
private theorem box27785_4_gram7_run0_eq : (box27785_4_gram6_left.bind (run row27785Orientation.signs 11 0x52b652a3a273a253b5435243b2403240428773a4a784)) = box27785_4_gram7_run0 := by decide +kernel

private theorem box27785_4_gram7_run : box27785_4_gram6_left.bind (run row27785Orientation.signs 11 0x52b652a3a273a253b5435243b2403240428773a4a784) = box27785_4_gram7_run0 :=
  box27785_4_gram7_run0_eq

def box27785_4_gram7 : Tree 12 := .close 11 0x52b652a3a273a253b5435243b2403240428773a4a784
private theorem box27785_4_gram7_checked : box27785_4_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram7_run (by decide +kernel)

private def box27785_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram6_right.bind (run row27785Orientation.signs 32 0x75325271735175212150324042b775b652b6b27675a471a4a15454a35273b543a14376b1b5717351503142b0b490b24032407620a3b8b7a8617573b460b475a471a470a4ba7454a3b0726072a051534142b0b49032706450ba40a3b8b7a8a18761a5a68560b485a473a471a470a4a784b184a184b084ba7454a3a143a0436450))).map Grid.toRows)
private def box27785_4_gram8_run0 : Option (Grid 12) := box27785_4_gram8_run0Rows.map Grid.ofRows
private theorem box27785_4_gram8_run0_eq : (box27785_4_gram6_right.bind (run row27785Orientation.signs 32 0x75325271735175212150324042b775b652b6b27675a471a4a15454a35273b543a14376b1b5717351503142b0b490b24032407620a3b8b7a8617573b460b475a471a470a4ba7454a3b0726072a051534142b0b49032706450ba40a3b8b7a8a18761a5a68560b485a473a471a470a4a784b184a184b084ba7454a3a143a0436450)) = box27785_4_gram8_run0 := by decide +kernel

private def box27785_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram8_run0.bind (run row27785Orientation.signs 32 0x75325271735175212150324042b775b652b6b27675a471a4a15454a35273b543a14376b1b5717351503142b0b490b24032407620a3b8b7a8617573b460b475a4))).map Grid.toRows)
private def box27785_4_gram8_run32 : Option (Grid 12) := box27785_4_gram8_run32Rows.map Grid.ofRows
private theorem box27785_4_gram8_run32_eq : (box27785_4_gram8_run0.bind (run row27785Orientation.signs 32 0x75325271735175212150324042b775b652b6b27675a471a4a15454a35273b543a14376b1b5717351503142b0b490b24032407620a3b8b7a8617573b460b475a4)) = box27785_4_gram8_run32 := by decide +kernel

private theorem box27785_4_gram8_run : box27785_4_gram6_right.bind (run row27785Orientation.signs 64 0x75325271735175212150324042b775b652b6b27675a471a4a15454a35273b543a14376b1b5717351503142b0b490b24032407620a3b8b7a8617573b460b475a471a470a4ba7454a3b0726072a051534142b0b49032706450ba40a3b8b7a8a18761a5a68560b485a473a471a470a4a784b184a184b084ba7454a3a143a0436450) = box27785_4_gram8_run32 :=
  run_from_eq row27785Orientation.signs 32 32 0x75325271735175212150324042b775b652b6b27675a471a4a15454a35273b543a14376b1b5717351503142b0b490b24032407620a3b8b7a8617573b460b475a471a470a4ba7454a3b0726072a051534142b0b49032706450ba40a3b8b7a8a18761a5a68560b485a473a471a470a4a784b184a184b084ba7454a3a143a0436450 box27785_4_gram8_run0_eq (box27785_4_gram8_run32_eq)

def box27785_4_gram8 : Tree 12 := .close 64 0x75325271735175212150324042b775b652b6b27675a471a4a15454a35273b543a14376b1b5717351503142b0b490b24032407620a3b8b7a8617573b460b475a471a470a4ba7454a3b0726072a051534142b0b49032706450ba40a3b8b7a8a18761a5a68560b485a473a471a470a4a784b184a184b084ba7454a3a143a0436450
private theorem box27785_4_gram8_checked : box27785_4_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram8_run (by decide +kernel)

def box27785_4_gram6 : Tree 12 := .split 58 0xa3b860b46450ba4060b46072a051503164b770a4a15454a3a0515341a3b8b7a8ba74a15454a3a143ba40a3b8b7a8a051ba40ba74a15454a3a143a051a3b8b7a8ba40ba74a154a05454a3a143a043a3b8b7a8ba40ba74b490b193b083b043a051b490b384b084b083a1439143a043904380434031 4 8 (-123727203044686) box27785_4_gram7 box27785_4_gram8
private theorem box27785_4_gram6_checked : box27785_4_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram6_run box27785_4_gram6_left_eq box27785_4_gram6_right_eq box27785_4_gram7_checked box27785_4_gram8_checked

def box27785_4_gram4 : Tree 12 := .split 1 0xa784 3 4 (72791875926357) box27785_4_gram5 box27785_4_gram6
private theorem box27785_4_gram4_checked : box27785_4_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram4_run box27785_4_gram4_left_eq box27785_4_gram4_right_eq box27785_4_gram5_checked box27785_4_gram6_checked

def box27785_4_gram2 : Tree 12 := .split 8 0xb193a051b38491435043a15454a35431 4 8 (-140602135036034) box27785_4_gram3 box27785_4_gram4
private theorem box27785_4_gram2_checked : box27785_4_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram2_run box27785_4_gram2_left_eq box27785_4_gram2_right_eq box27785_4_gram3_checked box27785_4_gram4_checked

private def box27785_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram1_right.bind (run row27785Orientation.signs 32 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b471b480b4ba84a784b184ba74a043b781b4908430a3b8a09881b471b480b4ba84a784b184ba74b193b08398439143b0438043b7814031843043b981b471b480b4a784b184b4908430b193b0839143b0438043b781403143b971b4a041b490a1b875a4a784b18498b3ba93b193b0839143804354314031843043b9b384b483a743))).map Grid.toRows)
private def box27785_4_gram9_run0 : Option (Grid 12) := box27785_4_gram9_run0Rows.map Grid.ofRows
private theorem box27785_4_gram9_run0_eq : (box27785_4_gram1_right.bind (run row27785Orientation.signs 32 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b471b480b4ba84a784b184ba74a043b781b4908430a3b8a09881b471b480b4ba84a784b184ba74b193b08398439143b0438043b7814031843043b981b471b480b4a784b184b4908430b193b0839143b0438043b781403143b971b4a041b490a1b875a4a784b18498b3ba93b193b0839143804354314031843043b9b384b483a743)) = box27785_4_gram9_run0 := by decide +kernel

private def box27785_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram9_run0.bind (run row27785Orientation.signs 32 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b471b480b4ba84a784b184ba74a043b781b4908430a3b8a09881b471b480b4ba84a784b184ba74b193b08398439143b0438043b7814031843043b981b471b480b4))).map Grid.toRows)
private def box27785_4_gram9_run32 : Option (Grid 12) := box27785_4_gram9_run32Rows.map Grid.ofRows
private theorem box27785_4_gram9_run32_eq : (box27785_4_gram9_run0.bind (run row27785Orientation.signs 32 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b471b480b4ba84a784b184ba74a043b781b4908430a3b8a09881b471b480b4ba84a784b184ba74b193b08398439143b0438043b7814031843043b981b471b480b4)) = box27785_4_gram9_run32 := by decide +kernel

private def box27785_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram9_run32.bind (run row27785Orientation.signs 32 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b4))).map Grid.toRows)
private def box27785_4_gram9_run64 : Option (Grid 12) := box27785_4_gram9_run64Rows.map Grid.ofRows
private theorem box27785_4_gram9_run64_eq : (box27785_4_gram9_run32.bind (run row27785Orientation.signs 32 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b4)) = box27785_4_gram9_run64 := by decide +kernel

private def box27785_4_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram9_run64.bind (run row27785Orientation.signs 32 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430))).map Grid.toRows)
private def box27785_4_gram9_run96 : Option (Grid 12) := box27785_4_gram9_run96Rows.map Grid.ofRows
private theorem box27785_4_gram9_run96_eq : (box27785_4_gram9_run64.bind (run row27785Orientation.signs 32 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430)) = box27785_4_gram9_run96 := by decide +kernel

private def box27785_4_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram9_run96.bind (run row27785Orientation.signs 15 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532))).map Grid.toRows)
private def box27785_4_gram9_run128 : Option (Grid 12) := box27785_4_gram9_run128Rows.map Grid.ofRows
private theorem box27785_4_gram9_run128_eq : (box27785_4_gram9_run96.bind (run row27785Orientation.signs 15 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532)) = box27785_4_gram9_run128 := by decide +kernel

private theorem box27785_4_gram9_run : box27785_4_gram1_right.bind (run row27785Orientation.signs 143 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b471b480b4ba84a784b184ba74a043b781b4908430a3b8a09881b471b480b4ba84a784b184ba74b193b08398439143b0438043b7814031843043b981b471b480b4a784b184b4908430b193b0839143b0438043b781403143b971b4a041b490a1b875a4a784b18498b3ba93b193b0839143804354314031843043b9b384b483a743) = box27785_4_gram9_run128 :=
  run_from_eq row27785Orientation.signs 32 111 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b471b480b4ba84a784b184ba74a043b781b4908430a3b8a09881b471b480b4ba84a784b184ba74b193b08398439143b0438043b7814031843043b981b471b480b4a784b184b4908430b193b0839143b0438043b781403143b971b4a041b490a1b875a4a784b18498b3ba93b193b0839143804354314031843043b9b384b483a743 box27785_4_gram9_run0_eq (run_from_eq row27785Orientation.signs 32 79 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b471b480b4ba84a784b184ba74a043b781b4908430a3b8a09881b471b480b4ba84a784b184ba74b193b08398439143b0438043b7814031843043b981b471b480b4 box27785_4_gram9_run32_eq (run_from_eq row27785Orientation.signs 32 47 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b4 box27785_4_gram9_run64_eq (run_from_eq row27785Orientation.signs 32 15 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430 box27785_4_gram9_run96_eq (box27785_4_gram9_run128_eq))))

private def box27785_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram9_run128 0 0 4 8 (-123294482597185) false).map Grid.toRows)
private def box27785_4_gram9_left : Option (Grid 12) := box27785_4_gram9_leftRows.map Grid.ofRows
private theorem box27785_4_gram9_left_eq : splitChild? row27785Orientation.signs box27785_4_gram9_run128 0 0 4 8 (-123294482597185) false = box27785_4_gram9_left := by decide +kernel

private def box27785_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_4_gram9_run128 0 0 4 8 (-123294482597185) true).map Grid.toRows)
private def box27785_4_gram9_right : Option (Grid 12) := box27785_4_gram9_rightRows.map Grid.ofRows
private theorem box27785_4_gram9_right_eq : splitChild? row27785Orientation.signs box27785_4_gram9_run128 0 0 4 8 (-123294482597185) true = box27785_4_gram9_right := by decide +kernel

private def box27785_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram9_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_4_gram10_run0 : Option (Grid 12) := box27785_4_gram10_run0Rows.map Grid.ofRows
private theorem box27785_4_gram10_run0_eq : (box27785_4_gram9_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_4_gram10_run0 := by decide +kernel

private theorem box27785_4_gram10_run : box27785_4_gram9_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_4_gram10_run0 :=
  box27785_4_gram10_run0_eq

def box27785_4_gram10 : Tree 12 := .close 1 0x8043
private theorem box27785_4_gram10_checked : box27785_4_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27785_4_gram10_run (by decide +kernel)

private def box27785_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_4_gram9_right.bind (run row27785Orientation.signs 19 0xa273a25373a2a372324073a842b752b6b26573a4a78452a3a273a253b571b271a25132402130))).map Grid.toRows)
private def box27785_4_gram11_run0 : Option (Grid 12) := box27785_4_gram11_run0Rows.map Grid.ofRows
private theorem box27785_4_gram11_run0_eq : (box27785_4_gram9_right.bind (run row27785Orientation.signs 19 0xa273a25373a2a372324073a842b752b6b26573a4a78452a3a273a253b571b271a25132402130)) = box27785_4_gram11_run0 := by decide +kernel

private theorem box27785_4_gram11_run : box27785_4_gram9_right.bind (run row27785Orientation.signs 19 0xa273a25373a2a372324073a842b752b6b26573a4a78452a3a273a253b571b271a25132402130) = box27785_4_gram11_run0 :=
  box27785_4_gram11_run0_eq

def box27785_4_gram11 : Tree 12 := .close 19 0xa273a25373a2a372324073a842b752b6b26573a4a78452a3a273a253b571b271a25132402130
private theorem box27785_4_gram11_checked : box27785_4_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27785_4_gram11_run (by decide +kernel)

def box27785_4_gram9 : Tree 12 := .split 143 0xa3b8a1b8b7a873a842b752b6b27671b4ba7475a3b1935273914376b27532b490ba40b240324042b752b6b276b043a04376b2b54154314031b4903270b24043b9a3b8b7a873a842b770b473a4a784b184ba7475a354a3b0835273ba408430a3b8b7a873a880b473a4a784ba7475a3a043b4903270ba408430a3b8b7a880b470b473a4a784ba74b043a0438043b78175814031ba40843043b9a3b873a881b471b480b4ba84a784b184ba74a043b781b4908430a3b8a09881b471b480b4ba84a784b184ba74b193b08398439143b0438043b7814031843043b981b471b480b4a784b184b4908430b193b0839143b0438043b781403143b971b4a041b490a1b875a4a784b18498b3ba93b193b0839143804354314031843043b9b384b483a743 4 8 (-123294482597185) box27785_4_gram10 box27785_4_gram11
private theorem box27785_4_gram9_checked : box27785_4_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27785_4_gram9_run box27785_4_gram9_left_eq box27785_4_gram9_right_eq box27785_4_gram10_checked box27785_4_gram11_checked

def box27785_4_gram1 : Tree 12 := .split 4 0x4287843064814381 3 4 (92989388745598) box27785_4_gram2 box27785_4_gram9
theorem box27785_4_gram1_checked : box27785_4_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_4_gram1_run box27785_4_gram1_left_eq box27785_4_gram1_right_eq box27785_4_gram2_checked box27785_4_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
