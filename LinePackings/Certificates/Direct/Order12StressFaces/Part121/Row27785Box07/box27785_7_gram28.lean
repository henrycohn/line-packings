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
private def box27785_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram18_right.bind (run row27785Orientation.signs 2 0xa187a784))).map Grid.toRows)
private def box27785_7_gram28_run0 : Option (Grid 12) := box27785_7_gram28_run0Rows.map Grid.ofRows
private theorem box27785_7_gram28_run0_eq : (box27785_7_gram18_right.bind (run row27785Orientation.signs 2 0xa187a784)) = box27785_7_gram28_run0 := by decide +kernel

private theorem box27785_7_gram28_run : box27785_7_gram18_right.bind (run row27785Orientation.signs 2 0xa187a784) = box27785_7_gram28_run0 :=
  box27785_7_gram28_run0_eq

private def box27785_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram28_run0 0 0 3 4 (105720512636041) false).map Grid.toRows)
private def box27785_7_gram28_left : Option (Grid 12) := box27785_7_gram28_leftRows.map Grid.ofRows
private theorem box27785_7_gram28_left_eq : splitChild? row27785Orientation.signs box27785_7_gram28_run0 0 0 3 4 (105720512636041) false = box27785_7_gram28_left := by decide +kernel

private def box27785_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram28_run0 0 0 3 4 (105720512636041) true).map Grid.toRows)
private def box27785_7_gram28_right : Option (Grid 12) := box27785_7_gram28_rightRows.map Grid.ofRows
private theorem box27785_7_gram28_right_eq : splitChild? row27785Orientation.signs box27785_7_gram28_run0 0 0 3 4 (105720512636041) true = box27785_7_gram28_right := by decide +kernel

private def box27785_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram28_left.bind (run row27785Orientation.signs 26 0xa28782712180827121808271218082712180827070a4a08481939843a043a041984071a4a18454a3b193a1939143804354314031))).map Grid.toRows)
private def box27785_7_gram29_run0 : Option (Grid 12) := box27785_7_gram29_run0Rows.map Grid.ofRows
private theorem box27785_7_gram29_run0_eq : (box27785_7_gram28_left.bind (run row27785Orientation.signs 26 0xa28782712180827121808271218082712180827070a4a08481939843a043a041984071a4a18454a3b193a1939143804354314031)) = box27785_7_gram29_run0 := by decide +kernel

private theorem box27785_7_gram29_run : box27785_7_gram28_left.bind (run row27785Orientation.signs 26 0xa28782712180827121808271218082712180827070a4a08481939843a043a041984071a4a18454a3b193a1939143804354314031) = box27785_7_gram29_run0 :=
  box27785_7_gram29_run0_eq

private def box27785_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram29_run0 0 0 4 8 (-75218131257003) false).map Grid.toRows)
private def box27785_7_gram29_left : Option (Grid 12) := box27785_7_gram29_leftRows.map Grid.ofRows
private theorem box27785_7_gram29_left_eq : splitChild? row27785Orientation.signs box27785_7_gram29_run0 0 0 4 8 (-75218131257003) false = box27785_7_gram29_left := by decide +kernel

private def box27785_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram29_run0 0 0 4 8 (-75218131257003) true).map Grid.toRows)
private def box27785_7_gram29_right : Option (Grid 12) := box27785_7_gram29_rightRows.map Grid.ofRows
private theorem box27785_7_gram29_right_eq : splitChild? row27785Orientation.signs box27785_7_gram29_run0 0 0 4 8 (-75218131257003) true = box27785_7_gram29_right := by decide +kernel

private def box27785_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram29_left.bind (run row27785Orientation.signs 9 0x54a3b281827173a471a4a784a384b184a184))).map Grid.toRows)
private def box27785_7_gram30_run0 : Option (Grid 12) := box27785_7_gram30_run0Rows.map Grid.ofRows
private theorem box27785_7_gram30_run0_eq : (box27785_7_gram29_left.bind (run row27785Orientation.signs 9 0x54a3b281827173a471a4a784a384b184a184)) = box27785_7_gram30_run0 := by decide +kernel

private theorem box27785_7_gram30_run : box27785_7_gram29_left.bind (run row27785Orientation.signs 9 0x54a3b281827173a471a4a784a384b184a184) = box27785_7_gram30_run0 :=
  box27785_7_gram30_run0_eq

private def box27785_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram30_run0 0 0 3 4 (95769567130437) false).map Grid.toRows)
private def box27785_7_gram30_left : Option (Grid 12) := box27785_7_gram30_leftRows.map Grid.ofRows
private theorem box27785_7_gram30_left_eq : splitChild? row27785Orientation.signs box27785_7_gram30_run0 0 0 3 4 (95769567130437) false = box27785_7_gram30_left := by decide +kernel

private def box27785_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram30_run0 0 0 3 4 (95769567130437) true).map Grid.toRows)
private def box27785_7_gram30_right : Option (Grid 12) := box27785_7_gram30_rightRows.map Grid.ofRows
private theorem box27785_7_gram30_right_eq : splitChild? row27785Orientation.signs box27785_7_gram30_run0 0 0 3 4 (95769567130437) true = box27785_7_gram30_right := by decide +kernel

private def box27785_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram30_left.bind (run row27785Orientation.signs 28 0xb094b05454a3b453b562b28152818271b4902180b398b19852b685a4a384b08454a3b5938193b08398439143904380439541534154314031))).map Grid.toRows)
private def box27785_7_gram31_run0 : Option (Grid 12) := box27785_7_gram31_run0Rows.map Grid.ofRows
private theorem box27785_7_gram31_run0_eq : (box27785_7_gram30_left.bind (run row27785Orientation.signs 28 0xb094b05454a3b453b562b28152818271b4902180b398b19852b685a4a384b08454a3b5938193b08398439143904380439541534154314031)) = box27785_7_gram31_run0 := by decide +kernel

private theorem box27785_7_gram31_run : box27785_7_gram30_left.bind (run row27785Orientation.signs 28 0xb094b05454a3b453b562b28152818271b4902180b398b19852b685a4a384b08454a3b5938193b08398439143904380439541534154314031) = box27785_7_gram31_run0 :=
  box27785_7_gram31_run0_eq

def box27785_7_gram31 : Tree 12 := .close 28 0xb094b05454a3b453b562b28152818271b4902180b398b19852b685a4a384b08454a3b5938193b08398439143904380439541534154314031
private theorem box27785_7_gram31_checked : box27785_7_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram31_run (by decide +kernel)

private def box27785_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram30_right.bind (run row27785Orientation.signs 29 0x7152753252b675a454a352a3a273b543b2818271b49021803270b398b19870a4b384a3847384b084a0848193b08398439143a043904380434031))).map Grid.toRows)
private def box27785_7_gram32_run0 : Option (Grid 12) := box27785_7_gram32_run0Rows.map Grid.ofRows
private theorem box27785_7_gram32_run0_eq : (box27785_7_gram30_right.bind (run row27785Orientation.signs 29 0x7152753252b675a454a352a3a273b543b2818271b49021803270b398b19870a4b384a3847384b084a0848193b08398439143a043904380434031)) = box27785_7_gram32_run0 := by decide +kernel

private theorem box27785_7_gram32_run : box27785_7_gram30_right.bind (run row27785Orientation.signs 29 0x7152753252b675a454a352a3a273b543b2818271b49021803270b398b19870a4b384a3847384b084a0848193b08398439143a043904380434031) = box27785_7_gram32_run0 :=
  box27785_7_gram32_run0_eq

def box27785_7_gram32 : Tree 12 := .close 29 0x7152753252b675a454a352a3a273b543b2818271b49021803270b398b19870a4b384a3847384b084a0848193b08398439143a043904380434031
private theorem box27785_7_gram32_checked : box27785_7_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram32_run (by decide +kernel)

def box27785_7_gram30 : Tree 12 := .split 9 0x54a3b281827173a471a4a784a384b184a184 3 4 (95769567130437) box27785_7_gram31 box27785_7_gram32
private theorem box27785_7_gram30_checked : box27785_7_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram30_run box27785_7_gram30_left_eq box27785_7_gram30_right_eq box27785_7_gram31_checked box27785_7_gram32_checked

private def box27785_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram29_right.bind (run row27785Orientation.signs 32 0xb2818271b261826186b996b861b721b6b1769675617595a3b281827195418621762175212180a94052b6617575a454a3b193b781b2818671b57182715271a05176212180b39861a575a471a450a4a7849784a384b184a18452a38193984380433210))).map Grid.toRows)
private def box27785_7_gram33_run0 : Option (Grid 12) := box27785_7_gram33_run0Rows.map Grid.ofRows
private theorem box27785_7_gram33_run0_eq : (box27785_7_gram29_right.bind (run row27785Orientation.signs 32 0xb2818271b261826186b996b861b721b6b1769675617595a3b281827195418621762175212180a94052b6617575a454a3b193b781b2818671b57182715271a05176212180b39861a575a471a450a4a7849784a384b184a18452a38193984380433210)) = box27785_7_gram33_run0 := by decide +kernel

private def box27785_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram33_run0.bind (run row27785Orientation.signs 17 0xb2818271b261826186b996b861b721b6b1769675617595a3b2818271954186217621))).map Grid.toRows)
private def box27785_7_gram33_run32 : Option (Grid 12) := box27785_7_gram33_run32Rows.map Grid.ofRows
private theorem box27785_7_gram33_run32_eq : (box27785_7_gram33_run0.bind (run row27785Orientation.signs 17 0xb2818271b261826186b996b861b721b6b1769675617595a3b2818271954186217621)) = box27785_7_gram33_run32 := by decide +kernel

private theorem box27785_7_gram33_run : box27785_7_gram29_right.bind (run row27785Orientation.signs 49 0xb2818271b261826186b996b861b721b6b1769675617595a3b281827195418621762175212180a94052b6617575a454a3b193b781b2818671b57182715271a05176212180b39861a575a471a450a4a7849784a384b184a18452a38193984380433210) = box27785_7_gram33_run32 :=
  run_from_eq row27785Orientation.signs 32 17 0xb2818271b261826186b996b861b721b6b1769675617595a3b281827195418621762175212180a94052b6617575a454a3b193b781b2818671b57182715271a05176212180b39861a575a471a450a4a7849784a384b184a18452a38193984380433210 box27785_7_gram33_run0_eq (box27785_7_gram33_run32_eq)

def box27785_7_gram33 : Tree 12 := .close 49 0xb2818271b261826186b996b861b721b6b1769675617595a3b281827195418621762175212180a94052b6617575a454a3b193b781b2818671b57182715271a05176212180b39861a575a471a450a4a7849784a384b184a18452a38193984380433210
private theorem box27785_7_gram33_checked : box27785_7_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram33_run (by decide +kernel)

def box27785_7_gram29 : Tree 12 := .split 26 0xa28782712180827121808271218082712180827070a4a08481939843a043a041984071a4a18454a3b193a1939143804354314031 4 8 (-75218131257003) box27785_7_gram30 box27785_7_gram33
private theorem box27785_7_gram29_checked : box27785_7_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram29_run box27785_7_gram29_left_eq box27785_7_gram29_right_eq box27785_7_gram30_checked box27785_7_gram33_checked

private def box27785_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram28_right.bind (run row27785Orientation.signs 7 0xb043b493b083a043904380434031))).map Grid.toRows)
private def box27785_7_gram34_run0 : Option (Grid 12) := box27785_7_gram34_run0Rows.map Grid.ofRows
private theorem box27785_7_gram34_run0_eq : (box27785_7_gram28_right.bind (run row27785Orientation.signs 7 0xb043b493b083a043904380434031)) = box27785_7_gram34_run0 := by decide +kernel

private theorem box27785_7_gram34_run : box27785_7_gram28_right.bind (run row27785Orientation.signs 7 0xb043b493b083a043904380434031) = box27785_7_gram34_run0 :=
  box27785_7_gram34_run0_eq

private def box27785_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram34_run0 0 0 4 8 (-75218131257003) false).map Grid.toRows)
private def box27785_7_gram34_left : Option (Grid 12) := box27785_7_gram34_leftRows.map Grid.ofRows
private theorem box27785_7_gram34_left_eq : splitChild? row27785Orientation.signs box27785_7_gram34_run0 0 0 4 8 (-75218131257003) false = box27785_7_gram34_left := by decide +kernel

private def box27785_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram34_run0 0 0 4 8 (-75218131257003) true).map Grid.toRows)
private def box27785_7_gram34_right : Option (Grid 12) := box27785_7_gram34_rightRows.map Grid.ofRows
private theorem box27785_7_gram34_right_eq : splitChild? row27785Orientation.signs box27785_7_gram34_run0 0 0 4 8 (-75218131257003) true = box27785_7_gram34_right := by decide +kernel

private def box27785_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram34_left.bind (run row27785Orientation.signs 20 0xa3b8ba84a273b4903270a3b870a4ba84a084ba74b083a041b490a287a784b3847384a184b0848043))).map Grid.toRows)
private def box27785_7_gram35_run0 : Option (Grid 12) := box27785_7_gram35_run0Rows.map Grid.ofRows
private theorem box27785_7_gram35_run0_eq : (box27785_7_gram34_left.bind (run row27785Orientation.signs 20 0xa3b8ba84a273b4903270a3b870a4ba84a084ba74b083a041b490a287a784b3847384a184b0848043)) = box27785_7_gram35_run0 := by decide +kernel

private theorem box27785_7_gram35_run : box27785_7_gram34_left.bind (run row27785Orientation.signs 20 0xa3b8ba84a273b4903270a3b870a4ba84a084ba74b083a041b490a287a784b3847384a184b0848043) = box27785_7_gram35_run0 :=
  box27785_7_gram35_run0_eq

private def box27785_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram35_run0 0 0 3 4 (115671458141645) false).map Grid.toRows)
private def box27785_7_gram35_left : Option (Grid 12) := box27785_7_gram35_leftRows.map Grid.ofRows
private theorem box27785_7_gram35_left_eq : splitChild? row27785Orientation.signs box27785_7_gram35_run0 0 0 3 4 (115671458141645) false = box27785_7_gram35_left := by decide +kernel

private def box27785_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram35_run0 0 0 3 4 (115671458141645) true).map Grid.toRows)
private def box27785_7_gram35_right : Option (Grid 12) := box27785_7_gram35_rightRows.map Grid.ofRows
private theorem box27785_7_gram35_right_eq : splitChild? row27785Orientation.signs box27785_7_gram35_run0 0 0 3 4 (115671458141645) true = box27785_7_gram35_right := by decide +kernel

private def box27785_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram35_left.bind (run row27785Orientation.signs 32 0xa2736072534132a0a94064b773a470a454a3a273a04332a0a3b8b7a8a27332a0ba40a273a04332a0b490a3b8ba407384b084b19391438143b043a0439043804354314031))).map Grid.toRows)
private def box27785_7_gram36_run0 : Option (Grid 12) := box27785_7_gram36_run0Rows.map Grid.ofRows
private theorem box27785_7_gram36_run0_eq : (box27785_7_gram35_left.bind (run row27785Orientation.signs 32 0xa2736072534132a0a94064b773a470a454a3a273a04332a0a3b8b7a8a27332a0ba40a273a04332a0b490a3b8ba407384b084b19391438143b043a0439043804354314031)) = box27785_7_gram36_run0 := by decide +kernel

private def box27785_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram36_run0.bind (run row27785Orientation.signs 2 0xa2736072))).map Grid.toRows)
private def box27785_7_gram36_run32 : Option (Grid 12) := box27785_7_gram36_run32Rows.map Grid.ofRows
private theorem box27785_7_gram36_run32_eq : (box27785_7_gram36_run0.bind (run row27785Orientation.signs 2 0xa2736072)) = box27785_7_gram36_run32 := by decide +kernel

private theorem box27785_7_gram36_run : box27785_7_gram35_left.bind (run row27785Orientation.signs 34 0xa2736072534132a0a94064b773a470a454a3a273a04332a0a3b8b7a8a27332a0ba40a273a04332a0b490a3b8ba407384b084b19391438143b043a0439043804354314031) = box27785_7_gram36_run32 :=
  run_from_eq row27785Orientation.signs 32 2 0xa2736072534132a0a94064b773a470a454a3a273a04332a0a3b8b7a8a27332a0ba40a273a04332a0b490a3b8ba407384b084b19391438143b043a0439043804354314031 box27785_7_gram36_run0_eq (box27785_7_gram36_run32_eq)

private def box27785_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram36_run32 0 0 4 8 (-80625284235425) false).map Grid.toRows)
private def box27785_7_gram36_left : Option (Grid 12) := box27785_7_gram36_leftRows.map Grid.ofRows
private theorem box27785_7_gram36_left_eq : splitChild? row27785Orientation.signs box27785_7_gram36_run32 0 0 4 8 (-80625284235425) false = box27785_7_gram36_left := by decide +kernel

private def box27785_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram36_run32 0 0 4 8 (-80625284235425) true).map Grid.toRows)
private def box27785_7_gram36_right : Option (Grid 12) := box27785_7_gram36_rightRows.map Grid.ofRows
private theorem box27785_7_gram36_right_eq : splitChild? row27785Orientation.signs box27785_7_gram36_run32 0 0 4 8 (-80625284235425) true = box27785_7_gram36_right := by decide +kernel

private def box27785_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram36_left.bind (run row27785Orientation.signs 32 0x52b6b27452a342a3a273a253b562b571b271534132a0b4902130b7a852b6b27671a4ba8475a354a352a3b193a193b083a273804376b2b571b271803132a0b4902130b7a875a473a471a4ba84a784b384a3847384a184b084a2738143804332a0))).map Grid.toRows)
private def box27785_7_gram37_run0 : Option (Grid 12) := box27785_7_gram37_run0Rows.map Grid.ofRows
private theorem box27785_7_gram37_run0_eq : (box27785_7_gram36_left.bind (run row27785Orientation.signs 32 0x52b6b27452a342a3a273a253b562b571b271534132a0b4902130b7a852b6b27671a4ba8475a354a352a3b193a193b083a273804376b2b571b271803132a0b4902130b7a875a473a471a4ba84a784b384a3847384a184b084a2738143804332a0)) = box27785_7_gram37_run0 := by decide +kernel

private def box27785_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram37_run0.bind (run row27785Orientation.signs 16 0x52b6b27452a342a3a273a253b562b571b271534132a0b4902130b7a852b6b276))).map Grid.toRows)
private def box27785_7_gram37_run32 : Option (Grid 12) := box27785_7_gram37_run32Rows.map Grid.ofRows
private theorem box27785_7_gram37_run32_eq : (box27785_7_gram37_run0.bind (run row27785Orientation.signs 16 0x52b6b27452a342a3a273a253b562b571b271534132a0b4902130b7a852b6b276)) = box27785_7_gram37_run32 := by decide +kernel

private theorem box27785_7_gram37_run : box27785_7_gram36_left.bind (run row27785Orientation.signs 48 0x52b6b27452a342a3a273a253b562b571b271534132a0b4902130b7a852b6b27671a4ba8475a354a352a3b193a193b083a273804376b2b571b271803132a0b4902130b7a875a473a471a4ba84a784b384a3847384a184b084a2738143804332a0) = box27785_7_gram37_run32 :=
  run_from_eq row27785Orientation.signs 32 16 0x52b6b27452a342a3a273a253b562b571b271534132a0b4902130b7a852b6b27671a4ba8475a354a352a3b193a193b083a273804376b2b571b271803132a0b4902130b7a875a473a471a4ba84a784b384a3847384a184b084a2738143804332a0 box27785_7_gram37_run0_eq (box27785_7_gram37_run32_eq)

def box27785_7_gram37 : Tree 12 := .close 48 0x52b6b27452a342a3a273a253b562b571b271534132a0b4902130b7a852b6b27671a4ba8475a354a352a3b193a193b083a273804376b2b571b271803132a0b4902130b7a875a473a471a4ba84a784b384a3847384a184b084a2738143804332a0
private theorem box27785_7_gram37_checked : box27785_7_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram37_run (by decide +kernel)

private def box27785_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram36_right.bind (run row27785Orientation.signs 32 0xb761762121b0b7a861b7b276b176617571a4ba84b08475a3b193a193b072b4907620b7a861a560b475a473a470a4ba84a784b384a3847384a184b084a0848193984380439841))).map Grid.toRows)
private def box27785_7_gram38_run0 : Option (Grid 12) := box27785_7_gram38_run0Rows.map Grid.ofRows
private theorem box27785_7_gram38_run0_eq : (box27785_7_gram36_right.bind (run row27785Orientation.signs 32 0xb761762121b0b7a861b7b276b176617571a4ba84b08475a3b193a193b072b4907620b7a861a560b475a473a470a4ba84a784b384a3847384a184b084a0848193984380439841)) = box27785_7_gram38_run0 := by decide +kernel

private def box27785_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram38_run0.bind (run row27785Orientation.signs 3 0xb761762121b0))).map Grid.toRows)
private def box27785_7_gram38_run32 : Option (Grid 12) := box27785_7_gram38_run32Rows.map Grid.ofRows
private theorem box27785_7_gram38_run32_eq : (box27785_7_gram38_run0.bind (run row27785Orientation.signs 3 0xb761762121b0)) = box27785_7_gram38_run32 := by decide +kernel

private theorem box27785_7_gram38_run : box27785_7_gram36_right.bind (run row27785Orientation.signs 35 0xb761762121b0b7a861b7b276b176617571a4ba84b08475a3b193a193b072b4907620b7a861a560b475a473a470a4ba84a784b384a3847384a184b084a0848193984380439841) = box27785_7_gram38_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0xb761762121b0b7a861b7b276b176617571a4ba84b08475a3b193a193b072b4907620b7a861a560b475a473a470a4ba84a784b384a3847384a184b084a0848193984380439841 box27785_7_gram38_run0_eq (box27785_7_gram38_run32_eq)

def box27785_7_gram38 : Tree 12 := .close 35 0xb761762121b0b7a861b7b276b176617571a4ba84b08475a3b193a193b072b4907620b7a861a560b475a473a470a4ba84a784b384a3847384a184b084a0848193984380439841
private theorem box27785_7_gram38_checked : box27785_7_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram38_run (by decide +kernel)

def box27785_7_gram36 : Tree 12 := .split 34 0xa2736072534132a0a94064b773a470a454a3a273a04332a0a3b8b7a8a27332a0ba40a273a04332a0b490a3b8ba407384b084b19391438143b043a0439043804354314031 4 8 (-80625284235425) box27785_7_gram37 box27785_7_gram38
private theorem box27785_7_gram36_checked : box27785_7_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram36_run box27785_7_gram36_left_eq box27785_7_gram36_right_eq box27785_7_gram37_checked box27785_7_gram38_checked

private def box27785_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram35_right.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a25353a2b562a3527352b571b271a25132a02130a3b8b7a852b6b276b39475a352a3b193a273a253a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba84b18475a3a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031))).map Grid.toRows)
private def box27785_7_gram39_run0 : Option (Grid 12) := box27785_7_gram39_run0Rows.map Grid.ofRows
private theorem box27785_7_gram39_run0_eq : (box27785_7_gram35_right.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a25353a2b562a3527352b571b271a25132a02130a3b8b7a852b6b276b39475a352a3b193a273a253a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba84b18475a3a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031)) = box27785_7_gram39_run0 := by decide +kernel

private def box27785_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram39_run0.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a25353a2b562a3527352b571b271a25132a02130a3b8b7a852b6b276b39475a352a3b193a273a253a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193))).map Grid.toRows)
private def box27785_7_gram39_run32 : Option (Grid 12) := box27785_7_gram39_run32Rows.map Grid.ofRows
private theorem box27785_7_gram39_run32_eq : (box27785_7_gram39_run0.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a25353a2b562a3527352b571b271a25132a02130a3b8b7a852b6b276b39475a352a3b193a273a253a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193)) = box27785_7_gram39_run32 := by decide +kernel

private def box27785_7_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram39_run32.bind (run row27785Orientation.signs 11 0xb26552a3b273a273a25353a2b562a3527352b571b271))).map Grid.toRows)
private def box27785_7_gram39_run64 : Option (Grid 12) := box27785_7_gram39_run64Rows.map Grid.ofRows
private theorem box27785_7_gram39_run64_eq : (box27785_7_gram39_run32.bind (run row27785Orientation.signs 11 0xb26552a3b273a273a25353a2b562a3527352b571b271)) = box27785_7_gram39_run64 := by decide +kernel

private theorem box27785_7_gram39_run : box27785_7_gram35_right.bind (run row27785Orientation.signs 75 0xb26552a3b273a273a25353a2b562a3527352b571b271a25132a02130a3b8b7a852b6b276b39475a352a3b193a273a253a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba84b18475a3a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031) = box27785_7_gram39_run64 :=
  run_from_eq row27785Orientation.signs 32 43 0xb26552a3b273a273a25353a2b562a3527352b571b271a25132a02130a3b8b7a852b6b276b39475a352a3b193a273a253a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba84b18475a3a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031 box27785_7_gram39_run0_eq (run_from_eq row27785Orientation.signs 32 11 0xb26552a3b273a273a25353a2b562a3527352b571b271a25132a02130a3b8b7a852b6b276b39475a352a3b193a273a253a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193 box27785_7_gram39_run32_eq (box27785_7_gram39_run64_eq))

def box27785_7_gram39 : Tree 12 := .close 75 0xb26552a3b273a273a25353a2b562a3527352b571b271a25132a02130a3b8b7a852b6b276b39475a352a3b193a273a253a04376b27532b571b27132a0b490ba402130a3b8b7a852b671a4b394ba8475a352a3b193a193a273b043a043b57132a0b490a940a3b8b7a871a4b394b194ba84b18475a3a193b083a273903132a0b49075a4b3847384b084a0849143b043a043904380434031
private theorem box27785_7_gram39_checked : box27785_7_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram39_run (by decide +kernel)

def box27785_7_gram35 : Tree 12 := .split 20 0xa3b8ba84a273b4903270a3b870a4ba84a084ba74b083a041b490a287a784b3847384a184b0848043 3 4 (115671458141645) box27785_7_gram36 box27785_7_gram39
private theorem box27785_7_gram35_checked : box27785_7_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram35_run box27785_7_gram35_left_eq box27785_7_gram35_right_eq box27785_7_gram36_checked box27785_7_gram39_checked

private def box27785_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram34_right.bind (run row27785Orientation.signs 7 0x75a3a041a28775a4a7847384a184))).map Grid.toRows)
private def box27785_7_gram40_run0 : Option (Grid 12) := box27785_7_gram40_run0Rows.map Grid.ofRows
private theorem box27785_7_gram40_run0_eq : (box27785_7_gram34_right.bind (run row27785Orientation.signs 7 0x75a3a041a28775a4a7847384a184)) = box27785_7_gram40_run0 := by decide +kernel

private theorem box27785_7_gram40_run : box27785_7_gram34_right.bind (run row27785Orientation.signs 7 0x75a3a041a28775a4a7847384a184) = box27785_7_gram40_run0 :=
  box27785_7_gram40_run0_eq

private def box27785_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram40_run0 0 0 3 4 (115671458141645) false).map Grid.toRows)
private def box27785_7_gram40_left : Option (Grid 12) := box27785_7_gram40_leftRows.map Grid.ofRows
private theorem box27785_7_gram40_left_eq : splitChild? row27785Orientation.signs box27785_7_gram40_run0 0 0 3 4 (115671458141645) false = box27785_7_gram40_left := by decide +kernel

private def box27785_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram40_run0 0 0 3 4 (115671458141645) true).map Grid.toRows)
private def box27785_7_gram40_right : Option (Grid 12) := box27785_7_gram40_rightRows.map Grid.ofRows
private theorem box27785_7_gram40_right_eq : splitChild? row27785Orientation.signs box27785_7_gram40_run0 0 0 3 4 (115671458141645) true = box27785_7_gram40_right := by decide +kernel

private def box27785_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram40_left.bind (run row27785Orientation.signs 32 0x752121b752b621b6b1756175b26575a352a3b193a273b56261527532b571b271534132a07620b7a8b398b19852b6b27660b471a4b3847384b184a184b08475a354a352a3a1938193a273984376b260726481b571b271ba90b490218082703270ba40a940984073a471a470a4a3847384b084a084b193b08391438143a043904380434031))).map Grid.toRows)
private def box27785_7_gram41_run0 : Option (Grid 12) := box27785_7_gram41_run0Rows.map Grid.ofRows
private theorem box27785_7_gram41_run0_eq : (box27785_7_gram40_left.bind (run row27785Orientation.signs 32 0x752121b752b621b6b1756175b26575a352a3b193a273b56261527532b571b271534132a07620b7a8b398b19852b6b27660b471a4b3847384b184a184b08475a354a352a3a1938193a273984376b260726481b571b271ba90b490218082703270ba40a940984073a471a470a4a3847384b084a084b193b08391438143a043904380434031)) = box27785_7_gram41_run0 := by decide +kernel

private def box27785_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram41_run0.bind (run row27785Orientation.signs 32 0x752121b752b621b6b1756175b26575a352a3b193a273b56261527532b571b271534132a07620b7a8b398b19852b6b27660b471a4b3847384b184a184b08475a354a352a3))).map Grid.toRows)
private def box27785_7_gram41_run32 : Option (Grid 12) := box27785_7_gram41_run32Rows.map Grid.ofRows
private theorem box27785_7_gram41_run32_eq : (box27785_7_gram41_run0.bind (run row27785Orientation.signs 32 0x752121b752b621b6b1756175b26575a352a3b193a273b56261527532b571b271534132a07620b7a8b398b19852b6b27660b471a4b3847384b184a184b08475a354a352a3)) = box27785_7_gram41_run32 := by decide +kernel

private def box27785_7_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram41_run32.bind (run row27785Orientation.signs 2 0x752121b7))).map Grid.toRows)
private def box27785_7_gram41_run64 : Option (Grid 12) := box27785_7_gram41_run64Rows.map Grid.ofRows
private theorem box27785_7_gram41_run64_eq : (box27785_7_gram41_run32.bind (run row27785Orientation.signs 2 0x752121b7)) = box27785_7_gram41_run64 := by decide +kernel

private theorem box27785_7_gram41_run : box27785_7_gram40_left.bind (run row27785Orientation.signs 66 0x752121b752b621b6b1756175b26575a352a3b193a273b56261527532b571b271534132a07620b7a8b398b19852b6b27660b471a4b3847384b184a184b08475a354a352a3a1938193a273984376b260726481b571b271ba90b490218082703270ba40a940984073a471a470a4a3847384b084a084b193b08391438143a043904380434031) = box27785_7_gram41_run64 :=
  run_from_eq row27785Orientation.signs 32 34 0x752121b752b621b6b1756175b26575a352a3b193a273b56261527532b571b271534132a07620b7a8b398b19852b6b27660b471a4b3847384b184a184b08475a354a352a3a1938193a273984376b260726481b571b271ba90b490218082703270ba40a940984073a471a470a4a3847384b084a084b193b08391438143a043904380434031 box27785_7_gram41_run0_eq (run_from_eq row27785Orientation.signs 32 2 0x752121b752b621b6b1756175b26575a352a3b193a273b56261527532b571b271534132a07620b7a8b398b19852b6b27660b471a4b3847384b184a184b08475a354a352a3 box27785_7_gram41_run32_eq (box27785_7_gram41_run64_eq))

def box27785_7_gram41 : Tree 12 := .close 66 0x752121b752b621b6b1756175b26575a352a3b193a273b56261527532b571b271534132a07620b7a8b398b19852b6b27660b471a4b3847384b184a184b08475a354a352a3a1938193a273984376b260726481b571b271ba90b490218082703270ba40a940984073a471a470a4a3847384b084a084b193b08391438143a043904380434031
private theorem box27785_7_gram41_checked : box27785_7_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram41_run (by decide +kernel)

private def box27785_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram40_right.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a193a273a25353a2735232a02130a3b852b6b394a273a253b571b27132a0b490ba40213052b6b08475a352a3b193a273b571b27132a02130a3b8b7a871a4b394b193a193a27332a0b490ba40a3b8b394b084a273a3419031ba90b4903270ba40a94070a4b3847384a184b084a084b08391438143a043904380434031))).map Grid.toRows)
private def box27785_7_gram42_run0 : Option (Grid 12) := box27785_7_gram42_run0Rows.map Grid.ofRows
private theorem box27785_7_gram42_run0_eq : (box27785_7_gram40_right.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a193a273a25353a2735232a02130a3b852b6b394a273a253b571b27132a0b490ba40213052b6b08475a352a3b193a273b571b27132a02130a3b8b7a871a4b394b193a193a27332a0b490ba40a3b8b394b084a273a3419031ba90b4903270ba40a94070a4b3847384a184b084a084b08391438143a043904380434031)) = box27785_7_gram42_run0 := by decide +kernel

private def box27785_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram42_run0.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a193a273a25353a2735232a02130a3b852b6b394a273a253b571b27132a0b490ba40213052b6b08475a352a3b193a273b571b27132a02130a3b8b7a8))).map Grid.toRows)
private def box27785_7_gram42_run32 : Option (Grid 12) := box27785_7_gram42_run32Rows.map Grid.ofRows
private theorem box27785_7_gram42_run32_eq : (box27785_7_gram42_run0.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a193a273a25353a2735232a02130a3b852b6b394a273a253b571b27132a0b490ba40213052b6b08475a352a3b193a273b571b27132a02130a3b8b7a8)) = box27785_7_gram42_run32 := by decide +kernel

private def box27785_7_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram42_run32.bind (run row27785Orientation.signs 2 0x21b721a5))).map Grid.toRows)
private def box27785_7_gram42_run64 : Option (Grid 12) := box27785_7_gram42_run64Rows.map Grid.ofRows
private theorem box27785_7_gram42_run64_eq : (box27785_7_gram42_run32.bind (run row27785Orientation.signs 2 0x21b721a5)) = box27785_7_gram42_run64 := by decide +kernel

private theorem box27785_7_gram42_run : box27785_7_gram40_right.bind (run row27785Orientation.signs 66 0x21b721a5b26552a3a193a273a25353a2735232a02130a3b852b6b394a273a253b571b27132a0b490ba40213052b6b08475a352a3b193a273b571b27132a02130a3b8b7a871a4b394b193a193a27332a0b490ba40a3b8b394b084a273a3419031ba90b4903270ba40a94070a4b3847384a184b084a084b08391438143a043904380434031) = box27785_7_gram42_run64 :=
  run_from_eq row27785Orientation.signs 32 34 0x21b721a5b26552a3a193a273a25353a2735232a02130a3b852b6b394a273a253b571b27132a0b490ba40213052b6b08475a352a3b193a273b571b27132a02130a3b8b7a871a4b394b193a193a27332a0b490ba40a3b8b394b084a273a3419031ba90b4903270ba40a94070a4b3847384a184b084a084b08391438143a043904380434031 box27785_7_gram42_run0_eq (run_from_eq row27785Orientation.signs 32 2 0x21b721a5b26552a3a193a273a25353a2735232a02130a3b852b6b394a273a253b571b27132a0b490ba40213052b6b08475a352a3b193a273b571b27132a02130a3b8b7a8 box27785_7_gram42_run32_eq (box27785_7_gram42_run64_eq))

def box27785_7_gram42 : Tree 12 := .close 66 0x21b721a5b26552a3a193a273a25353a2735232a02130a3b852b6b394a273a253b571b27132a0b490ba40213052b6b08475a352a3b193a273b571b27132a02130a3b8b7a871a4b394b193a193a27332a0b490ba40a3b8b394b084a273a3419031ba90b4903270ba40a94070a4b3847384a184b084a084b08391438143a043904380434031
private theorem box27785_7_gram42_checked : box27785_7_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram42_run (by decide +kernel)

def box27785_7_gram40 : Tree 12 := .split 7 0x75a3a041a28775a4a7847384a184 3 4 (115671458141645) box27785_7_gram41 box27785_7_gram42
private theorem box27785_7_gram40_checked : box27785_7_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram40_run box27785_7_gram40_left_eq box27785_7_gram40_right_eq box27785_7_gram41_checked box27785_7_gram42_checked

def box27785_7_gram34 : Tree 12 := .split 7 0xb043b493b083a043904380434031 4 8 (-75218131257003) box27785_7_gram35 box27785_7_gram40
private theorem box27785_7_gram34_checked : box27785_7_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram34_run box27785_7_gram34_left_eq box27785_7_gram34_right_eq box27785_7_gram35_checked box27785_7_gram40_checked

def box27785_7_gram28 : Tree 12 := .split 2 0xa187a784 3 4 (105720512636041) box27785_7_gram29 box27785_7_gram34
theorem box27785_7_gram28_checked : box27785_7_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram28_run box27785_7_gram28_left_eq box27785_7_gram28_right_eq box27785_7_gram29_checked box27785_7_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
