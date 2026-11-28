module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

/-! # Gram checks for row 27785 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram22_left.bind (run row27785Orientation.signs 3 0xb384b083b481))).map Grid.toRows)
private def box27785_9_gram23_run0 : Option (Grid 12) := box27785_9_gram23_run0Rows.map Grid.ofRows
private theorem box27785_9_gram23_run0_eq : (box27785_9_gram22_left.bind (run row27785Orientation.signs 3 0xb384b083b481)) = box27785_9_gram23_run0 := by decide +kernel

private theorem box27785_9_gram23_run : box27785_9_gram22_left.bind (run row27785Orientation.signs 3 0xb384b083b481) = box27785_9_gram23_run0 :=
  box27785_9_gram23_run0_eq

private def box27785_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram23_run0 0 0 3 4 (106029984102529) false).map Grid.toRows)
private def box27785_9_gram23_left : Option (Grid 12) := box27785_9_gram23_leftRows.map Grid.ofRows
private theorem box27785_9_gram23_left_eq : splitChild? row27785Orientation.signs box27785_9_gram23_run0 0 0 3 4 (106029984102529) false = box27785_9_gram23_left := by decide +kernel

private def box27785_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram23_run0 0 0 3 4 (106029984102529) true).map Grid.toRows)
private def box27785_9_gram23_right : Option (Grid 12) := box27785_9_gram23_rightRows.map Grid.ofRows
private theorem box27785_9_gram23_right_eq : splitChild? row27785Orientation.signs box27785_9_gram23_run0 0 0 3 4 (106029984102529) true = box27785_9_gram23_right := by decide +kernel

private def box27785_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram23_left.bind (run row27785Orientation.signs 10 0xa051b0435043a18454a3b493a193914354314031))).map Grid.toRows)
private def box27785_9_gram24_run0 : Option (Grid 12) := box27785_9_gram24_run0Rows.map Grid.ofRows
private theorem box27785_9_gram24_run0_eq : (box27785_9_gram23_left.bind (run row27785Orientation.signs 10 0xa051b0435043a18454a3b493a193914354314031)) = box27785_9_gram24_run0 := by decide +kernel

private theorem box27785_9_gram24_run : box27785_9_gram23_left.bind (run row27785Orientation.signs 10 0xa051b0435043a18454a3b493a193914354314031) = box27785_9_gram24_run0 :=
  box27785_9_gram24_run0_eq

private def box27785_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram24_run0 0 0 4 8 (-97572272039348) false).map Grid.toRows)
private def box27785_9_gram24_left : Option (Grid 12) := box27785_9_gram24_leftRows.map Grid.ofRows
private theorem box27785_9_gram24_left_eq : splitChild? row27785Orientation.signs box27785_9_gram24_run0 0 0 4 8 (-97572272039348) false = box27785_9_gram24_left := by decide +kernel

private def box27785_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram24_run0 0 0 4 8 (-97572272039348) true).map Grid.toRows)
private def box27785_9_gram24_right : Option (Grid 12) := box27785_9_gram24_rightRows.map Grid.ofRows
private theorem box27785_9_gram24_right_eq : splitChild? row27785Orientation.signs box27785_9_gram24_run0 0 0 4 8 (-97572272039348) true = box27785_9_gram24_right := by decide +kernel

private def box27785_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram24_left.bind (run row27785Orientation.signs 32 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b49032707620a3b8b7a864b761b7b27660b470a4ba74a043b072b4907620a3b8b7a864b760b470a4ba74a043b072b490a3b8b7a864b7ba74b072b490b7a870a4ba74a043b072b490a3b8b7a8ba74b072b490b7a870a4ba74a043b0726072a3b8b7a870a4ba74a043b490a3b8b7a8ba84ba74b083b490a784b3847384b184a184b0848043))).map Grid.toRows)
private def box27785_9_gram25_run0 : Option (Grid 12) := box27785_9_gram25_run0Rows.map Grid.ofRows
private theorem box27785_9_gram25_run0_eq : (box27785_9_gram24_left.bind (run row27785Orientation.signs 32 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b49032707620a3b8b7a864b761b7b27660b470a4ba74a043b072b4907620a3b8b7a864b760b470a4ba74a043b072b490a3b8b7a864b7ba74b072b490b7a870a4ba74a043b072b490a3b8b7a8ba74b072b490b7a870a4ba74a043b0726072a3b8b7a870a4ba74a043b490a3b8b7a8ba84ba74b083b490a784b3847384b184a184b0848043)) = box27785_9_gram25_run0 := by decide +kernel

private def box27785_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram25_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b49032707620a3b8b7a864b761b7b27660b470a4ba74a043b072b4907620a3b8b7a864b760b470a4ba74a043b072b490a3b8b7a864b7ba74b072b490b7a870a4ba74a043))).map Grid.toRows)
private def box27785_9_gram25_run32 : Option (Grid 12) := box27785_9_gram25_run32Rows.map Grid.ofRows
private theorem box27785_9_gram25_run32_eq : (box27785_9_gram25_run0.bind (run row27785Orientation.signs 32 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b49032707620a3b8b7a864b761b7b27660b470a4ba74a043b072b4907620a3b8b7a864b760b470a4ba74a043b072b490a3b8b7a864b7ba74b072b490b7a870a4ba74a043)) = box27785_9_gram25_run32 := by decide +kernel

private def box27785_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram25_run32.bind (run row27785Orientation.signs 19 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b4903270))).map Grid.toRows)
private def box27785_9_gram25_run64 : Option (Grid 12) := box27785_9_gram25_run64Rows.map Grid.ofRows
private theorem box27785_9_gram25_run64_eq : (box27785_9_gram25_run32.bind (run row27785Orientation.signs 19 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b4903270)) = box27785_9_gram25_run64 := by decide +kernel

private theorem box27785_9_gram25_run : box27785_9_gram24_left.bind (run row27785Orientation.signs 83 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b49032707620a3b8b7a864b761b7b27660b470a4ba74a043b072b4907620a3b8b7a864b760b470a4ba74a043b072b490a3b8b7a864b7ba74b072b490b7a870a4ba74a043b072b490a3b8b7a8ba74b072b490b7a870a4ba74a043b0726072a3b8b7a870a4ba74a043b490a3b8b7a8ba84ba74b083b490a784b3847384b184a184b0848043) = box27785_9_gram25_run64 :=
  run_from_eq row27785Orientation.signs 32 51 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b49032707620a3b8b7a864b761b7b27660b470a4ba74a043b072b4907620a3b8b7a864b760b470a4ba74a043b072b490a3b8b7a864b7ba74b072b490b7a870a4ba74a043b072b490a3b8b7a8ba74b072b490b7a870a4ba74a043b0726072a3b8b7a870a4ba74a043b490a3b8b7a8ba84ba74b083b490a784b3847384b184a184b0848043 box27785_9_gram25_run0_eq (run_from_eq row27785Orientation.signs 32 19 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b49032707620a3b8b7a864b761b7b27660b470a4ba74a043b072b4907620a3b8b7a864b760b470a4ba74a043b072b490a3b8b7a864b7ba74b072b490b7a870a4ba74a043 box27785_9_gram25_run32_eq (box27785_9_gram25_run64_eq))

private def box27785_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram25_run64 0 0 3 4 (96281288155332) false).map Grid.toRows)
private def box27785_9_gram25_left : Option (Grid 12) := box27785_9_gram25_leftRows.map Grid.ofRows
private theorem box27785_9_gram25_left_eq : splitChild? row27785Orientation.signs box27785_9_gram25_run64 0 0 3 4 (96281288155332) false = box27785_9_gram25_left := by decide +kernel

private def box27785_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram25_run64 0 0 3 4 (96281288155332) true).map Grid.toRows)
private def box27785_9_gram25_right : Option (Grid 12) := box27785_9_gram25_rightRows.map Grid.ofRows
private theorem box27785_9_gram25_right_eq : splitChild? row27785Orientation.signs box27785_9_gram25_run64 0 0 3 4 (96281288155332) true = box27785_9_gram25_right := by decide +kernel

private def box27785_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram25_left.bind (run row27785Orientation.signs 11 0x706276b1617575a471a454a3b193a143914354317620))).map Grid.toRows)
private def box27785_9_gram26_run0 : Option (Grid 12) := box27785_9_gram26_run0Rows.map Grid.ofRows
private theorem box27785_9_gram26_run0_eq : (box27785_9_gram25_left.bind (run row27785Orientation.signs 11 0x706276b1617575a471a454a3b193a143914354317620)) = box27785_9_gram26_run0 := by decide +kernel

private theorem box27785_9_gram26_run : box27785_9_gram25_left.bind (run row27785Orientation.signs 11 0x706276b1617575a471a454a3b193a143914354317620) = box27785_9_gram26_run0 :=
  box27785_9_gram26_run0_eq

def box27785_9_gram26 : Tree 12 := .close 11 0x706276b1617575a471a454a3b193a143914354317620
private theorem box27785_9_gram26_checked : box27785_9_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram26_run (by decide +kernel)

private def box27785_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram25_right.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b571b5415341b490b2703270a3b8b7a852b673b470a4b3847384b084ba7454a3b193a2735273b5439143b043a043904380434031b490b270))).map Grid.toRows)
private def box27785_9_gram27_run0 : Option (Grid 12) := box27785_9_gram27_run0Rows.map Grid.ofRows
private theorem box27785_9_gram27_run0_eq : (box27785_9_gram25_right.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b571b5415341b490b2703270a3b8b7a852b673b470a4b3847384b084ba7454a3b193a2735273b5439143b043a043904380434031b490b270)) = box27785_9_gram27_run0 := by decide +kernel

private theorem box27785_9_gram27_run : box27785_9_gram25_right.bind (run row27785Orientation.signs 32 0x52b652a3a273a253b571b5415341b490b2703270a3b8b7a852b673b470a4b3847384b084ba7454a3b193a2735273b5439143b043a043904380434031b490b270) = box27785_9_gram27_run0 :=
  box27785_9_gram27_run0_eq

def box27785_9_gram27 : Tree 12 := .close 32 0x52b652a3a273a253b571b5415341b490b2703270a3b8b7a852b673b470a4b3847384b084ba7454a3b193a2735273b5439143b043a043904380434031b490b270
private theorem box27785_9_gram27_checked : box27785_9_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram27_run (by decide +kernel)

def box27785_9_gram25 : Tree 12 := .split 83 0xa3b8b7a873a8ba7454a3b072b490a3b8b7a8b27660b475a470a4ba7454a3a043b072b49032707620a3b8b7a864b761b7b27660b470a4ba74a043b072b4907620a3b8b7a864b760b470a4ba74a043b072b490a3b8b7a864b7ba74b072b490b7a870a4ba74a043b072b490a3b8b7a8ba74b072b490b7a870a4ba74a043b0726072a3b8b7a870a4ba74a043b490a3b8b7a8ba84ba74b083b490a784b3847384b184a184b0848043 3 4 (96281288155332) box27785_9_gram26 box27785_9_gram27
private theorem box27785_9_gram25_checked : box27785_9_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram25_run box27785_9_gram25_left_eq box27785_9_gram25_right_eq box27785_9_gram26_checked box27785_9_gram27_checked

private def box27785_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram24_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_9_gram28_run0 : Option (Grid 12) := box27785_9_gram28_run0Rows.map Grid.ofRows
private theorem box27785_9_gram28_run0_eq : (box27785_9_gram24_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_9_gram28_run0 := by decide +kernel

private theorem box27785_9_gram28_run : box27785_9_gram24_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_9_gram28_run0 :=
  box27785_9_gram28_run0_eq

private def box27785_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram28_run0 0 0 3 4 (96281288155332) false).map Grid.toRows)
private def box27785_9_gram28_left : Option (Grid 12) := box27785_9_gram28_leftRows.map Grid.ofRows
private theorem box27785_9_gram28_left_eq : splitChild? row27785Orientation.signs box27785_9_gram28_run0 0 0 3 4 (96281288155332) false = box27785_9_gram28_left := by decide +kernel

private def box27785_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram28_run0 0 0 3 4 (96281288155332) true).map Grid.toRows)
private def box27785_9_gram28_right : Option (Grid 12) := box27785_9_gram28_rightRows.map Grid.ofRows
private theorem box27785_9_gram28_right_eq : splitChild? row27785Orientation.signs box27785_9_gram28_run0 0 0 3 4 (96281288155332) true = box27785_9_gram28_right := by decide +kernel

private def box27785_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram28_left.bind (run row27785Orientation.signs 32 0x715252717521752052b675a454a35273b2818271b541b49021808270327075a473a471a470a450a4a3847384a184b084a08454a3b193b08391438143a0439043804354314031))).map Grid.toRows)
private def box27785_9_gram29_run0 : Option (Grid 12) := box27785_9_gram29_run0Rows.map Grid.ofRows
private theorem box27785_9_gram29_run0_eq : (box27785_9_gram28_left.bind (run row27785Orientation.signs 32 0x715252717521752052b675a454a35273b2818271b541b49021808270327075a473a471a470a450a4a3847384a184b084a08454a3b193b08391438143a0439043804354314031)) = box27785_9_gram29_run0 := by decide +kernel

private def box27785_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram29_run0.bind (run row27785Orientation.signs 3 0x715252717521))).map Grid.toRows)
private def box27785_9_gram29_run32 : Option (Grid 12) := box27785_9_gram29_run32Rows.map Grid.ofRows
private theorem box27785_9_gram29_run32_eq : (box27785_9_gram29_run0.bind (run row27785Orientation.signs 3 0x715252717521)) = box27785_9_gram29_run32 := by decide +kernel

private theorem box27785_9_gram29_run : box27785_9_gram28_left.bind (run row27785Orientation.signs 35 0x715252717521752052b675a454a35273b2818271b541b49021808270327075a473a471a470a450a4a3847384a184b084a08454a3b193b08391438143a0439043804354314031) = box27785_9_gram29_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0x715252717521752052b675a454a35273b2818271b541b49021808270327075a473a471a470a450a4a3847384a184b084a08454a3b193b08391438143a0439043804354314031 box27785_9_gram29_run0_eq (box27785_9_gram29_run32_eq)

def box27785_9_gram29 : Tree 12 := .close 35 0x715252717521752052b675a454a35273b2818271b541b49021808270327075a473a471a470a450a4a3847384a184b084a08454a3b193b08391438143a0439043804354314031
private theorem box27785_9_gram29_checked : box27785_9_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram29_run (by decide +kernel)

private def box27785_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram28_right.bind (run row27785Orientation.signs 32 0x706276b1617575a475b661a5762060b471a4a1936072b54164b770a454a3a143a043a3b8b7a8ba84b193b490ba40a940b384b0849143b043a043904380434031))).map Grid.toRows)
private def box27785_9_gram30_run0 : Option (Grid 12) := box27785_9_gram30_run0Rows.map Grid.ofRows
private theorem box27785_9_gram30_run0_eq : (box27785_9_gram28_right.bind (run row27785Orientation.signs 32 0x706276b1617575a475b661a5762060b471a4a1936072b54164b770a454a3a143a043a3b8b7a8ba84b193b490ba40a940b384b0849143b043a043904380434031)) = box27785_9_gram30_run0 := by decide +kernel

private theorem box27785_9_gram30_run : box27785_9_gram28_right.bind (run row27785Orientation.signs 32 0x706276b1617575a475b661a5762060b471a4a1936072b54164b770a454a3a143a043a3b8b7a8ba84b193b490ba40a940b384b0849143b043a043904380434031) = box27785_9_gram30_run0 :=
  box27785_9_gram30_run0_eq

def box27785_9_gram30 : Tree 12 := .close 32 0x706276b1617575a475b661a5762060b471a4a1936072b54164b770a454a3a143a043a3b8b7a8ba84b193b490ba40a940b384b0849143b043a043904380434031
private theorem box27785_9_gram30_checked : box27785_9_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram30_run (by decide +kernel)

def box27785_9_gram28 : Tree 12 := .split 1 0xa784 3 4 (96281288155332) box27785_9_gram29 box27785_9_gram30
private theorem box27785_9_gram28_checked : box27785_9_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram28_run box27785_9_gram28_left_eq box27785_9_gram28_right_eq box27785_9_gram29_checked box27785_9_gram30_checked

def box27785_9_gram24 : Tree 12 := .split 10 0xa051b0435043a18454a3b493a193914354314031 4 8 (-97572272039348) box27785_9_gram25 box27785_9_gram28
private theorem box27785_9_gram24_checked : box27785_9_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram24_run box27785_9_gram24_left_eq box27785_9_gram24_right_eq box27785_9_gram25_checked box27785_9_gram28_checked

private def box27785_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram23_right.bind (run row27785Orientation.signs 13 0xa193a3b8ba84b490b083ba73b38473849143b043904380434031))).map Grid.toRows)
private def box27785_9_gram31_run0 : Option (Grid 12) := box27785_9_gram31_run0Rows.map Grid.ofRows
private theorem box27785_9_gram31_run0_eq : (box27785_9_gram23_right.bind (run row27785Orientation.signs 13 0xa193a3b8ba84b490b083ba73b38473849143b043904380434031)) = box27785_9_gram31_run0 := by decide +kernel

private theorem box27785_9_gram31_run : box27785_9_gram23_right.bind (run row27785Orientation.signs 13 0xa193a3b8ba84b490b083ba73b38473849143b043904380434031) = box27785_9_gram31_run0 :=
  box27785_9_gram31_run0_eq

private def box27785_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram31_run0 0 0 4 8 (-97572272039348) false).map Grid.toRows)
private def box27785_9_gram31_left : Option (Grid 12) := box27785_9_gram31_leftRows.map Grid.ofRows
private theorem box27785_9_gram31_left_eq : splitChild? row27785Orientation.signs box27785_9_gram31_run0 0 0 4 8 (-97572272039348) false = box27785_9_gram31_left := by decide +kernel

private def box27785_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram31_run0 0 0 4 8 (-97572272039348) true).map Grid.toRows)
private def box27785_9_gram31_right : Option (Grid 12) := box27785_9_gram31_rightRows.map Grid.ofRows
private theorem box27785_9_gram31_right_eq : splitChild? row27785Orientation.signs box27785_9_gram31_run0 0 0 4 8 (-97572272039348) true = box27785_9_gram31_right := by decide +kernel

private def box27785_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram31_left.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_9_gram32_run0 : Option (Grid 12) := box27785_9_gram32_run0Rows.map Grid.ofRows
private theorem box27785_9_gram32_run0_eq : (box27785_9_gram31_left.bind (run row27785Orientation.signs 1 0xb384)) = box27785_9_gram32_run0 := by decide +kernel

private theorem box27785_9_gram32_run : box27785_9_gram31_left.bind (run row27785Orientation.signs 1 0xb384) = box27785_9_gram32_run0 :=
  box27785_9_gram32_run0_eq

def box27785_9_gram32 : Tree 12 := .close 1 0xb384
private theorem box27785_9_gram32_checked : box27785_9_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram32_run (by decide +kernel)

private def box27785_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram31_right.bind (run row27785Orientation.signs 18 0xa27332a0a27332a0a27332a064b7a084a273a043a041a3b8b7a8a287ba84a7847384a184))).map Grid.toRows)
private def box27785_9_gram33_run0 : Option (Grid 12) := box27785_9_gram33_run0Rows.map Grid.ofRows
private theorem box27785_9_gram33_run0_eq : (box27785_9_gram31_right.bind (run row27785Orientation.signs 18 0xa27332a0a27332a0a27332a064b7a084a273a043a041a3b8b7a8a287ba84a7847384a184)) = box27785_9_gram33_run0 := by decide +kernel

private theorem box27785_9_gram33_run : box27785_9_gram31_right.bind (run row27785Orientation.signs 18 0xa27332a0a27332a0a27332a064b7a084a273a043a041a3b8b7a8a287ba84a7847384a184) = box27785_9_gram33_run0 :=
  box27785_9_gram33_run0_eq

private def box27785_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram33_run0 0 0 3 4 (115778680049725) false).map Grid.toRows)
private def box27785_9_gram33_left : Option (Grid 12) := box27785_9_gram33_leftRows.map Grid.ofRows
private theorem box27785_9_gram33_left_eq : splitChild? row27785Orientation.signs box27785_9_gram33_run0 0 0 3 4 (115778680049725) false = box27785_9_gram33_left := by decide +kernel

private def box27785_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram33_run0 0 0 3 4 (115778680049725) true).map Grid.toRows)
private def box27785_9_gram33_right : Option (Grid 12) := box27785_9_gram33_rightRows.map Grid.ofRows
private theorem box27785_9_gram33_right_eq : splitChild? row27785Orientation.signs box27785_9_gram33_run0 0 0 3 4 (115778680049725) true = box27785_9_gram33_right := by decide +kernel

private def box27785_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram33_left.bind (run row27785Orientation.signs 32 0x40b664a5a65360727062a632a651765132a064b763b761b775b661a5637571a470a475a354a3a193a273a043b57132a0a6207620a3b8b7a873b463b470b460b471a475a3a2736072b54132a0b490ba40a940634073b460b475a470a4738454a3b193b083a2739143b043a043904380435431403132a0))).map Grid.toRows)
private def box27785_9_gram34_run0 : Option (Grid 12) := box27785_9_gram34_run0Rows.map Grid.ofRows
private theorem box27785_9_gram34_run0_eq : (box27785_9_gram33_left.bind (run row27785Orientation.signs 32 0x40b664a5a65360727062a632a651765132a064b763b761b775b661a5637571a470a475a354a3a193a273a043b57132a0a6207620a3b8b7a873b463b470b460b471a475a3a2736072b54132a0b490ba40a940634073b460b475a470a4738454a3b193b083a2739143b043a043904380435431403132a0)) = box27785_9_gram34_run0 := by decide +kernel

private def box27785_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram34_run0.bind (run row27785Orientation.signs 27 0x40b664a5a65360727062a632a651765132a064b763b761b775b661a5637571a470a475a354a3a193a273a043b57132a0a6207620a3b8))).map Grid.toRows)
private def box27785_9_gram34_run32 : Option (Grid 12) := box27785_9_gram34_run32Rows.map Grid.ofRows
private theorem box27785_9_gram34_run32_eq : (box27785_9_gram34_run0.bind (run row27785Orientation.signs 27 0x40b664a5a65360727062a632a651765132a064b763b761b775b661a5637571a470a475a354a3a193a273a043b57132a0a6207620a3b8)) = box27785_9_gram34_run32 := by decide +kernel

private theorem box27785_9_gram34_run : box27785_9_gram33_left.bind (run row27785Orientation.signs 59 0x40b664a5a65360727062a632a651765132a064b763b761b775b661a5637571a470a475a354a3a193a273a043b57132a0a6207620a3b8b7a873b463b470b460b471a475a3a2736072b54132a0b490ba40a940634073b460b475a470a4738454a3b193b083a2739143b043a043904380435431403132a0) = box27785_9_gram34_run32 :=
  run_from_eq row27785Orientation.signs 32 27 0x40b664a5a65360727062a632a651765132a064b763b761b775b661a5637571a470a475a354a3a193a273a043b57132a0a6207620a3b8b7a873b463b470b460b471a475a3a2736072b54132a0b490ba40a940634073b460b475a470a4738454a3b193b083a2739143b043a043904380435431403132a0 box27785_9_gram34_run0_eq (box27785_9_gram34_run32_eq)

def box27785_9_gram34 : Tree 12 := .close 59 0x40b664a5a65360727062a632a651765132a064b763b761b775b661a5637571a470a475a354a3a193a273a043b57132a0a6207620a3b8b7a873b463b470b460b471a475a3a2736072b54132a0b490ba40a940634073b460b475a470a4738454a3b193b083a2739143b043a043904380435431403132a0
private theorem box27785_9_gram34_checked : box27785_9_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram34_run (by decide +kernel)

private def box27785_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram33_right.bind (run row27785Orientation.signs 2 0x43b9b384))).map Grid.toRows)
private def box27785_9_gram35_run0 : Option (Grid 12) := box27785_9_gram35_run0Rows.map Grid.ofRows
private theorem box27785_9_gram35_run0_eq : (box27785_9_gram33_right.bind (run row27785Orientation.signs 2 0x43b9b384)) = box27785_9_gram35_run0 := by decide +kernel

private theorem box27785_9_gram35_run : box27785_9_gram33_right.bind (run row27785Orientation.signs 2 0x43b9b384) = box27785_9_gram35_run0 :=
  box27785_9_gram35_run0_eq

def box27785_9_gram35 : Tree 12 := .close 2 0x43b9b384
private theorem box27785_9_gram35_checked : box27785_9_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram35_run (by decide +kernel)

def box27785_9_gram33 : Tree 12 := .split 18 0xa27332a0a27332a0a27332a064b7a084a273a043a041a3b8b7a8a287ba84a7847384a184 3 4 (115778680049725) box27785_9_gram34 box27785_9_gram35
private theorem box27785_9_gram33_checked : box27785_9_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram33_run box27785_9_gram33_left_eq box27785_9_gram33_right_eq box27785_9_gram34_checked box27785_9_gram35_checked

def box27785_9_gram31 : Tree 12 := .split 13 0xa193a3b8ba84b490b083ba73b38473849143b043904380434031 4 8 (-97572272039348) box27785_9_gram32 box27785_9_gram33
private theorem box27785_9_gram31_checked : box27785_9_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram31_run box27785_9_gram31_left_eq box27785_9_gram31_right_eq box27785_9_gram32_checked box27785_9_gram33_checked

def box27785_9_gram23 : Tree 12 := .split 3 0xb384b083b481 3 4 (106029984102529) box27785_9_gram24 box27785_9_gram31
theorem box27785_9_gram23_checked : box27785_9_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram23_run box27785_9_gram23_left_eq box27785_9_gram23_right_eq box27785_9_gram24_checked box27785_9_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
