module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram93_right.bind (run row30328Orientation.signs 5 0x605265b775a665a771b5))).map Grid.toRows)
private def box30328_11_gram259_run0 : Option (Grid 12) := box30328_11_gram259_run0Rows.map Grid.ofRows
private theorem box30328_11_gram259_run0_eq : (box30328_11_gram93_right.bind (run row30328Orientation.signs 5 0x605265b775a665a771b5)) = box30328_11_gram259_run0 := by decide +kernel

private theorem box30328_11_gram259_run : box30328_11_gram93_right.bind (run row30328Orientation.signs 5 0x605265b775a665a771b5) = box30328_11_gram259_run0 :=
  box30328_11_gram259_run0_eq

private def box30328_11_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram259_run0 0 0 0 5 (159384271114961) false).map Grid.toRows)
private def box30328_11_gram259_left : Option (Grid 12) := box30328_11_gram259_leftRows.map Grid.ofRows
private theorem box30328_11_gram259_left_eq : splitChild? row30328Orientation.signs box30328_11_gram259_run0 0 0 0 5 (159384271114961) false = box30328_11_gram259_left := by decide +kernel

private def box30328_11_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram259_run0 0 0 0 5 (159384271114961) true).map Grid.toRows)
private def box30328_11_gram259_right : Option (Grid 12) := box30328_11_gram259_rightRows.map Grid.ofRows
private theorem box30328_11_gram259_right_eq : splitChild? row30328Orientation.signs box30328_11_gram259_run0 0 0 0 5 (159384271114961) true = box30328_11_gram259_right := by decide +kernel

private def box30328_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram259_left.bind (run row30328Orientation.signs 24 0x65b06570b0a770a6a6b5b0a5ba75b0526052a05165707560a120a076a6b5ba7570656052a05165707560605265702150))).map Grid.toRows)
private def box30328_11_gram260_run0 : Option (Grid 12) := box30328_11_gram260_run0Rows.map Grid.ofRows
private theorem box30328_11_gram260_run0_eq : (box30328_11_gram259_left.bind (run row30328Orientation.signs 24 0x65b06570b0a770a6a6b5b0a5ba75b0526052a05165707560a120a076a6b5ba7570656052a05165707560605265702150)) = box30328_11_gram260_run0 := by decide +kernel

private theorem box30328_11_gram260_run : box30328_11_gram259_left.bind (run row30328Orientation.signs 24 0x65b06570b0a770a6a6b5b0a5ba75b0526052a05165707560a120a076a6b5ba7570656052a05165707560605265702150) = box30328_11_gram260_run0 :=
  box30328_11_gram260_run0_eq

def box30328_11_gram260 : Tree 12 := .close 24 0x65b06570b0a770a6a6b5b0a5ba75b0526052a05165707560a120a076a6b5ba7570656052a05165707560605265702150
private theorem box30328_11_gram260_checked : box30328_11_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram259_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram260_run (by decide +kernel)

private def box30328_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram259_right.bind (run row30328Orientation.signs 4 0x6120a05260522150))).map Grid.toRows)
private def box30328_11_gram261_run0 : Option (Grid 12) := box30328_11_gram261_run0Rows.map Grid.ofRows
private theorem box30328_11_gram261_run0_eq : (box30328_11_gram259_right.bind (run row30328Orientation.signs 4 0x6120a05260522150)) = box30328_11_gram261_run0 := by decide +kernel

private theorem box30328_11_gram261_run : box30328_11_gram259_right.bind (run row30328Orientation.signs 4 0x6120a05260522150) = box30328_11_gram261_run0 :=
  box30328_11_gram261_run0_eq

private def box30328_11_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram261_run0 0 0 0 7 (66143816184664) false).map Grid.toRows)
private def box30328_11_gram261_left : Option (Grid 12) := box30328_11_gram261_leftRows.map Grid.ofRows
private theorem box30328_11_gram261_left_eq : splitChild? row30328Orientation.signs box30328_11_gram261_run0 0 0 0 7 (66143816184664) false = box30328_11_gram261_left := by decide +kernel

private def box30328_11_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram261_run0 0 0 0 7 (66143816184664) true).map Grid.toRows)
private def box30328_11_gram261_right : Option (Grid 12) := box30328_11_gram261_rightRows.map Grid.ofRows
private theorem box30328_11_gram261_right_eq : splitChild? row30328Orientation.signs box30328_11_gram261_run0 0 0 0 7 (66143816184664) true = box30328_11_gram261_right := by decide +kernel

private def box30328_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram261_left.bind (run row30328Orientation.signs 32 0x2075726570656572507275625062765272a065707520a0765076a6b5ba757265657275626052a05172a0657072b5a165a0516170652071a5a165605265706170652075a6b2a6a076a6b571a5ba75a165605265706170652075a671a5a165605265706170652075a671a5a165605265706170652075a660526570652075a6605265707130))).map Grid.toRows)
private def box30328_11_gram262_run0 : Option (Grid 12) := box30328_11_gram262_run0Rows.map Grid.ofRows
private theorem box30328_11_gram262_run0_eq : (box30328_11_gram261_left.bind (run row30328Orientation.signs 32 0x2075726570656572507275625062765272a065707520a0765076a6b5ba757265657275626052a05172a0657072b5a165a0516170652071a5a165605265706170652075a6b2a6a076a6b571a5ba75a165605265706170652075a671a5a165605265706170652075a671a5a165605265706170652075a660526570652075a6605265707130)) = box30328_11_gram262_run0 := by decide +kernel

private def box30328_11_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram262_run0.bind (run row30328Orientation.signs 32 0x2075726570656572507275625062765272a065707520a0765076a6b5ba757265657275626052a05172a0657072b5a165a0516170652071a5a165605265706170652075a6))).map Grid.toRows)
private def box30328_11_gram262_run32 : Option (Grid 12) := box30328_11_gram262_run32Rows.map Grid.ofRows
private theorem box30328_11_gram262_run32_eq : (box30328_11_gram262_run0.bind (run row30328Orientation.signs 32 0x2075726570656572507275625062765272a065707520a0765076a6b5ba757265657275626052a05172a0657072b5a165a0516170652071a5a165605265706170652075a6)) = box30328_11_gram262_run32 := by decide +kernel

private def box30328_11_gram262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram262_run32.bind (run row30328Orientation.signs 2 0x20757265))).map Grid.toRows)
private def box30328_11_gram262_run64 : Option (Grid 12) := box30328_11_gram262_run64Rows.map Grid.ofRows
private theorem box30328_11_gram262_run64_eq : (box30328_11_gram262_run32.bind (run row30328Orientation.signs 2 0x20757265)) = box30328_11_gram262_run64 := by decide +kernel

private theorem box30328_11_gram262_run : box30328_11_gram261_left.bind (run row30328Orientation.signs 66 0x2075726570656572507275625062765272a065707520a0765076a6b5ba757265657275626052a05172a0657072b5a165a0516170652071a5a165605265706170652075a6b2a6a076a6b571a5ba75a165605265706170652075a671a5a165605265706170652075a671a5a165605265706170652075a660526570652075a6605265707130) = box30328_11_gram262_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x2075726570656572507275625062765272a065707520a0765076a6b5ba757265657275626052a05172a0657072b5a165a0516170652071a5a165605265706170652075a6b2a6a076a6b571a5ba75a165605265706170652075a671a5a165605265706170652075a671a5a165605265706170652075a660526570652075a6605265707130 box30328_11_gram262_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x2075726570656572507275625062765272a065707520a0765076a6b5ba757265657275626052a05172a0657072b5a165a0516170652071a5a165605265706170652075a6 box30328_11_gram262_run32_eq (box30328_11_gram262_run64_eq))

def box30328_11_gram262 : Tree 12 := .close 66 0x2075726570656572507275625062765272a065707520a0765076a6b5ba757265657275626052a05172a0657072b5a165a0516170652071a5a165605265706170652075a6b2a6a076a6b571a5ba75a165605265706170652075a671a5a165605265706170652075a671a5a165605265706170652075a660526570652075a6605265707130
private theorem box30328_11_gram262_checked : box30328_11_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram261_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram262_run (by decide +kernel)

private def box30328_11_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram261_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_11_gram263_run0 : Option (Grid 12) := box30328_11_gram263_run0Rows.map Grid.ofRows
private theorem box30328_11_gram263_run0_eq : (box30328_11_gram261_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_11_gram263_run0 := by decide +kernel

private theorem box30328_11_gram263_run : box30328_11_gram261_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_11_gram263_run0 :=
  box30328_11_gram263_run0_eq

private def box30328_11_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram263_run0 0 0 5 7 (-76888298426220) false).map Grid.toRows)
private def box30328_11_gram263_left : Option (Grid 12) := box30328_11_gram263_leftRows.map Grid.ofRows
private theorem box30328_11_gram263_left_eq : splitChild? row30328Orientation.signs box30328_11_gram263_run0 0 0 5 7 (-76888298426220) false = box30328_11_gram263_left := by decide +kernel

private def box30328_11_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram263_run0 0 0 5 7 (-76888298426220) true).map Grid.toRows)
private def box30328_11_gram263_right : Option (Grid 12) := box30328_11_gram263_rightRows.map Grid.ofRows
private theorem box30328_11_gram263_right_eq : splitChild? row30328Orientation.signs box30328_11_gram263_run0 0 0 5 7 (-76888298426220) true = box30328_11_gram263_right := by decide +kernel

private def box30328_11_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram263_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75))).map Grid.toRows)
private def box30328_11_gram264_run0 : Option (Grid 12) := box30328_11_gram264_run0Rows.map Grid.ofRows
private theorem box30328_11_gram264_run0_eq : (box30328_11_gram263_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75)) = box30328_11_gram264_run0 := by decide +kernel

private theorem box30328_11_gram264_run : box30328_11_gram263_left.bind (run row30328Orientation.signs 6 0x72b5b2a6a6b765b787b5ba75) = box30328_11_gram264_run0 :=
  box30328_11_gram264_run0_eq

private def box30328_11_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram264_run0 0 0 0 5 (182694384847535) false).map Grid.toRows)
private def box30328_11_gram264_left : Option (Grid 12) := box30328_11_gram264_leftRows.map Grid.ofRows
private theorem box30328_11_gram264_left_eq : splitChild? row30328Orientation.signs box30328_11_gram264_run0 0 0 0 5 (182694384847535) false = box30328_11_gram264_left := by decide +kernel

private def box30328_11_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram264_run0 0 0 0 5 (182694384847535) true).map Grid.toRows)
private def box30328_11_gram264_right : Option (Grid 12) := box30328_11_gram264_rightRows.map Grid.ofRows
private theorem box30328_11_gram264_right_eq : splitChild? row30328Orientation.signs box30328_11_gram264_run0 0 0 0 5 (182694384847535) true = box30328_11_gram264_right := by decide +kernel

private def box30328_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram264_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_11_gram265_run0 : Option (Grid 12) := box30328_11_gram265_run0Rows.map Grid.ofRows
private theorem box30328_11_gram265_run0_eq : (box30328_11_gram264_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_11_gram265_run0 := by decide +kernel

private theorem box30328_11_gram265_run : box30328_11_gram264_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_11_gram265_run0 :=
  box30328_11_gram265_run0_eq

private def box30328_11_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram265_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram265_left : Option (Grid 12) := box30328_11_gram265_leftRows.map Grid.ofRows
private theorem box30328_11_gram265_left_eq : splitChild? row30328Orientation.signs box30328_11_gram265_run0 0 0 0 7 (89453929917238) false = box30328_11_gram265_left := by decide +kernel

private def box30328_11_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram265_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram265_right : Option (Grid 12) := box30328_11_gram265_rightRows.map Grid.ofRows
private theorem box30328_11_gram265_right_eq : splitChild? row30328Orientation.signs box30328_11_gram265_run0 0 0 0 7 (89453929917238) true = box30328_11_gram265_right := by decide +kernel

private def box30328_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram265_left.bind (run row30328Orientation.signs 10 0xa075a051756076506520a120a076a6b560526570))).map Grid.toRows)
private def box30328_11_gram266_run0 : Option (Grid 12) := box30328_11_gram266_run0Rows.map Grid.ofRows
private theorem box30328_11_gram266_run0_eq : (box30328_11_gram265_left.bind (run row30328Orientation.signs 10 0xa075a051756076506520a120a076a6b560526570)) = box30328_11_gram266_run0 := by decide +kernel

private theorem box30328_11_gram266_run : box30328_11_gram265_left.bind (run row30328Orientation.signs 10 0xa075a051756076506520a120a076a6b560526570) = box30328_11_gram266_run0 :=
  box30328_11_gram266_run0_eq

def box30328_11_gram266 : Tree 12 := .close 10 0xa075a051756076506520a120a076a6b560526570
private theorem box30328_11_gram266_checked : box30328_11_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram265_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram266_run (by decide +kernel)

private def box30328_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram265_right.bind (run row30328Orientation.signs 24 0x80528230327082b6728586708730805282b686708730805282b68670873080528230327082b672a08670b0a7a0738073))).map Grid.toRows)
private def box30328_11_gram267_run0 : Option (Grid 12) := box30328_11_gram267_run0Rows.map Grid.ofRows
private theorem box30328_11_gram267_run0_eq : (box30328_11_gram265_right.bind (run row30328Orientation.signs 24 0x80528230327082b6728586708730805282b686708730805282b68670873080528230327082b672a08670b0a7a0738073)) = box30328_11_gram267_run0 := by decide +kernel

private theorem box30328_11_gram267_run : box30328_11_gram265_right.bind (run row30328Orientation.signs 24 0x80528230327082b6728586708730805282b686708730805282b68670873080528230327082b672a08670b0a7a0738073) = box30328_11_gram267_run0 :=
  box30328_11_gram267_run0_eq

private def box30328_11_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram267_run0 0 0 5 7 (-97145559346444) false).map Grid.toRows)
private def box30328_11_gram267_left : Option (Grid 12) := box30328_11_gram267_leftRows.map Grid.ofRows
private theorem box30328_11_gram267_left_eq : splitChild? row30328Orientation.signs box30328_11_gram267_run0 0 0 5 7 (-97145559346444) false = box30328_11_gram267_left := by decide +kernel

private def box30328_11_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram267_run0 0 0 5 7 (-97145559346444) true).map Grid.toRows)
private def box30328_11_gram267_right : Option (Grid 12) := box30328_11_gram267_rightRows.map Grid.ofRows
private theorem box30328_11_gram267_right_eq : splitChild? row30328Orientation.signs box30328_11_gram267_run0 0 0 5 7 (-97145559346444) true = box30328_11_gram267_right := by decide +kernel

private def box30328_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram267_left.bind (run row30328Orientation.signs 22 0x763063b8b3878670873080738052605282a0a8b765b7b3a782b6b2a6a076a8b587b5a6b5a2b5ba7586708730))).map Grid.toRows)
private def box30328_11_gram268_run0 : Option (Grid 12) := box30328_11_gram268_run0Rows.map Grid.ofRows
private theorem box30328_11_gram268_run0_eq : (box30328_11_gram267_left.bind (run row30328Orientation.signs 22 0x763063b8b3878670873080738052605282a0a8b765b7b3a782b6b2a6a076a8b587b5a6b5a2b5ba7586708730)) = box30328_11_gram268_run0 := by decide +kernel

private theorem box30328_11_gram268_run : box30328_11_gram267_left.bind (run row30328Orientation.signs 22 0x763063b8b3878670873080738052605282a0a8b765b7b3a782b6b2a6a076a8b587b5a6b5a2b5ba7586708730) = box30328_11_gram268_run0 :=
  box30328_11_gram268_run0_eq

def box30328_11_gram268 : Tree 12 := .close 22 0x763063b8b3878670873080738052605282a0a8b765b7b3a782b6b2a6a076a8b587b5a6b5a2b5ba7586708730
private theorem box30328_11_gram268_checked : box30328_11_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram267_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram268_run (by decide +kernel)

private def box30328_11_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram267_right.bind (run row30328Orientation.signs 16 0x8730872082b680b6b2a6a6b5ba7586758765b2657265b0656572605265708730))).map Grid.toRows)
private def box30328_11_gram269_run0 : Option (Grid 12) := box30328_11_gram269_run0Rows.map Grid.ofRows
private theorem box30328_11_gram269_run0_eq : (box30328_11_gram267_right.bind (run row30328Orientation.signs 16 0x8730872082b680b6b2a6a6b5ba7586758765b2657265b0656572605265708730)) = box30328_11_gram269_run0 := by decide +kernel

private theorem box30328_11_gram269_run : box30328_11_gram267_right.bind (run row30328Orientation.signs 16 0x8730872082b680b6b2a6a6b5ba7586758765b2657265b0656572605265708730) = box30328_11_gram269_run0 :=
  box30328_11_gram269_run0_eq

def box30328_11_gram269 : Tree 12 := .close 16 0x8730872082b680b6b2a6a6b5ba7586758765b2657265b0656572605265708730
private theorem box30328_11_gram269_checked : box30328_11_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram267_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram269_run (by decide +kernel)

def box30328_11_gram267 : Tree 12 := .split 24 0x80528230327082b6728586708730805282b686708730805282b68670873080528230327082b672a08670b0a7a0738073 5 7 (-97145559346444) box30328_11_gram268 box30328_11_gram269
private theorem box30328_11_gram267_checked : box30328_11_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram265_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram267_run box30328_11_gram267_left_eq box30328_11_gram267_right_eq box30328_11_gram268_checked box30328_11_gram269_checked

def box30328_11_gram265 : Tree 12 := .split 3 0xb05260522150 0 7 (89453929917238) box30328_11_gram266 box30328_11_gram267
private theorem box30328_11_gram265_checked : box30328_11_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram264_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram265_run box30328_11_gram265_left_eq box30328_11_gram265_right_eq box30328_11_gram266_checked box30328_11_gram267_checked

private def box30328_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram264_right.bind (run row30328Orientation.signs 5 0xa152a052605221506520))).map Grid.toRows)
private def box30328_11_gram270_run0 : Option (Grid 12) := box30328_11_gram270_run0Rows.map Grid.ofRows
private theorem box30328_11_gram270_run0_eq : (box30328_11_gram264_right.bind (run row30328Orientation.signs 5 0xa152a052605221506520)) = box30328_11_gram270_run0 := by decide +kernel

private theorem box30328_11_gram270_run : box30328_11_gram264_right.bind (run row30328Orientation.signs 5 0xa152a052605221506520) = box30328_11_gram270_run0 :=
  box30328_11_gram270_run0_eq

private def box30328_11_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram270_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram270_left : Option (Grid 12) := box30328_11_gram270_leftRows.map Grid.ofRows
private theorem box30328_11_gram270_left_eq : splitChild? row30328Orientation.signs box30328_11_gram270_run0 0 0 0 7 (89453929917238) false = box30328_11_gram270_left := by decide +kernel

private def box30328_11_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram270_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram270_right : Option (Grid 12) := box30328_11_gram270_rightRows.map Grid.ofRows
private theorem box30328_11_gram270_right_eq : splitChild? row30328Orientation.signs box30328_11_gram270_run0 0 0 0 7 (89453929917238) true = box30328_11_gram270_right := by decide +kernel

private def box30328_11_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram270_left.bind (run row30328Orientation.signs 3 0x652060526520))).map Grid.toRows)
private def box30328_11_gram271_run0 : Option (Grid 12) := box30328_11_gram271_run0Rows.map Grid.ofRows
private theorem box30328_11_gram271_run0_eq : (box30328_11_gram270_left.bind (run row30328Orientation.signs 3 0x652060526520)) = box30328_11_gram271_run0 := by decide +kernel

private theorem box30328_11_gram271_run : box30328_11_gram270_left.bind (run row30328Orientation.signs 3 0x652060526520) = box30328_11_gram271_run0 :=
  box30328_11_gram271_run0_eq

private def box30328_11_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram271_run0 0 0 5 7 (-97145559346444) false).map Grid.toRows)
private def box30328_11_gram271_left : Option (Grid 12) := box30328_11_gram271_leftRows.map Grid.ofRows
private theorem box30328_11_gram271_left_eq : splitChild? row30328Orientation.signs box30328_11_gram271_run0 0 0 5 7 (-97145559346444) false = box30328_11_gram271_left := by decide +kernel

private def box30328_11_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram271_run0 0 0 5 7 (-97145559346444) true).map Grid.toRows)
private def box30328_11_gram271_right : Option (Grid 12) := box30328_11_gram271_rightRows.map Grid.ofRows
private theorem box30328_11_gram271_right_eq : splitChild? row30328Orientation.signs box30328_11_gram271_run0 0 0 5 7 (-97145559346444) true = box30328_11_gram271_right := by decide +kernel

private def box30328_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram271_left.bind (run row30328Orientation.signs 18 0x87656052713065203120b1a5a152605232706520a2b5b2a6605272a0a6b765b7b3a7ba75))).map Grid.toRows)
private def box30328_11_gram272_run0 : Option (Grid 12) := box30328_11_gram272_run0Rows.map Grid.ofRows
private theorem box30328_11_gram272_run0_eq : (box30328_11_gram271_left.bind (run row30328Orientation.signs 18 0x87656052713065203120b1a5a152605232706520a2b5b2a6605272a0a6b765b7b3a7ba75)) = box30328_11_gram272_run0 := by decide +kernel

private theorem box30328_11_gram272_run : box30328_11_gram271_left.bind (run row30328Orientation.signs 18 0x87656052713065203120b1a5a152605232706520a2b5b2a6605272a0a6b765b7b3a7ba75) = box30328_11_gram272_run0 :=
  box30328_11_gram272_run0_eq

private def box30328_11_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram272_run0 0 0 0 5 (194349441713822) false).map Grid.toRows)
private def box30328_11_gram272_left : Option (Grid 12) := box30328_11_gram272_leftRows.map Grid.ofRows
private theorem box30328_11_gram272_left_eq : splitChild? row30328Orientation.signs box30328_11_gram272_run0 0 0 0 5 (194349441713822) false = box30328_11_gram272_left := by decide +kernel

private def box30328_11_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram272_run0 0 0 0 5 (194349441713822) true).map Grid.toRows)
private def box30328_11_gram272_right : Option (Grid 12) := box30328_11_gram272_rightRows.map Grid.ofRows
private theorem box30328_11_gram272_right_eq : splitChild? row30328Orientation.signs box30328_11_gram272_run0 0 0 0 5 (194349441713822) true = box30328_11_gram272_right := by decide +kernel

private def box30328_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram272_left.bind (run row30328Orientation.signs 8 0x21707250715072b571a5a152b2512150))).map Grid.toRows)
private def box30328_11_gram273_run0 : Option (Grid 12) := box30328_11_gram273_run0Rows.map Grid.ofRows
private theorem box30328_11_gram273_run0_eq : (box30328_11_gram272_left.bind (run row30328Orientation.signs 8 0x21707250715072b571a5a152b2512150)) = box30328_11_gram273_run0 := by decide +kernel

private theorem box30328_11_gram273_run : box30328_11_gram272_left.bind (run row30328Orientation.signs 8 0x21707250715072b571a5a152b2512150) = box30328_11_gram273_run0 :=
  box30328_11_gram273_run0_eq

def box30328_11_gram273 : Tree 12 := .close 8 0x21707250715072b571a5a152b2512150
private theorem box30328_11_gram273_checked : box30328_11_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram272_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram273_run (by decide +kernel)

private def box30328_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram272_right.bind (run row30328Orientation.signs 32 0x806380a2a082a8726072a05182a07680a280a87086706370a86087608730763063b882b6a175807360728052a05182a08670876087307130b310a8b782b672b58675a1758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520))).map Grid.toRows)
private def box30328_11_gram274_run0 : Option (Grid 12) := box30328_11_gram274_run0Rows.map Grid.ofRows
private theorem box30328_11_gram274_run0_eq : (box30328_11_gram272_right.bind (run row30328Orientation.signs 32 0x806380a2a082a8726072a05182a07680a280a87086706370a86087608730763063b882b6a175807360728052a05182a08670876087307130b310a8b782b672b58675a1758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520)) = box30328_11_gram274_run0 := by decide +kernel

private def box30328_11_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram274_run0.bind (run row30328Orientation.signs 32 0x806380a2a082a8726072a05182a07680a280a87086706370a86087608730763063b882b6a175807360728052a05182a08670876087307130b310a8b782b672b58675))).map Grid.toRows)
private def box30328_11_gram274_run32 : Option (Grid 12) := box30328_11_gram274_run32Rows.map Grid.ofRows
private theorem box30328_11_gram274_run32_eq : (box30328_11_gram274_run0.bind (run row30328Orientation.signs 32 0x806380a2a082a8726072a05182a07680a280a87086706370a86087608730763063b882b6a175807360728052a05182a08670876087307130b310a8b782b672b58675)) = box30328_11_gram274_run32 := by decide +kernel

private def box30328_11_gram274_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram274_run32.bind (run row30328Orientation.signs 1 0x8063))).map Grid.toRows)
private def box30328_11_gram274_run64 : Option (Grid 12) := box30328_11_gram274_run64Rows.map Grid.ofRows
private theorem box30328_11_gram274_run64_eq : (box30328_11_gram274_run32.bind (run row30328Orientation.signs 1 0x8063)) = box30328_11_gram274_run64 := by decide +kernel

private theorem box30328_11_gram274_run : box30328_11_gram272_right.bind (run row30328Orientation.signs 65 0x806380a2a082a8726072a05182a07680a280a87086706370a86087608730763063b882b6a175807360728052a05182a08670876087307130b310a8b782b672b58675a1758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520) = box30328_11_gram274_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x806380a2a082a8726072a05182a07680a280a87086706370a86087608730763063b882b6a175807360728052a05182a08670876087307130b310a8b782b672b58675a1758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520 box30328_11_gram274_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x806380a2a082a8726072a05182a07680a280a87086706370a86087608730763063b882b6a175807360728052a05182a08670876087307130b310a8b782b672b58675 box30328_11_gram274_run32_eq (box30328_11_gram274_run64_eq))

def box30328_11_gram274 : Tree 12 := .close 65 0x806380a2a082a8726072a05182a07680a280a87086706370a86087608730763063b882b6a175807360728052a05182a08670876087307130b310a8b782b672b58675a1758765807380a2657263723172a0726072b052b251b051a05182a03270823071207210a8b782b6a2b572b5b1a571a5867587658073a152a052b25121506520
private theorem box30328_11_gram274_checked : box30328_11_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram272_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram274_run (by decide +kernel)

def box30328_11_gram272 : Tree 12 := .split 18 0x87656052713065203120b1a5a152605232706520a2b5b2a6605272a0a6b765b7b3a7ba75 0 5 (194349441713822) box30328_11_gram273 box30328_11_gram274
private theorem box30328_11_gram272_checked : box30328_11_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram271_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram272_run box30328_11_gram272_left_eq box30328_11_gram272_right_eq box30328_11_gram273_checked box30328_11_gram274_checked

private def box30328_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram271_right.bind (run row30328Orientation.signs 13 0x10a5a075a165506265706170a076a6b571a5ba75506260526570))).map Grid.toRows)
private def box30328_11_gram275_run0 : Option (Grid 12) := box30328_11_gram275_run0Rows.map Grid.ofRows
private theorem box30328_11_gram275_run0_eq : (box30328_11_gram271_right.bind (run row30328Orientation.signs 13 0x10a5a075a165506265706170a076a6b571a5ba75506260526570)) = box30328_11_gram275_run0 := by decide +kernel

private theorem box30328_11_gram275_run : box30328_11_gram271_right.bind (run row30328Orientation.signs 13 0x10a5a075a165506265706170a076a6b571a5ba75506260526570) = box30328_11_gram275_run0 :=
  box30328_11_gram275_run0_eq

def box30328_11_gram275 : Tree 12 := .close 13 0x10a5a075a165506265706170a076a6b571a5ba75506260526570
private theorem box30328_11_gram275_checked : box30328_11_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram271_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram275_run (by decide +kernel)

def box30328_11_gram271 : Tree 12 := .split 3 0x652060526520 5 7 (-97145559346444) box30328_11_gram272 box30328_11_gram275
private theorem box30328_11_gram271_checked : box30328_11_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram270_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram271_run box30328_11_gram271_left_eq box30328_11_gram271_right_eq box30328_11_gram272_checked box30328_11_gram275_checked

private def box30328_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram270_right.bind (run row30328Orientation.signs 10 0x8670823080733270876572a06520a07360526520))).map Grid.toRows)
private def box30328_11_gram276_run0 : Option (Grid 12) := box30328_11_gram276_run0Rows.map Grid.ofRows
private theorem box30328_11_gram276_run0_eq : (box30328_11_gram270_right.bind (run row30328Orientation.signs 10 0x8670823080733270876572a06520a07360526520)) = box30328_11_gram276_run0 := by decide +kernel

private theorem box30328_11_gram276_run : box30328_11_gram270_right.bind (run row30328Orientation.signs 10 0x8670823080733270876572a06520a07360526520) = box30328_11_gram276_run0 :=
  box30328_11_gram276_run0_eq

private def box30328_11_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram276_run0 0 0 5 7 (-97145559346444) false).map Grid.toRows)
private def box30328_11_gram276_left : Option (Grid 12) := box30328_11_gram276_leftRows.map Grid.ofRows
private theorem box30328_11_gram276_left_eq : splitChild? row30328Orientation.signs box30328_11_gram276_run0 0 0 5 7 (-97145559346444) false = box30328_11_gram276_left := by decide +kernel

private def box30328_11_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram276_run0 0 0 5 7 (-97145559346444) true).map Grid.toRows)
private def box30328_11_gram276_right : Option (Grid 12) := box30328_11_gram276_rightRows.map Grid.ofRows
private theorem box30328_11_gram276_right_eq : splitChild? row30328Orientation.signs box30328_11_gram276_run0 0 0 5 7 (-97145559346444) true = box30328_11_gram276_right := by decide +kernel

private def box30328_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram276_left.bind (run row30328Orientation.signs 32 0x20b6b086b076b2758673b073807360737263706332a063708760763063b8a3b7b2a7b376a2b572b587658073605272a0867063708730652063b8b2a7a2b58765807363728052605282a0a8b765b7b3a782b6b2a6a6b5a2b572b5ba758765))).map Grid.toRows)
private def box30328_11_gram277_run0 : Option (Grid 12) := box30328_11_gram277_run0Rows.map Grid.ofRows
private theorem box30328_11_gram277_run0_eq : (box30328_11_gram276_left.bind (run row30328Orientation.signs 32 0x20b6b086b076b2758673b073807360737263706332a063708760763063b8a3b7b2a7b376a2b572b587658073605272a0867063708730652063b8b2a7a2b58765807363728052605282a0a8b765b7b3a782b6b2a6a6b5a2b572b5ba758765)) = box30328_11_gram277_run0 := by decide +kernel

private def box30328_11_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram277_run0.bind (run row30328Orientation.signs 15 0x20b6b086b076b2758673b073807360737263706332a063708760763063b8))).map Grid.toRows)
private def box30328_11_gram277_run32 : Option (Grid 12) := box30328_11_gram277_run32Rows.map Grid.ofRows
private theorem box30328_11_gram277_run32_eq : (box30328_11_gram277_run0.bind (run row30328Orientation.signs 15 0x20b6b086b076b2758673b073807360737263706332a063708760763063b8)) = box30328_11_gram277_run32 := by decide +kernel

private theorem box30328_11_gram277_run : box30328_11_gram276_left.bind (run row30328Orientation.signs 47 0x20b6b086b076b2758673b073807360737263706332a063708760763063b8a3b7b2a7b376a2b572b587658073605272a0867063708730652063b8b2a7a2b58765807363728052605282a0a8b765b7b3a782b6b2a6a6b5a2b572b5ba758765) = box30328_11_gram277_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x20b6b086b076b2758673b073807360737263706332a063708760763063b8a3b7b2a7b376a2b572b587658073605272a0867063708730652063b8b2a7a2b58765807363728052605282a0a8b765b7b3a782b6b2a6a6b5a2b572b5ba758765 box30328_11_gram277_run0_eq (box30328_11_gram277_run32_eq)

def box30328_11_gram277 : Tree 12 := .close 47 0x20b6b086b076b2758673b073807360737263706332a063708760763063b8a3b7b2a7b376a2b572b587658073605272a0867063708730652063b8b2a7a2b58765807363728052605282a0a8b765b7b3a782b6b2a6a6b5a2b572b5ba758765
private theorem box30328_11_gram277_checked : box30328_11_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram276_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram277_run (by decide +kernel)

private def box30328_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram276_right.bind (run row30328Orientation.signs 14 0x8760873080738052605282a0a8b765b782b6b2a6ba75867587656572))).map Grid.toRows)
private def box30328_11_gram278_run0 : Option (Grid 12) := box30328_11_gram278_run0Rows.map Grid.ofRows
private theorem box30328_11_gram278_run0_eq : (box30328_11_gram276_right.bind (run row30328Orientation.signs 14 0x8760873080738052605282a0a8b765b782b6b2a6ba75867587656572)) = box30328_11_gram278_run0 := by decide +kernel

private theorem box30328_11_gram278_run : box30328_11_gram276_right.bind (run row30328Orientation.signs 14 0x8760873080738052605282a0a8b765b782b6b2a6ba75867587656572) = box30328_11_gram278_run0 :=
  box30328_11_gram278_run0_eq

def box30328_11_gram278 : Tree 12 := .close 14 0x8760873080738052605282a0a8b765b782b6b2a6ba75867587656572
private theorem box30328_11_gram278_checked : box30328_11_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram276_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram278_run (by decide +kernel)

def box30328_11_gram276 : Tree 12 := .split 10 0x8670823080733270876572a06520a07360526520 5 7 (-97145559346444) box30328_11_gram277 box30328_11_gram278
private theorem box30328_11_gram276_checked : box30328_11_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram270_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram276_run box30328_11_gram276_left_eq box30328_11_gram276_right_eq box30328_11_gram277_checked box30328_11_gram278_checked

def box30328_11_gram270 : Tree 12 := .split 5 0xa152a052605221506520 0 7 (89453929917238) box30328_11_gram271 box30328_11_gram276
private theorem box30328_11_gram270_checked : box30328_11_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram264_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram270_run box30328_11_gram270_left_eq box30328_11_gram270_right_eq box30328_11_gram271_checked box30328_11_gram276_checked

def box30328_11_gram264 : Tree 12 := .split 6 0x72b5b2a6a6b765b787b5ba75 0 5 (182694384847535) box30328_11_gram265 box30328_11_gram270
private theorem box30328_11_gram264_checked : box30328_11_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram263_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram264_run box30328_11_gram264_left_eq box30328_11_gram264_right_eq box30328_11_gram265_checked box30328_11_gram270_checked

private def box30328_11_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram263_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_11_gram279_run0 : Option (Grid 12) := box30328_11_gram279_run0Rows.map Grid.ofRows
private theorem box30328_11_gram279_run0_eq : (box30328_11_gram263_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_11_gram279_run0 := by decide +kernel

private theorem box30328_11_gram279_run : box30328_11_gram263_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_11_gram279_run0 :=
  box30328_11_gram279_run0_eq

def box30328_11_gram279 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_11_gram279_checked : box30328_11_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram263_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram279_run (by decide +kernel)

def box30328_11_gram263 : Tree 12 := .split 1 0xa073 5 7 (-76888298426220) box30328_11_gram264 box30328_11_gram279
private theorem box30328_11_gram263_checked : box30328_11_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram261_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram263_run box30328_11_gram263_left_eq box30328_11_gram263_right_eq box30328_11_gram264_checked box30328_11_gram279_checked

def box30328_11_gram261 : Tree 12 := .split 4 0x6120a05260522150 0 7 (66143816184664) box30328_11_gram262 box30328_11_gram263
private theorem box30328_11_gram261_checked : box30328_11_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram259_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram261_run box30328_11_gram261_left_eq box30328_11_gram261_right_eq box30328_11_gram262_checked box30328_11_gram263_checked

def box30328_11_gram259 : Tree 12 := .split 5 0x605265b775a665a771b5 0 5 (159384271114961) box30328_11_gram260 box30328_11_gram261
theorem box30328_11_gram259_checked : box30328_11_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram93_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram259_run box30328_11_gram259_left_eq box30328_11_gram259_right_eq box30328_11_gram260_checked box30328_11_gram261_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
