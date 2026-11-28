module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box10.Bounds

/-! # Gram checks for row 23069 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23069_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram0_right.bind (run row23069Orientation.signs 11 0x21303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23069_10_gram28_run0 : Option (Grid 12) := box23069_10_gram28_run0Rows.map Grid.ofRows
private theorem box23069_10_gram28_run0_eq : (box23069_10_gram0_right.bind (run row23069Orientation.signs 11 0x21303210215321303210215321303210215321303210)) = box23069_10_gram28_run0 := by decide +kernel

private theorem box23069_10_gram28_run : box23069_10_gram0_right.bind (run row23069Orientation.signs 11 0x21303210215321303210215321303210215321303210) = box23069_10_gram28_run0 :=
  box23069_10_gram28_run0_eq

private def box23069_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram28_run0 0 0 9 10 (75324775451479) false).map Grid.toRows)
private def box23069_10_gram28_left : Option (Grid 12) := box23069_10_gram28_leftRows.map Grid.ofRows
private theorem box23069_10_gram28_left_eq : splitChild? row23069Orientation.signs box23069_10_gram28_run0 0 0 9 10 (75324775451479) false = box23069_10_gram28_left := by decide +kernel

private def box23069_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram28_run0 0 0 9 10 (75324775451479) true).map Grid.toRows)
private def box23069_10_gram28_right : Option (Grid 12) := box23069_10_gram28_rightRows.map Grid.ofRows
private theorem box23069_10_gram28_right_eq : splitChild? row23069Orientation.signs box23069_10_gram28_run0 0 0 9 10 (75324775451479) true = box23069_10_gram28_right := by decide +kernel

private def box23069_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram28_left.bind (run row23069Orientation.signs 32 0x84ba6597b4875487b1878193756284ba87a976a9b4a9b9a86597719495849184a974987484ba76a9b4a974a9b4875487a974756287a976a974a9b9a865979584a974987474a95487a97487a976a974a976a4a974987474a9a974958374a965b7a974987474a9))).map Grid.toRows)
private def box23069_10_gram29_run0 : Option (Grid 12) := box23069_10_gram29_run0Rows.map Grid.ofRows
private theorem box23069_10_gram29_run0_eq : (box23069_10_gram28_left.bind (run row23069Orientation.signs 32 0x84ba6597b4875487b1878193756284ba87a976a9b4a9b9a86597719495849184a974987484ba76a9b4a974a9b4875487a974756287a976a974a9b9a865979584a974987474a95487a97487a976a974a976a4a974987474a9a974958374a965b7a974987474a9)) = box23069_10_gram29_run0 := by decide +kernel

private def box23069_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram29_run0.bind (run row23069Orientation.signs 19 0x84ba6597b4875487b1878193756284ba87a976a9b4a9b9a86597719495849184a974987484ba))).map Grid.toRows)
private def box23069_10_gram29_run32 : Option (Grid 12) := box23069_10_gram29_run32Rows.map Grid.ofRows
private theorem box23069_10_gram29_run32_eq : (box23069_10_gram29_run0.bind (run row23069Orientation.signs 19 0x84ba6597b4875487b1878193756284ba87a976a9b4a9b9a86597719495849184a974987484ba)) = box23069_10_gram29_run32 := by decide +kernel

private theorem box23069_10_gram29_run : box23069_10_gram28_left.bind (run row23069Orientation.signs 51 0x84ba6597b4875487b1878193756284ba87a976a9b4a9b9a86597719495849184a974987484ba76a9b4a974a9b4875487a974756287a976a974a9b9a865979584a974987474a95487a97487a976a974a976a4a974987474a9a974958374a965b7a974987474a9) = box23069_10_gram29_run32 :=
  run_from_eq row23069Orientation.signs 32 19 0x84ba6597b4875487b1878193756284ba87a976a9b4a9b9a86597719495849184a974987484ba76a9b4a974a9b4875487a974756287a976a974a9b9a865979584a974987474a95487a97487a976a974a976a4a974987474a9a974958374a965b7a974987474a9 box23069_10_gram29_run0_eq (box23069_10_gram29_run32_eq)

private def box23069_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram29_run32 0 0 8 9 (141661045070006) false).map Grid.toRows)
private def box23069_10_gram29_left : Option (Grid 12) := box23069_10_gram29_leftRows.map Grid.ofRows
private theorem box23069_10_gram29_left_eq : splitChild? row23069Orientation.signs box23069_10_gram29_run32 0 0 8 9 (141661045070006) false = box23069_10_gram29_left := by decide +kernel

private def box23069_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram29_run32 0 0 8 9 (141661045070006) true).map Grid.toRows)
private def box23069_10_gram29_right : Option (Grid 12) := box23069_10_gram29_rightRows.map Grid.ofRows
private theorem box23069_10_gram29_right_eq : splitChild? row23069Orientation.signs box23069_10_gram29_run32 0 0 8 9 (141661045070006) true = box23069_10_gram29_right := by decide +kernel

private def box23069_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram29_left.bind (run row23069Orientation.signs 17 0x5487b375a974756284ba76a9b4a974a9a97474a9b9a8b487a97487a974a9a97474a9))).map Grid.toRows)
private def box23069_10_gram30_run0 : Option (Grid 12) := box23069_10_gram30_run0Rows.map Grid.ofRows
private theorem box23069_10_gram30_run0_eq : (box23069_10_gram29_left.bind (run row23069Orientation.signs 17 0x5487b375a974756284ba76a9b4a974a9a97474a9b9a8b487a97487a974a9a97474a9)) = box23069_10_gram30_run0 := by decide +kernel

private theorem box23069_10_gram30_run : box23069_10_gram29_left.bind (run row23069Orientation.signs 17 0x5487b375a974756284ba76a9b4a974a9a97474a9b9a8b487a97487a974a9a97474a9) = box23069_10_gram30_run0 :=
  box23069_10_gram30_run0_eq

private def box23069_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram30_run0 0 0 8 9 (128760729644271) false).map Grid.toRows)
private def box23069_10_gram30_left : Option (Grid 12) := box23069_10_gram30_leftRows.map Grid.ofRows
private theorem box23069_10_gram30_left_eq : splitChild? row23069Orientation.signs box23069_10_gram30_run0 0 0 8 9 (128760729644271) false = box23069_10_gram30_left := by decide +kernel

private def box23069_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram30_run0 0 0 8 9 (128760729644271) true).map Grid.toRows)
private def box23069_10_gram30_right : Option (Grid 12) := box23069_10_gram30_rightRows.map Grid.ofRows
private theorem box23069_10_gram30_right_eq : splitChild? row23069Orientation.signs box23069_10_gram30_run0 0 0 8 9 (128760729644271) true = box23069_10_gram30_right := by decide +kernel

private def box23069_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram30_left.bind (run row23069Orientation.signs 32 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795a3859184a5b39583548185ba84ba95a7a5976597b487548795a687954395a3857185a5b38193958385ba84baa5976597b48795a68795a3859184a5b3958385ba84baa5976597b48795a68795a385a5b3958385ba84baa5976597b48795a6a385a5b3a3b8b398a597659795a6a5b387a9b4a9a3b8b9a8a598b398a59765979584))).map Grid.toRows)
private def box23069_10_gram31_run0 : Option (Grid 12) := box23069_10_gram31_run0Rows.map Grid.ofRows
private theorem box23069_10_gram31_run0_eq : (box23069_10_gram30_left.bind (run row23069Orientation.signs 32 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795a3859184a5b39583548185ba84ba95a7a5976597b487548795a687954395a3857185a5b38193958385ba84baa5976597b48795a68795a3859184a5b3958385ba84baa5976597b48795a68795a385a5b3958385ba84baa5976597b48795a6a385a5b3a3b8b398a597659795a6a5b387a9b4a9a3b8b9a8a598b398a59765979584)) = box23069_10_gram31_run0 := by decide +kernel

private def box23069_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram31_run0.bind (run row23069Orientation.signs 32 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795a3859184a5b39583548185ba84ba95a7a5976597b487548795a687954395a3857185a5b38193958385ba84baa5976597b48795a68795a3859184a5b3958385ba))).map Grid.toRows)
private def box23069_10_gram31_run32 : Option (Grid 12) := box23069_10_gram31_run32Rows.map Grid.ofRows
private theorem box23069_10_gram31_run32_eq : (box23069_10_gram31_run0.bind (run row23069Orientation.signs 32 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795a3859184a5b39583548185ba84ba95a7a5976597b487548795a687954395a3857185a5b38193958385ba84baa5976597b48795a68795a3859184a5b3958385ba)) = box23069_10_gram31_run32 := by decide +kernel

private def box23069_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram31_run32.bind (run row23069Orientation.signs 32 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795))).map Grid.toRows)
private def box23069_10_gram31_run64 : Option (Grid 12) := box23069_10_gram31_run64Rows.map Grid.ofRows
private theorem box23069_10_gram31_run64_eq : (box23069_10_gram31_run32.bind (run row23069Orientation.signs 32 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795)) = box23069_10_gram31_run64 := by decide +kernel

private def box23069_10_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram31_run64.bind (run row23069Orientation.signs 14 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371))).map Grid.toRows)
private def box23069_10_gram31_run96 : Option (Grid 12) := box23069_10_gram31_run96Rows.map Grid.ofRows
private theorem box23069_10_gram31_run96_eq : (box23069_10_gram31_run64.bind (run row23069Orientation.signs 14 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371)) = box23069_10_gram31_run96 := by decide +kernel

private theorem box23069_10_gram31_run : box23069_10_gram30_left.bind (run row23069Orientation.signs 110 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795a3859184a5b39583548185ba84ba95a7a5976597b487548795a687954395a3857185a5b38193958385ba84baa5976597b48795a68795a3859184a5b3958385ba84baa5976597b48795a68795a385a5b3958385ba84baa5976597b48795a6a385a5b3a3b8b398a597659795a6a5b387a9b4a9a3b8b9a8a598b398a59765979584) = box23069_10_gram31_run96 :=
  run_from_eq row23069Orientation.signs 32 78 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795a3859184a5b39583548185ba84ba95a7a5976597b487548795a687954395a3857185a5b38193958385ba84baa5976597b48795a68795a3859184a5b3958385ba84baa5976597b48795a68795a385a5b3958385ba84baa5976597b48795a6a385a5b3a3b8b398a597659795a6a5b387a9b4a9a3b8b9a8a598b398a59765979584 box23069_10_gram31_run0_eq (run_from_eq row23069Orientation.signs 32 46 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795a3859184a5b39583548185ba84ba95a7a5976597b487548795a687954395a3857185a5b38193958385ba84baa5976597b48795a68795a3859184a5b3958385ba box23069_10_gram31_run32_eq (run_from_eq row23069Orientation.signs 32 14 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795 box23069_10_gram31_run64_eq (box23069_10_gram31_run96_eq)))

def box23069_10_gram31 : Tree 12 := .close 110 0xa1b8b1a8a185b175817575a4a19471949174a5b3819391835481b371534185ba84ba73a943a9a597b487548795a6b4a58795a3857185b1758175719491849154a5b381939583548185ba84baa5976597b4875487b18795a6b4a58795a3859184a5b39583548185ba84ba95a7a5976597b487548795a687954395a3857185a5b38193958385ba84baa5976597b48795a68795a3859184a5b3958385ba84baa5976597b48795a68795a385a5b3958385ba84baa5976597b48795a6a385a5b3a3b8b398a597659795a6a5b387a9b4a9a3b8b9a8a598b398a59765979584
private theorem box23069_10_gram31_checked : box23069_10_gram31.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram31_run (by decide +kernel)

private def box23069_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram30_right.bind (run row23069Orientation.signs 7 0x85baa5b985a9b9a8a59795849583))).map Grid.toRows)
private def box23069_10_gram32_run0 : Option (Grid 12) := box23069_10_gram32_run0Rows.map Grid.ofRows
private theorem box23069_10_gram32_run0_eq : (box23069_10_gram30_right.bind (run row23069Orientation.signs 7 0x85baa5b985a9b9a8a59795849583)) = box23069_10_gram32_run0 := by decide +kernel

private theorem box23069_10_gram32_run : box23069_10_gram30_right.bind (run row23069Orientation.signs 7 0x85baa5b985a9b9a8a59795849583) = box23069_10_gram32_run0 :=
  box23069_10_gram32_run0_eq

def box23069_10_gram32 : Tree 12 := .close 7 0x85baa5b985a9b9a8a59795849583
private theorem box23069_10_gram32_checked : box23069_10_gram32.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram32_run (by decide +kernel)

def box23069_10_gram30 : Tree 12 := .split 17 0x5487b375a974756284ba76a9b4a974a9a97474a9b9a8b487a97487a974a9a97474a9 8 9 (128760729644271) box23069_10_gram31 box23069_10_gram32
private theorem box23069_10_gram30_checked : box23069_10_gram30.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram30_run box23069_10_gram30_left_eq box23069_10_gram30_right_eq box23069_10_gram31_checked box23069_10_gram32_checked

private def box23069_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram29_right.bind (run row23069Orientation.signs 12 0xb185b1758175879485947194918491548193958375625481))).map Grid.toRows)
private def box23069_10_gram33_run0 : Option (Grid 12) := box23069_10_gram33_run0Rows.map Grid.ofRows
private theorem box23069_10_gram33_run0_eq : (box23069_10_gram29_right.bind (run row23069Orientation.signs 12 0xb185b1758175879485947194918491548193958375625481)) = box23069_10_gram33_run0 := by decide +kernel

private theorem box23069_10_gram33_run : box23069_10_gram29_right.bind (run row23069Orientation.signs 12 0xb185b1758175879485947194918491548193958375625481) = box23069_10_gram33_run0 :=
  box23069_10_gram33_run0_eq

def box23069_10_gram33 : Tree 12 := .close 12 0xb185b1758175879485947194918491548193958375625481
private theorem box23069_10_gram33_checked : box23069_10_gram33.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram33_run (by decide +kernel)

def box23069_10_gram29 : Tree 12 := .split 51 0x84ba6597b4875487b1878193756284ba87a976a9b4a9b9a86597719495849184a974987484ba76a9b4a974a9b4875487a974756287a976a974a9b9a865979584a974987474a95487a97487a976a974a976a4a974987474a9a974958374a965b7a974987474a9 8 9 (141661045070006) box23069_10_gram30 box23069_10_gram33
private theorem box23069_10_gram29_checked : box23069_10_gram29.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram29_run box23069_10_gram29_left_eq box23069_10_gram29_right_eq box23069_10_gram30_checked box23069_10_gram33_checked

private def box23069_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram28_right.bind (run row23069Orientation.signs 6 0x958398ba86a9a9b8b9a892a7))).map Grid.toRows)
private def box23069_10_gram34_run0 : Option (Grid 12) := box23069_10_gram34_run0Rows.map Grid.ofRows
private theorem box23069_10_gram34_run0_eq : (box23069_10_gram28_right.bind (run row23069Orientation.signs 6 0x958398ba86a9a9b8b9a892a7)) = box23069_10_gram34_run0 := by decide +kernel

private theorem box23069_10_gram34_run : box23069_10_gram28_right.bind (run row23069Orientation.signs 6 0x958398ba86a9a9b8b9a892a7) = box23069_10_gram34_run0 :=
  box23069_10_gram34_run0_eq

private def box23069_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram34_run0 0 0 8 9 (147136294975599) false).map Grid.toRows)
private def box23069_10_gram34_left : Option (Grid 12) := box23069_10_gram34_leftRows.map Grid.ofRows
private theorem box23069_10_gram34_left_eq : splitChild? row23069Orientation.signs box23069_10_gram34_run0 0 0 8 9 (147136294975599) false = box23069_10_gram34_left := by decide +kernel

private def box23069_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram34_run0 0 0 8 9 (147136294975599) true).map Grid.toRows)
private def box23069_10_gram34_right : Option (Grid 12) := box23069_10_gram34_rightRows.map Grid.ofRows
private theorem box23069_10_gram34_right_eq : splitChild? row23069Orientation.signs box23069_10_gram34_run0 0 0 8 9 (147136294975599) true = box23069_10_gram34_right := by decide +kernel

private def box23069_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram34_left.bind (run row23069Orientation.signs 1 0xb9a8))).map Grid.toRows)
private def box23069_10_gram35_run0 : Option (Grid 12) := box23069_10_gram35_run0Rows.map Grid.ofRows
private theorem box23069_10_gram35_run0_eq : (box23069_10_gram34_left.bind (run row23069Orientation.signs 1 0xb9a8)) = box23069_10_gram35_run0 := by decide +kernel

private theorem box23069_10_gram35_run : box23069_10_gram34_left.bind (run row23069Orientation.signs 1 0xb9a8) = box23069_10_gram35_run0 :=
  box23069_10_gram35_run0_eq

private def box23069_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram35_run0 0 0 8 9 (131498354597068) false).map Grid.toRows)
private def box23069_10_gram35_left : Option (Grid 12) := box23069_10_gram35_leftRows.map Grid.ofRows
private theorem box23069_10_gram35_left_eq : splitChild? row23069Orientation.signs box23069_10_gram35_run0 0 0 8 9 (131498354597068) false = box23069_10_gram35_left := by decide +kernel

private def box23069_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram35_run0 0 0 8 9 (131498354597068) true).map Grid.toRows)
private def box23069_10_gram35_right : Option (Grid 12) := box23069_10_gram35_rightRows.map Grid.ofRows
private theorem box23069_10_gram35_right_eq : splitChild? row23069Orientation.signs box23069_10_gram35_run0 0 0 8 9 (131498354597068) true = box23069_10_gram35_right := by decide +kernel

private def box23069_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram35_left.bind (run row23069Orientation.signs 14 0xa385a5979562a29792b6a5b3b25365b2b398b253b9a8a598b398a398))).map Grid.toRows)
private def box23069_10_gram36_run0 : Option (Grid 12) := box23069_10_gram36_run0Rows.map Grid.ofRows
private theorem box23069_10_gram36_run0_eq : (box23069_10_gram35_left.bind (run row23069Orientation.signs 14 0xa385a5979562a29792b6a5b3b25365b2b398b253b9a8a598b398a398)) = box23069_10_gram36_run0 := by decide +kernel

private theorem box23069_10_gram36_run : box23069_10_gram35_left.bind (run row23069Orientation.signs 14 0xa385a5979562a29792b6a5b3b25365b2b398b253b9a8a598b398a398) = box23069_10_gram36_run0 :=
  box23069_10_gram36_run0_eq

private def box23069_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram36_run0 0 0 9 10 (87774062742429) false).map Grid.toRows)
private def box23069_10_gram36_left : Option (Grid 12) := box23069_10_gram36_leftRows.map Grid.ofRows
private theorem box23069_10_gram36_left_eq : splitChild? row23069Orientation.signs box23069_10_gram36_run0 0 0 9 10 (87774062742429) false = box23069_10_gram36_left := by decide +kernel

private def box23069_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram36_run0 0 0 9 10 (87774062742429) true).map Grid.toRows)
private def box23069_10_gram36_right : Option (Grid 12) := box23069_10_gram36_rightRows.map Grid.ofRows
private theorem box23069_10_gram36_right_eq : splitChild? row23069Orientation.signs box23069_10_gram36_run0 0 0 9 10 (87774062742429) true = box23069_10_gram36_right := by decide +kernel

private def box23069_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram36_left.bind (run row23069Orientation.signs 11 0x8193918484bab48784ba4297b48787a9b4a974a943a9))).map Grid.toRows)
private def box23069_10_gram37_run0 : Option (Grid 12) := box23069_10_gram37_run0Rows.map Grid.ofRows
private theorem box23069_10_gram37_run0_eq : (box23069_10_gram36_left.bind (run row23069Orientation.signs 11 0x8193918484bab48784ba4297b48787a9b4a974a943a9)) = box23069_10_gram37_run0 := by decide +kernel

private theorem box23069_10_gram37_run : box23069_10_gram36_left.bind (run row23069Orientation.signs 11 0x8193918484bab48784ba4297b48787a9b4a974a943a9) = box23069_10_gram37_run0 :=
  box23069_10_gram37_run0_eq

private def box23069_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram37_run0 0 0 8 9 (123679384407802) false).map Grid.toRows)
private def box23069_10_gram37_left : Option (Grid 12) := box23069_10_gram37_leftRows.map Grid.ofRows
private theorem box23069_10_gram37_left_eq : splitChild? row23069Orientation.signs box23069_10_gram37_run0 0 0 8 9 (123679384407802) false = box23069_10_gram37_left := by decide +kernel

private def box23069_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram37_run0 0 0 8 9 (123679384407802) true).map Grid.toRows)
private def box23069_10_gram37_right : Option (Grid 12) := box23069_10_gram37_rightRows.map Grid.ofRows
private theorem box23069_10_gram37_right_eq : splitChild? row23069Orientation.signs box23069_10_gram37_run0 0 0 8 9 (123679384407802) true = box23069_10_gram37_right := by decide +kernel

private def box23069_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram37_left.bind (run row23069Orientation.signs 32 0x321032baa297a3942184a2b381939283b25391539143b3a2a3824382843242815341824143212130321082ba42a7a29792b62184a2b3b2a38193b253825321303210b398a297428792b6a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296))).map Grid.toRows)
private def box23069_10_gram38_run0 : Option (Grid 12) := box23069_10_gram38_run0Rows.map Grid.ofRows
private theorem box23069_10_gram38_run0_eq : (box23069_10_gram37_left.bind (run row23069Orientation.signs 32 0x321032baa297a3942184a2b381939283b25391539143b3a2a3824382843242815341824143212130321082ba42a7a29792b62184a2b3b2a38193b253825321303210b398a297428792b6a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296)) = box23069_10_gram38_run0 := by decide +kernel

private def box23069_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram38_run0.bind (run row23069Orientation.signs 18 0x321032baa297a3942184a2b381939283b25391539143b3a2a38243828432428153418241))).map Grid.toRows)
private def box23069_10_gram38_run32 : Option (Grid 12) := box23069_10_gram38_run32Rows.map Grid.ofRows
private theorem box23069_10_gram38_run32_eq : (box23069_10_gram38_run0.bind (run row23069Orientation.signs 18 0x321032baa297a3942184a2b381939283b25391539143b3a2a38243828432428153418241)) = box23069_10_gram38_run32 := by decide +kernel

private theorem box23069_10_gram38_run : box23069_10_gram37_left.bind (run row23069Orientation.signs 50 0x321032baa297a3942184a2b381939283b25391539143b3a2a3824382843242815341824143212130321082ba42a7a29792b62184a2b3b2a38193b253825321303210b398a297428792b6a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296) = box23069_10_gram38_run32 :=
  run_from_eq row23069Orientation.signs 32 18 0x321032baa297a3942184a2b381939283b25391539143b3a2a3824382843242815341824143212130321082ba42a7a29792b62184a2b3b2a38193b253825321303210b398a297428792b6a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296 box23069_10_gram38_run0_eq (box23069_10_gram38_run32_eq)

def box23069_10_gram38 : Tree 12 := .close 50 0x321032baa297a3942184a2b381939283b25391539143b3a2a3824382843242815341824143212130321082ba42a7a29792b62184a2b3b2a38193b253825321303210b398a297428792b6a38591842184a5b38253548184ba82b987a9b4a9b9a8b3988296
private theorem box23069_10_gram38_checked : box23069_10_gram38.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box23069_10_gram38_run (by decide +kernel)

private def box23069_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram37_right.bind (run row23069Orientation.signs 21 0x82a5a295829592757584826485939583548195ba85ba84ba86b9a5b987a9b4a9b9a895a8a59781939583))).map Grid.toRows)
private def box23069_10_gram39_run0 : Option (Grid 12) := box23069_10_gram39_run0Rows.map Grid.ofRows
private theorem box23069_10_gram39_run0_eq : (box23069_10_gram37_right.bind (run row23069Orientation.signs 21 0x82a5a295829592757584826485939583548195ba85ba84ba86b9a5b987a9b4a9b9a895a8a59781939583)) = box23069_10_gram39_run0 := by decide +kernel

private theorem box23069_10_gram39_run : box23069_10_gram37_right.bind (run row23069Orientation.signs 21 0x82a5a295829592757584826485939583548195ba85ba84ba86b9a5b987a9b4a9b9a895a8a59781939583) = box23069_10_gram39_run0 :=
  box23069_10_gram39_run0_eq

def box23069_10_gram39 : Tree 12 := .close 21 0x82a5a295829592757584826485939583548195ba85ba84ba86b9a5b987a9b4a9b9a895a8a59781939583
private theorem box23069_10_gram39_checked : box23069_10_gram39.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram39_run (by decide +kernel)

def box23069_10_gram37 : Tree 12 := .split 11 0x8193918484bab48784ba4297b48787a9b4a974a943a9 8 9 (123679384407802) box23069_10_gram38 box23069_10_gram39
private theorem box23069_10_gram37_checked : box23069_10_gram37.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram37_run box23069_10_gram37_left_eq box23069_10_gram37_right_eq box23069_10_gram38_checked box23069_10_gram39_checked

private def box23069_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram36_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_10_gram40_run0 : Option (Grid 12) := box23069_10_gram40_run0Rows.map Grid.ofRows
private theorem box23069_10_gram40_run0_eq : (box23069_10_gram36_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_10_gram40_run0 := by decide +kernel

private theorem box23069_10_gram40_run : box23069_10_gram36_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_10_gram40_run0 :=
  box23069_10_gram40_run0_eq

def box23069_10_gram40 : Tree 12 := .close 1 0xa098
private theorem box23069_10_gram40_checked : box23069_10_gram40.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram40_run (by decide +kernel)

def box23069_10_gram36 : Tree 12 := .split 14 0xa385a5979562a29792b6a5b3b25365b2b398b253b9a8a598b398a398 9 10 (87774062742429) box23069_10_gram37 box23069_10_gram40
private theorem box23069_10_gram36_checked : box23069_10_gram36.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram36_run box23069_10_gram36_left_eq box23069_10_gram36_right_eq box23069_10_gram37_checked box23069_10_gram40_checked

private def box23069_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram35_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_10_gram41_run0 : Option (Grid 12) := box23069_10_gram41_run0Rows.map Grid.ofRows
private theorem box23069_10_gram41_run0_eq : (box23069_10_gram35_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_10_gram41_run0 := by decide +kernel

private theorem box23069_10_gram41_run : box23069_10_gram35_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_10_gram41_run0 :=
  box23069_10_gram41_run0_eq

def box23069_10_gram41 : Tree 12 := .close 1 0xa098
private theorem box23069_10_gram41_checked : box23069_10_gram41.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram41_run (by decide +kernel)

def box23069_10_gram35 : Tree 12 := .split 1 0xb9a8 8 9 (131498354597068) box23069_10_gram36 box23069_10_gram41
private theorem box23069_10_gram35_checked : box23069_10_gram35.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box23069_10_gram35_run box23069_10_gram35_left_eq box23069_10_gram35_right_eq box23069_10_gram36_checked box23069_10_gram41_checked

private def box23069_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_gram34_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_10_gram42_run0 : Option (Grid 12) := box23069_10_gram42_run0Rows.map Grid.ofRows
private theorem box23069_10_gram42_run0_eq : (box23069_10_gram34_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_10_gram42_run0 := by decide +kernel

private theorem box23069_10_gram42_run : box23069_10_gram34_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_10_gram42_run0 :=
  box23069_10_gram42_run0_eq

def box23069_10_gram42 : Tree 12 := .close 1 0xa098
private theorem box23069_10_gram42_checked : box23069_10_gram42.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box23069_10_gram42_run (by decide +kernel)

def box23069_10_gram34 : Tree 12 := .split 6 0x958398ba86a9a9b8b9a892a7 8 9 (147136294975599) box23069_10_gram35 box23069_10_gram42
private theorem box23069_10_gram34_checked : box23069_10_gram34.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram34_run box23069_10_gram34_left_eq box23069_10_gram34_right_eq box23069_10_gram35_checked box23069_10_gram42_checked

def box23069_10_gram28 : Tree 12 := .split 11 0x21303210215321303210215321303210215321303210 9 10 (75324775451479) box23069_10_gram29 box23069_10_gram34
theorem box23069_10_gram28_checked : box23069_10_gram28.checkToFrom row23069Orientation.signs (fun _ => false) box23069_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_10_gram28_run box23069_10_gram28_left_eq box23069_10_gram28_right_eq box23069_10_gram29_checked box23069_10_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
