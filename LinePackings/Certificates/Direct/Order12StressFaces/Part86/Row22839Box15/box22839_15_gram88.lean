module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

/-! # Gram checks for row 22839 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram87_left.bind (run row22839Orientation.signs 10 0x6490914360527532735143518051853165405310))).map Grid.toRows)
private def box22839_15_gram88_run0 : Option (Grid 12) := box22839_15_gram88_run0Rows.map Grid.ofRows
private theorem box22839_15_gram88_run0_eq : (box22839_15_gram87_left.bind (run row22839Orientation.signs 10 0x6490914360527532735143518051853165405310)) = box22839_15_gram88_run0 := by decide +kernel

private theorem box22839_15_gram88_run : box22839_15_gram87_left.bind (run row22839Orientation.signs 10 0x6490914360527532735143518051853165405310) = box22839_15_gram88_run0 :=
  box22839_15_gram88_run0_eq

private def box22839_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram88_run0 0 0 4 5 (136302910580194) false).map Grid.toRows)
private def box22839_15_gram88_left : Option (Grid 12) := box22839_15_gram88_leftRows.map Grid.ofRows
private theorem box22839_15_gram88_left_eq : splitChild? row22839Orientation.signs box22839_15_gram88_run0 0 0 4 5 (136302910580194) false = box22839_15_gram88_left := by decide +kernel

private def box22839_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram88_run0 0 0 4 5 (136302910580194) true).map Grid.toRows)
private def box22839_15_gram88_right : Option (Grid 12) := box22839_15_gram88_rightRows.map Grid.ofRows
private theorem box22839_15_gram88_right_eq : splitChild? row22839Orientation.signs box22839_15_gram88_run0 0 0 4 5 (136302910580194) true = box22839_15_gram88_right := by decide +kernel

private def box22839_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram88_left.bind (run row22839Orientation.signs 4 0xb354b46043514051))).map Grid.toRows)
private def box22839_15_gram89_run0 : Option (Grid 12) := box22839_15_gram89_run0Rows.map Grid.ofRows
private theorem box22839_15_gram89_run0_eq : (box22839_15_gram88_left.bind (run row22839Orientation.signs 4 0xb354b46043514051)) = box22839_15_gram89_run0 := by decide +kernel

private theorem box22839_15_gram89_run : box22839_15_gram88_left.bind (run row22839Orientation.signs 4 0xb354b46043514051) = box22839_15_gram89_run0 :=
  box22839_15_gram89_run0_eq

private def box22839_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram89_run0 0 0 0 5 (188495637241010) false).map Grid.toRows)
private def box22839_15_gram89_left : Option (Grid 12) := box22839_15_gram89_leftRows.map Grid.ofRows
private theorem box22839_15_gram89_left_eq : splitChild? row22839Orientation.signs box22839_15_gram89_run0 0 0 0 5 (188495637241010) false = box22839_15_gram89_left := by decide +kernel

private def box22839_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram89_run0 0 0 0 5 (188495637241010) true).map Grid.toRows)
private def box22839_15_gram89_right : Option (Grid 12) := box22839_15_gram89_rightRows.map Grid.ofRows
private theorem box22839_15_gram89_right_eq : splitChild? row22839Orientation.signs box22839_15_gram89_run0 0 0 0 5 (188495637241010) true = box22839_15_gram89_right := by decide +kernel

private def box22839_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram89_left.bind (run row22839Orientation.signs 32 0x40b5b485b8a4b0a4a084b46084bab854b0548053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a68475a784b054a0548573b05275326490b46095408430a587b295847592538053a74360527351435140518531325095405310))).map Grid.toRows)
private def box22839_15_gram90_run0 : Option (Grid 12) := box22839_15_gram90_run0Rows.map Grid.ofRows
private theorem box22839_15_gram90_run0_eq : (box22839_15_gram89_left.bind (run row22839Orientation.signs 32 0x40b5b485b8a4b0a4a084b46084bab854b0548053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a68475a784b054a0548573b05275326490b46095408430a587b295847592538053a74360527351435140518531325095405310)) = box22839_15_gram90_run0 := by decide +kernel

private def box22839_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram90_run0.bind (run row22839Orientation.signs 17 0x40b5b485b8a4b0a4a084b46084bab854b0548053b4a0b46084baa098b895a974a754))).map Grid.toRows)
private def box22839_15_gram90_run32 : Option (Grid 12) := box22839_15_gram90_run32Rows.map Grid.ofRows
private theorem box22839_15_gram90_run32_eq : (box22839_15_gram90_run0.bind (run row22839Orientation.signs 17 0x40b5b485b8a4b0a4a084b46084bab854b0548053b4a0b46084baa098b895a974a754)) = box22839_15_gram90_run32 := by decide +kernel

private theorem box22839_15_gram90_run : box22839_15_gram89_left.bind (run row22839Orientation.signs 49 0x40b5b485b8a4b0a4a084b46084bab854b0548053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a68475a784b054a0548573b05275326490b46095408430a587b295847592538053a74360527351435140518531325095405310) = box22839_15_gram90_run32 :=
  run_from_eq row22839Orientation.signs 32 17 0x40b5b485b8a4b0a4a084b46084bab854b0548053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a68475a784b054a0548573b05275326490b46095408430a587b295847592538053a74360527351435140518531325095405310 box22839_15_gram90_run0_eq (box22839_15_gram90_run32_eq)

def box22839_15_gram90 : Tree 12 := .close 49 0x40b5b485b8a4b0a4a084b46084bab854b0548053b4a0b46084baa098b895a974a754b05498539753b960b460a587b9a68475a784b054a0548573b05275326490b46095408430a587b295847592538053a74360527351435140518531325095405310
private theorem box22839_15_gram90_checked : box22839_15_gram90.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram89_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram90_run (by decide +kernel)

private def box22839_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram89_right.bind (run row22839Orientation.signs 32 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0b960b46084baa098b895a784a9748574b05498538053b960b46084bab4a8b8959785b8a4a7848574b054a054b960b46084baa587b895a784b054b960b460b054b4608430b05498538532b460b9a684759754b0548253b052753295416490b46095403210b2959143b04390438271735143514051853192313250215095405310))).map Grid.toRows)
private def box22839_15_gram91_run0 : Option (Grid 12) := box22839_15_gram91_run0Rows.map Grid.ofRows
private theorem box22839_15_gram91_run0_eq : (box22839_15_gram89_right.bind (run row22839Orientation.signs 32 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0b960b46084baa098b895a784a9748574b05498538053b960b46084bab4a8b8959785b8a4a7848574b054a054b960b46084baa587b895a784b054b960b460b054b4608430b05498538532b460b9a684759754b0548253b052753295416490b46095403210b2959143b04390438271735143514051853192313250215095405310)) = box22839_15_gram91_run0 := by decide +kernel

private def box22839_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram91_run0.bind (run row22839Orientation.signs 32 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0b960b46084baa098b895a784a9748574b05498538053b960b46084bab4a8b8959785b8a4a7848574b054a054b960b46084baa587b895a784b054b960b460b054))).map Grid.toRows)
private def box22839_15_gram91_run32 : Option (Grid 12) := box22839_15_gram91_run32Rows.map Grid.ofRows
private theorem box22839_15_gram91_run32_eq : (box22839_15_gram91_run0.bind (run row22839Orientation.signs 32 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0b960b46084baa098b895a784a9748574b05498538053b960b46084bab4a8b8959785b8a4a7848574b054a054b960b46084baa587b895a784b054b960b460b054)) = box22839_15_gram91_run32 := by decide +kernel

private def box22839_15_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram91_run32.bind (run row22839Orientation.signs 32 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0))).map Grid.toRows)
private def box22839_15_gram91_run64 : Option (Grid 12) := box22839_15_gram91_run64Rows.map Grid.ofRows
private theorem box22839_15_gram91_run64_eq : (box22839_15_gram91_run32.bind (run row22839Orientation.signs 32 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0)) = box22839_15_gram91_run64 := by decide +kernel

private def box22839_15_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram91_run64.bind (run row22839Orientation.signs 21 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098))).map Grid.toRows)
private def box22839_15_gram91_run96 : Option (Grid 12) := box22839_15_gram91_run96Rows.map Grid.ofRows
private theorem box22839_15_gram91_run96_eq : (box22839_15_gram91_run64.bind (run row22839Orientation.signs 21 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098)) = box22839_15_gram91_run96 := by decide +kernel

private theorem box22839_15_gram91_run : box22839_15_gram89_right.bind (run row22839Orientation.signs 117 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0b960b46084baa098b895a784a9748574b05498538053b960b46084bab4a8b8959785b8a4a7848574b054a054b960b46084baa587b895a784b054b960b460b054b4608430b05498538532b460b9a684759754b0548253b052753295416490b46095403210b2959143b04390438271735143514051853192313250215095405310) = box22839_15_gram91_run96 :=
  run_from_eq row22839Orientation.signs 32 85 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0b960b46084baa098b895a784a9748574b05498538053b960b46084bab4a8b8959785b8a4a7848574b054a054b960b46084baa587b895a784b054b960b460b054b4608430b05498538532b460b9a684759754b0548253b052753295416490b46095403210b2959143b04390438271735143514051853192313250215095405310 box22839_15_gram91_run0_eq (run_from_eq row22839Orientation.signs 32 53 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0b960b46084baa098b895a784a9748574b05498538053b960b46084bab4a8b8959785b8a4a7848574b054a054b960b46084baa587b895a784b054b960b460b054 box22839_15_gram91_run32_eq (run_from_eq row22839Orientation.signs 32 21 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0 box22839_15_gram91_run64_eq (box22839_15_gram91_run96_eq)))

private def box22839_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram91_run96 0 0 4 5 (132002775743440) false).map Grid.toRows)
private def box22839_15_gram91_left : Option (Grid 12) := box22839_15_gram91_leftRows.map Grid.ofRows
private theorem box22839_15_gram91_left_eq : splitChild? row22839Orientation.signs box22839_15_gram91_run96 0 0 4 5 (132002775743440) false = box22839_15_gram91_left := by decide +kernel

private def box22839_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram91_run96 0 0 4 5 (132002775743440) true).map Grid.toRows)
private def box22839_15_gram91_right : Option (Grid 12) := box22839_15_gram91_rightRows.map Grid.ofRows
private theorem box22839_15_gram91_right_eq : splitChild? row22839Orientation.signs box22839_15_gram91_run96 0 0 4 5 (132002775743440) true = box22839_15_gram91_right := by decide +kernel

private def box22839_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram91_left.bind (run row22839Orientation.signs 5 0xb0a4a084b064b4a0b460))).map Grid.toRows)
private def box22839_15_gram92_run0 : Option (Grid 12) := box22839_15_gram92_run0Rows.map Grid.ofRows
private theorem box22839_15_gram92_run0_eq : (box22839_15_gram91_left.bind (run row22839Orientation.signs 5 0xb0a4a084b064b4a0b460)) = box22839_15_gram92_run0 := by decide +kernel

private theorem box22839_15_gram92_run : box22839_15_gram91_left.bind (run row22839Orientation.signs 5 0xb0a4a084b064b4a0b460) = box22839_15_gram92_run0 :=
  box22839_15_gram92_run0_eq

def box22839_15_gram92 : Tree 12 := .close 5 0xb0a4a084b064b4a0b460
private theorem box22839_15_gram92_checked : box22839_15_gram92.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram92_run (by decide +kernel)

private def box22839_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram91_right.bind (run row22839Orientation.signs 3 0x854343518541))).map Grid.toRows)
private def box22839_15_gram93_run0 : Option (Grid 12) := box22839_15_gram93_run0Rows.map Grid.ofRows
private theorem box22839_15_gram93_run0_eq : (box22839_15_gram91_right.bind (run row22839Orientation.signs 3 0x854343518541)) = box22839_15_gram93_run0 := by decide +kernel

private theorem box22839_15_gram93_run : box22839_15_gram91_right.bind (run row22839Orientation.signs 3 0x854343518541) = box22839_15_gram93_run0 :=
  box22839_15_gram93_run0_eq

def box22839_15_gram93 : Tree 12 := .close 3 0x854343518541
private theorem box22839_15_gram93_checked : box22839_15_gram93.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram93_run (by decide +kernel)

def box22839_15_gram91 : Tree 12 := .split 117 0x84bab8a4b0a4a0848574b8548053b4a0b46084baa098a9748574b854b05498538053b4a0b46084baa098b8959785a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b05498538053b4a0b960b46084baa098b895a784a9748574b0549853b4a0b960b46084baa098b895a784a9748574b05498538053b960b46084bab4a8b8959785b8a4a7848574b054a054b960b46084baa587b895a784b054b960b460b054b4608430b05498538532b460b9a684759754b0548253b052753295416490b46095403210b2959143b04390438271735143514051853192313250215095405310 4 5 (132002775743440) box22839_15_gram92 box22839_15_gram93
private theorem box22839_15_gram91_checked : box22839_15_gram91.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram91_run box22839_15_gram91_left_eq box22839_15_gram91_right_eq box22839_15_gram92_checked box22839_15_gram93_checked

def box22839_15_gram89 : Tree 12 := .split 4 0xb354b46043514051 0 5 (188495637241010) box22839_15_gram90 box22839_15_gram91
private theorem box22839_15_gram89_checked : box22839_15_gram89.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram89_run box22839_15_gram89_left_eq box22839_15_gram89_right_eq box22839_15_gram90_checked box22839_15_gram91_checked

private def box22839_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram88_right.bind (run row22839Orientation.signs 15 0xa587b354b460b052a798b9a6b29595409240987597544351405195414250))).map Grid.toRows)
private def box22839_15_gram94_run0 : Option (Grid 12) := box22839_15_gram94_run0Rows.map Grid.ofRows
private theorem box22839_15_gram94_run0_eq : (box22839_15_gram88_right.bind (run row22839Orientation.signs 15 0xa587b354b460b052a798b9a6b29595409240987597544351405195414250)) = box22839_15_gram94_run0 := by decide +kernel

private theorem box22839_15_gram94_run : box22839_15_gram88_right.bind (run row22839Orientation.signs 15 0xa587b354b460b052a798b9a6b29595409240987597544351405195414250) = box22839_15_gram94_run0 :=
  box22839_15_gram94_run0_eq

private def box22839_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram94_run0 0 0 0 5 (188495637241010) false).map Grid.toRows)
private def box22839_15_gram94_left : Option (Grid 12) := box22839_15_gram94_leftRows.map Grid.ofRows
private theorem box22839_15_gram94_left_eq : splitChild? row22839Orientation.signs box22839_15_gram94_run0 0 0 0 5 (188495637241010) false = box22839_15_gram94_left := by decide +kernel

private def box22839_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram94_run0 0 0 0 5 (188495637241010) true).map Grid.toRows)
private def box22839_15_gram94_right : Option (Grid 12) := box22839_15_gram94_rightRows.map Grid.ofRows
private theorem box22839_15_gram94_right_eq : splitChild? row22839Orientation.signs box22839_15_gram94_run0 0 0 0 5 (188495637241010) true = box22839_15_gram94_right := by decide +kernel

private def box22839_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram94_left.bind (run row22839Orientation.signs 32 0xb0a4a084b054b4a0b46084bab895b054b4a0b960b460a0988475a9749754b0549853805375326490b46095409785b054a05485739043b052605273514351405185315310))).map Grid.toRows)
private def box22839_15_gram95_run0 : Option (Grid 12) := box22839_15_gram95_run0Rows.map Grid.ofRows
private theorem box22839_15_gram95_run0_eq : (box22839_15_gram94_left.bind (run row22839Orientation.signs 32 0xb0a4a084b054b4a0b46084bab895b054b4a0b960b460a0988475a9749754b0549853805375326490b46095409785b054a05485739043b052605273514351405185315310)) = box22839_15_gram95_run0 := by decide +kernel

private def box22839_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram95_run0.bind (run row22839Orientation.signs 2 0xb0a4a084))).map Grid.toRows)
private def box22839_15_gram95_run32 : Option (Grid 12) := box22839_15_gram95_run32Rows.map Grid.ofRows
private theorem box22839_15_gram95_run32_eq : (box22839_15_gram95_run0.bind (run row22839Orientation.signs 2 0xb0a4a084)) = box22839_15_gram95_run32 := by decide +kernel

private theorem box22839_15_gram95_run : box22839_15_gram94_left.bind (run row22839Orientation.signs 34 0xb0a4a084b054b4a0b46084bab895b054b4a0b960b460a0988475a9749754b0549853805375326490b46095409785b054a05485739043b052605273514351405185315310) = box22839_15_gram95_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0xb0a4a084b054b4a0b46084bab895b054b4a0b960b460a0988475a9749754b0549853805375326490b46095409785b054a05485739043b052605273514351405185315310 box22839_15_gram95_run0_eq (box22839_15_gram95_run32_eq)

def box22839_15_gram95 : Tree 12 := .close 34 0xb0a4a084b054b4a0b46084bab895b054b4a0b960b460a0988475a9749754b0549853805375326490b46095409785b054a05485739043b052605273514351405185315310
private theorem box22839_15_gram95_checked : box22839_15_gram95.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram95_run (by decide +kernel)

private def box22839_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram94_right.bind (run row22839Orientation.signs 32 0xb096b985b8a4b0a4a0848574b85498538541b4a0b46084baa098b8958574b0546052b4a06490b960b460654084bab895a974b054985360528532b4a06490b960b4606540a798a0988475a974b05498538253805360528532753295416490b46065403210a7989785b054a05498539143b0439043605282717351435140518531823132502150954065405310))).map Grid.toRows)
private def box22839_15_gram96_run0 : Option (Grid 12) := box22839_15_gram96_run0Rows.map Grid.ofRows
private theorem box22839_15_gram96_run0_eq : (box22839_15_gram94_right.bind (run row22839Orientation.signs 32 0xb096b985b8a4b0a4a0848574b85498538541b4a0b46084baa098b8958574b0546052b4a06490b960b460654084bab895a974b054985360528532b4a06490b960b4606540a798a0988475a974b05498538253805360528532753295416490b46065403210a7989785b054a05498539143b0439043605282717351435140518531823132502150954065405310)) = box22839_15_gram96_run0 := by decide +kernel

private def box22839_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram96_run0.bind (run row22839Orientation.signs 32 0xb096b985b8a4b0a4a0848574b85498538541b4a0b46084baa098b8958574b0546052b4a06490b960b460654084bab895a974b054985360528532b4a06490b960b4606540a798a0988475a974))).map Grid.toRows)
private def box22839_15_gram96_run32 : Option (Grid 12) := box22839_15_gram96_run32Rows.map Grid.ofRows
private theorem box22839_15_gram96_run32_eq : (box22839_15_gram96_run0.bind (run row22839Orientation.signs 32 0xb096b985b8a4b0a4a0848574b85498538541b4a0b46084baa098b8958574b0546052b4a06490b960b460654084bab895a974b054985360528532b4a06490b960b4606540a798a0988475a974)) = box22839_15_gram96_run32 := by decide +kernel

private def box22839_15_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram96_run32.bind (run row22839Orientation.signs 6 0xb096b985b8a4b0a4a0848574))).map Grid.toRows)
private def box22839_15_gram96_run64 : Option (Grid 12) := box22839_15_gram96_run64Rows.map Grid.ofRows
private theorem box22839_15_gram96_run64_eq : (box22839_15_gram96_run32.bind (run row22839Orientation.signs 6 0xb096b985b8a4b0a4a0848574)) = box22839_15_gram96_run64 := by decide +kernel

private theorem box22839_15_gram96_run : box22839_15_gram94_right.bind (run row22839Orientation.signs 70 0xb096b985b8a4b0a4a0848574b85498538541b4a0b46084baa098b8958574b0546052b4a06490b960b460654084bab895a974b054985360528532b4a06490b960b4606540a798a0988475a974b05498538253805360528532753295416490b46065403210a7989785b054a05498539143b0439043605282717351435140518531823132502150954065405310) = box22839_15_gram96_run64 :=
  run_from_eq row22839Orientation.signs 32 38 0xb096b985b8a4b0a4a0848574b85498538541b4a0b46084baa098b8958574b0546052b4a06490b960b460654084bab895a974b054985360528532b4a06490b960b4606540a798a0988475a974b05498538253805360528532753295416490b46065403210a7989785b054a05498539143b0439043605282717351435140518531823132502150954065405310 box22839_15_gram96_run0_eq (run_from_eq row22839Orientation.signs 32 6 0xb096b985b8a4b0a4a0848574b85498538541b4a0b46084baa098b8958574b0546052b4a06490b960b460654084bab895a974b054985360528532b4a06490b960b4606540a798a0988475a974 box22839_15_gram96_run32_eq (box22839_15_gram96_run64_eq))

def box22839_15_gram96 : Tree 12 := .close 70 0xb096b985b8a4b0a4a0848574b85498538541b4a0b46084baa098b8958574b0546052b4a06490b960b460654084bab895a974b054985360528532b4a06490b960b4606540a798a0988475a974b05498538253805360528532753295416490b46065403210a7989785b054a05498539143b0439043605282717351435140518531823132502150954065405310
private theorem box22839_15_gram96_checked : box22839_15_gram96.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram96_run (by decide +kernel)

def box22839_15_gram94 : Tree 12 := .split 15 0xa587b354b460b052a798b9a6b29595409240987597544351405195414250 0 5 (188495637241010) box22839_15_gram95 box22839_15_gram96
private theorem box22839_15_gram94_checked : box22839_15_gram94.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram94_run box22839_15_gram94_left_eq box22839_15_gram94_right_eq box22839_15_gram95_checked box22839_15_gram96_checked

def box22839_15_gram88 : Tree 12 := .split 10 0x6490914360527532735143518051853165405310 4 5 (136302910580194) box22839_15_gram89 box22839_15_gram94
theorem box22839_15_gram88_checked : box22839_15_gram88.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram88_run box22839_15_gram88_left_eq box22839_15_gram88_right_eq box22839_15_gram89_checked box22839_15_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
