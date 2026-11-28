module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

/-! # Gram checks for row 22839 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_12_gram23_run : box22839_12_gram13_right.bind (run row22839Orientation.signs 0 0x0) = box22839_12_gram13_right :=
  run_from_zero row22839Orientation.signs 0 box22839_12_gram13_right

private def box22839_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram13_right 0 0 0 5 (191504010354591) false).map Grid.toRows)
private def box22839_12_gram23_left : Option (Grid 12) := box22839_12_gram23_leftRows.map Grid.ofRows
private theorem box22839_12_gram23_left_eq : splitChild? row22839Orientation.signs box22839_12_gram13_right 0 0 0 5 (191504010354591) false = box22839_12_gram23_left := by decide +kernel

private def box22839_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram13_right 0 0 0 5 (191504010354591) true).map Grid.toRows)
private def box22839_12_gram23_right : Option (Grid 12) := box22839_12_gram23_rightRows.map Grid.ofRows
private theorem box22839_12_gram23_right_eq : splitChild? row22839Orientation.signs box22839_12_gram13_right 0 0 0 5 (191504010354591) true = box22839_12_gram23_right := by decide +kernel

private def box22839_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram23_left.bind (run row22839Orientation.signs 19 0xb06275323210b2656540213032106490a587a743a04360527532735143514051215065405310))).map Grid.toRows)
private def box22839_12_gram24_run0 : Option (Grid 12) := box22839_12_gram24_run0Rows.map Grid.ofRows
private theorem box22839_12_gram24_run0_eq : (box22839_12_gram23_left.bind (run row22839Orientation.signs 19 0xb06275323210b2656540213032106490a587a743a04360527532735143514051215065405310)) = box22839_12_gram24_run0 := by decide +kernel

private theorem box22839_12_gram24_run : box22839_12_gram23_left.bind (run row22839Orientation.signs 19 0xb06275323210b2656540213032106490a587a743a04360527532735143514051215065405310) = box22839_12_gram24_run0 :=
  box22839_12_gram24_run0_eq

private def box22839_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram24_run0 0 0 4 5 (104001226337967) false).map Grid.toRows)
private def box22839_12_gram24_left : Option (Grid 12) := box22839_12_gram24_leftRows.map Grid.ofRows
private theorem box22839_12_gram24_left_eq : splitChild? row22839Orientation.signs box22839_12_gram24_run0 0 0 4 5 (104001226337967) false = box22839_12_gram24_left := by decide +kernel

private def box22839_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram24_run0 0 0 4 5 (104001226337967) true).map Grid.toRows)
private def box22839_12_gram24_right : Option (Grid 12) := box22839_12_gram24_rightRows.map Grid.ofRows
private theorem box22839_12_gram24_right_eq : splitChild? row22839Orientation.signs box22839_12_gram24_run0 0 0 4 5 (104001226337967) true = box22839_12_gram24_right := by decide +kernel

private def box22839_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram24_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a5b4a574b4a0b46054baa5b4b054b4a0b460b054b4a0b4a5b054a054b460a5b6a6b5b054b460a5b6a6b5b054b460a6406540a0546490a574a7436052435140516540))).map Grid.toRows)
private def box22839_12_gram25_run0 : Option (Grid 12) := box22839_12_gram25_run0Rows.map Grid.ofRows
private theorem box22839_12_gram25_run0_eq : (box22839_12_gram24_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a5b4a574b4a0b46054baa5b4b054b4a0b460b054b4a0b4a5b054a054b460a5b6a6b5b054b460a5b6a6b5b054b460a6406540a0546490a574a7436052435140516540)) = box22839_12_gram25_run0 := by decide +kernel

private def box22839_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram25_run0.bind (run row22839Orientation.signs 3 0xa4b5b4a5a5b4))).map Grid.toRows)
private def box22839_12_gram25_run32 : Option (Grid 12) := box22839_12_gram25_run32Rows.map Grid.ofRows
private theorem box22839_12_gram25_run32_eq : (box22839_12_gram25_run0.bind (run row22839Orientation.signs 3 0xa4b5b4a5a5b4)) = box22839_12_gram25_run32 := by decide +kernel

private theorem box22839_12_gram25_run : box22839_12_gram24_left.bind (run row22839Orientation.signs 35 0xa4b5b4a5a5b4a574b4a0b46054baa5b4b054b4a0b460b054b4a0b4a5b054a054b460a5b6a6b5b054b460a5b6a6b5b054b460a6406540a0546490a574a7436052435140516540) = box22839_12_gram25_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0xa4b5b4a5a5b4a574b4a0b46054baa5b4b054b4a0b460b054b4a0b4a5b054a054b460a5b6a6b5b054b460a5b6a6b5b054b460a6406540a0546490a574a7436052435140516540 box22839_12_gram25_run0_eq (box22839_12_gram25_run32_eq)

def box22839_12_gram25 : Tree 12 := .close 35 0xa4b5b4a5a5b4a574b4a0b46054baa5b4b054b4a0b460b054b4a0b4a5b054a054b460a5b6a6b5b054b460a5b6a6b5b054b460a6406540a0546490a574a7436052435140516540
private theorem box22839_12_gram25_checked : box22839_12_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram25_run (by decide +kernel)

private def box22839_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram24_right.bind (run row22839Orientation.signs 16 0xb460b054b960b460b0546052b4606540a574a754b054b460a574b0544051b460))).map Grid.toRows)
private def box22839_12_gram26_run0 : Option (Grid 12) := box22839_12_gram26_run0Rows.map Grid.ofRows
private theorem box22839_12_gram26_run0_eq : (box22839_12_gram24_right.bind (run row22839Orientation.signs 16 0xb460b054b960b460b0546052b4606540a574a754b054b460a574b0544051b460)) = box22839_12_gram26_run0 := by decide +kernel

private theorem box22839_12_gram26_run : box22839_12_gram24_right.bind (run row22839Orientation.signs 16 0xb460b054b960b460b0546052b4606540a574a754b054b460a574b0544051b460) = box22839_12_gram26_run0 :=
  box22839_12_gram26_run0_eq

private def box22839_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram26_run0 0 0 0 5 (182960740567566) false).map Grid.toRows)
private def box22839_12_gram26_left : Option (Grid 12) := box22839_12_gram26_leftRows.map Grid.ofRows
private theorem box22839_12_gram26_left_eq : splitChild? row22839Orientation.signs box22839_12_gram26_run0 0 0 0 5 (182960740567566) false = box22839_12_gram26_left := by decide +kernel

private def box22839_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram26_run0 0 0 0 5 (182960740567566) true).map Grid.toRows)
private def box22839_12_gram26_right : Option (Grid 12) := box22839_12_gram26_rightRows.map Grid.ofRows
private theorem box22839_12_gram26_right_eq : splitChild? row22839Orientation.signs box22839_12_gram26_run0 0 0 0 5 (182960740567566) true = box22839_12_gram26_right := by decide +kernel

private def box22839_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram26_left.bind (run row22839Orientation.signs 32 0x8754854184ba54baa5b6b8a4a674a574b85476427532a6b0b4a06490b46042506540321084baa6b5b8958475b054a054985342536052735143514051853132502150954065405310))).map Grid.toRows)
private def box22839_12_gram27_run0 : Option (Grid 12) := box22839_12_gram27_run0Rows.map Grid.ofRows
private theorem box22839_12_gram27_run0_eq : (box22839_12_gram26_left.bind (run row22839Orientation.signs 32 0x8754854184ba54baa5b6b8a4a674a574b85476427532a6b0b4a06490b46042506540321084baa6b5b8958475b054a054985342536052735143514051853132502150954065405310)) = box22839_12_gram27_run0 := by decide +kernel

private def box22839_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram27_run0.bind (run row22839Orientation.signs 4 0x8754854184ba54ba))).map Grid.toRows)
private def box22839_12_gram27_run32 : Option (Grid 12) := box22839_12_gram27_run32Rows.map Grid.ofRows
private theorem box22839_12_gram27_run32_eq : (box22839_12_gram27_run0.bind (run row22839Orientation.signs 4 0x8754854184ba54ba)) = box22839_12_gram27_run32 := by decide +kernel

private theorem box22839_12_gram27_run : box22839_12_gram26_left.bind (run row22839Orientation.signs 36 0x8754854184ba54baa5b6b8a4a674a574b85476427532a6b0b4a06490b46042506540321084baa6b5b8958475b054a054985342536052735143514051853132502150954065405310) = box22839_12_gram27_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x8754854184ba54baa5b6b8a4a674a574b85476427532a6b0b4a06490b46042506540321084baa6b5b8958475b054a054985342536052735143514051853132502150954065405310 box22839_12_gram27_run0_eq (box22839_12_gram27_run32_eq)

def box22839_12_gram27 : Tree 12 := .close 36 0x8754854184ba54baa5b6b8a4a674a574b85476427532a6b0b4a06490b46042506540321084baa6b5b8958475b054a054985342536052735143514051853132502150954065405310
private theorem box22839_12_gram27_checked : box22839_12_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram27_run (by decide +kernel)

private def box22839_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram26_right.bind (run row22839Orientation.signs 32 0xb48585b4b8a48541b4a0b46084ba54baa5b4b8a4b0a4b854b054a054b4a06490b46084bab8958475a574b054a0549853605275327351405185313250954065405310))).map Grid.toRows)
private def box22839_12_gram28_run0 : Option (Grid 12) := box22839_12_gram28_run0Rows.map Grid.ofRows
private theorem box22839_12_gram28_run0_eq : (box22839_12_gram26_right.bind (run row22839Orientation.signs 32 0xb48585b4b8a48541b4a0b46084ba54baa5b4b8a4b0a4b854b054a054b4a06490b46084bab8958475a574b054a0549853605275327351405185313250954065405310)) = box22839_12_gram28_run0 := by decide +kernel

private def box22839_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram28_run0.bind (run row22839Orientation.signs 1 0xb485))).map Grid.toRows)
private def box22839_12_gram28_run32 : Option (Grid 12) := box22839_12_gram28_run32Rows.map Grid.ofRows
private theorem box22839_12_gram28_run32_eq : (box22839_12_gram28_run0.bind (run row22839Orientation.signs 1 0xb485)) = box22839_12_gram28_run32 := by decide +kernel

private theorem box22839_12_gram28_run : box22839_12_gram26_right.bind (run row22839Orientation.signs 33 0xb48585b4b8a48541b4a0b46084ba54baa5b4b8a4b0a4b854b054a054b4a06490b46084bab8958475a574b054a0549853605275327351405185313250954065405310) = box22839_12_gram28_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0xb48585b4b8a48541b4a0b46084ba54baa5b4b8a4b0a4b854b054a054b4a06490b46084bab8958475a574b054a0549853605275327351405185313250954065405310 box22839_12_gram28_run0_eq (box22839_12_gram28_run32_eq)

def box22839_12_gram28 : Tree 12 := .close 33 0xb48585b4b8a48541b4a0b46084ba54baa5b4b8a4b0a4b854b054a054b4a06490b46084bab8958475a574b054a0549853605275327351405185313250954065405310
private theorem box22839_12_gram28_checked : box22839_12_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram28_run (by decide +kernel)

def box22839_12_gram26 : Tree 12 := .split 16 0xb460b054b960b460b0546052b4606540a574a754b054b460a574b0544051b460 0 5 (182960740567566) box22839_12_gram27 box22839_12_gram28
private theorem box22839_12_gram26_checked : box22839_12_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram26_run box22839_12_gram26_left_eq box22839_12_gram26_right_eq box22839_12_gram27_checked box22839_12_gram28_checked

def box22839_12_gram24 : Tree 12 := .split 19 0xb06275323210b2656540213032106490a587a743a04360527532735143514051215065405310 4 5 (104001226337967) box22839_12_gram25 box22839_12_gram26
private theorem box22839_12_gram24_checked : box22839_12_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram24_run box22839_12_gram24_left_eq box22839_12_gram24_right_eq box22839_12_gram25_checked box22839_12_gram26_checked

private def box22839_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram23_right.bind (run row22839Orientation.signs 3 0xa58764904051))).map Grid.toRows)
private def box22839_12_gram29_run0 : Option (Grid 12) := box22839_12_gram29_run0Rows.map Grid.ofRows
private theorem box22839_12_gram29_run0_eq : (box22839_12_gram23_right.bind (run row22839Orientation.signs 3 0xa58764904051)) = box22839_12_gram29_run0 := by decide +kernel

private theorem box22839_12_gram29_run : box22839_12_gram23_right.bind (run row22839Orientation.signs 3 0xa58764904051) = box22839_12_gram29_run0 :=
  box22839_12_gram29_run0_eq

private def box22839_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram29_run0 0 0 4 5 (104001226337967) false).map Grid.toRows)
private def box22839_12_gram29_left : Option (Grid 12) := box22839_12_gram29_leftRows.map Grid.ofRows
private theorem box22839_12_gram29_left_eq : splitChild? row22839Orientation.signs box22839_12_gram29_run0 0 0 4 5 (104001226337967) false = box22839_12_gram29_left := by decide +kernel

private def box22839_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram29_run0 0 0 4 5 (104001226337967) true).map Grid.toRows)
private def box22839_12_gram29_right : Option (Grid 12) := box22839_12_gram29_rightRows.map Grid.ofRows
private theorem box22839_12_gram29_right_eq : splitChild? row22839Orientation.signs box22839_12_gram29_run0 0 0 4 5 (104001226337967) true = box22839_12_gram29_right := by decide +kernel

private def box22839_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram29_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_12_gram30_run0 : Option (Grid 12) := box22839_12_gram30_run0Rows.map Grid.ofRows
private theorem box22839_12_gram30_run0_eq : (box22839_12_gram29_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_12_gram30_run0 := by decide +kernel

private theorem box22839_12_gram30_run : box22839_12_gram29_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_12_gram30_run0 :=
  box22839_12_gram30_run0_eq

private def box22839_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram30_run0 0 0 0 5 (200047280141615) false).map Grid.toRows)
private def box22839_12_gram30_left : Option (Grid 12) := box22839_12_gram30_leftRows.map Grid.ofRows
private theorem box22839_12_gram30_left_eq : splitChild? row22839Orientation.signs box22839_12_gram30_run0 0 0 0 5 (200047280141615) false = box22839_12_gram30_left := by decide +kernel

private def box22839_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram30_run0 0 0 0 5 (200047280141615) true).map Grid.toRows)
private def box22839_12_gram30_right : Option (Grid 12) := box22839_12_gram30_rightRows.map Grid.ofRows
private theorem box22839_12_gram30_right_eq : splitChild? row22839Orientation.signs box22839_12_gram30_run0 0 0 0 5 (200047280141615) true = box22839_12_gram30_right := by decide +kernel

private def box22839_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram30_left.bind (run row22839Orientation.signs 32 0x64b5b4a5a5b4a574b4a06490b46065ba54baa5b6a6b5b054b4a0b460a5b6a6b5b054b460a6406540a5b6a6b5b095b054a054b06260526490b460a6406540b9a6a6b5b265a574a054b062605275326490954065403210b265a574a04360527532735140513250215065405310))).map Grid.toRows)
private def box22839_12_gram31_run0 : Option (Grid 12) := box22839_12_gram31_run0Rows.map Grid.ofRows
private theorem box22839_12_gram31_run0_eq : (box22839_12_gram30_left.bind (run row22839Orientation.signs 32 0x64b5b4a5a5b4a574b4a06490b46065ba54baa5b6a6b5b054b4a0b460a5b6a6b5b054b460a6406540a5b6a6b5b095b054a054b06260526490b460a6406540b9a6a6b5b265a574a054b062605275326490954065403210b265a574a04360527532735140513250215065405310)) = box22839_12_gram31_run0 := by decide +kernel

private def box22839_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram31_run0.bind (run row22839Orientation.signs 22 0x64b5b4a5a5b4a574b4a06490b46065ba54baa5b6a6b5b054b4a0b460a5b6a6b5b054b460a6406540a5b6a6b5))).map Grid.toRows)
private def box22839_12_gram31_run32 : Option (Grid 12) := box22839_12_gram31_run32Rows.map Grid.ofRows
private theorem box22839_12_gram31_run32_eq : (box22839_12_gram31_run0.bind (run row22839Orientation.signs 22 0x64b5b4a5a5b4a574b4a06490b46065ba54baa5b6a6b5b054b4a0b460a5b6a6b5b054b460a6406540a5b6a6b5)) = box22839_12_gram31_run32 := by decide +kernel

private theorem box22839_12_gram31_run : box22839_12_gram30_left.bind (run row22839Orientation.signs 54 0x64b5b4a5a5b4a574b4a06490b46065ba54baa5b6a6b5b054b4a0b460a5b6a6b5b054b460a6406540a5b6a6b5b095b054a054b06260526490b460a6406540b9a6a6b5b265a574a054b062605275326490954065403210b265a574a04360527532735140513250215065405310) = box22839_12_gram31_run32 :=
  run_from_eq row22839Orientation.signs 32 22 0x64b5b4a5a5b4a574b4a06490b46065ba54baa5b6a6b5b054b4a0b460a5b6a6b5b054b460a6406540a5b6a6b5b095b054a054b06260526490b460a6406540b9a6a6b5b265a574a054b062605275326490954065403210b265a574a04360527532735140513250215065405310 box22839_12_gram31_run0_eq (box22839_12_gram31_run32_eq)

def box22839_12_gram31 : Tree 12 := .close 54 0x64b5b4a5a5b4a574b4a06490b46065ba54baa5b6a6b5b054b4a0b460a5b6a6b5b054b460a6406540a5b6a6b5b095b054a054b06260526490b460a6406540b9a6a6b5b265a574a054b062605275326490954065403210b265a574a04360527532735140513250215065405310
private theorem box22839_12_gram31_checked : box22839_12_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram31_run (by decide +kernel)

private def box22839_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram30_right.bind (run row22839Orientation.signs 12 0xa57460527532321021536540321021533210405121505310))).map Grid.toRows)
private def box22839_12_gram32_run0 : Option (Grid 12) := box22839_12_gram32_run0Rows.map Grid.ofRows
private theorem box22839_12_gram32_run0_eq : (box22839_12_gram30_right.bind (run row22839Orientation.signs 12 0xa57460527532321021536540321021533210405121505310)) = box22839_12_gram32_run0 := by decide +kernel

private theorem box22839_12_gram32_run : box22839_12_gram30_right.bind (run row22839Orientation.signs 12 0xa57460527532321021536540321021533210405121505310) = box22839_12_gram32_run0 :=
  box22839_12_gram32_run0_eq

private def box22839_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram32_run0 0 0 4 5 (98762039992810) false).map Grid.toRows)
private def box22839_12_gram32_left : Option (Grid 12) := box22839_12_gram32_leftRows.map Grid.ofRows
private theorem box22839_12_gram32_left_eq : splitChild? row22839Orientation.signs box22839_12_gram32_run0 0 0 4 5 (98762039992810) false = box22839_12_gram32_left := by decide +kernel

private def box22839_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram32_run0 0 0 4 5 (98762039992810) true).map Grid.toRows)
private def box22839_12_gram32_right : Option (Grid 12) := box22839_12_gram32_rightRows.map Grid.ofRows
private theorem box22839_12_gram32_right_eq : splitChild? row22839Orientation.signs box22839_12_gram32_run0 0 0 4 5 (98762039992810) true = box22839_12_gram32_right := by decide +kernel

private def box22839_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram32_left.bind (run row22839Orientation.signs 25 0x409664b5b4a56052654065baa5b6a6b56052a6406540a5b6a6b5a05460526490a6406540a574a054a0439043435140516490))).map Grid.toRows)
private def box22839_12_gram33_run0 : Option (Grid 12) := box22839_12_gram33_run0Rows.map Grid.ofRows
private theorem box22839_12_gram33_run0_eq : (box22839_12_gram32_left.bind (run row22839Orientation.signs 25 0x409664b5b4a56052654065baa5b6a6b56052a6406540a5b6a6b5a05460526490a6406540a574a054a0439043435140516490)) = box22839_12_gram33_run0 := by decide +kernel

private theorem box22839_12_gram33_run : box22839_12_gram32_left.bind (run row22839Orientation.signs 25 0x409664b5b4a56052654065baa5b6a6b56052a6406540a5b6a6b5a05460526490a6406540a574a054a0439043435140516490) = box22839_12_gram33_run0 :=
  box22839_12_gram33_run0_eq

def box22839_12_gram33 : Tree 12 := .close 25 0x409664b5b4a56052654065baa5b6a6b56052a6406540a5b6a6b5a05460526490a6406540a574a054a0439043435140516490
private theorem box22839_12_gram33_checked : box22839_12_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram33_run (by decide +kernel)

private def box22839_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram32_right.bind (run row22839Orientation.signs 32 0xa475a7b4a5b4b754b4a0b46054bab795b7a4b0a4a754b0546052b4a06490b960b46065baa5b6b9a6a6b5b0546052a640a5b6a6b5b4a56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a054605264906540a574a0439043605243514051649095406540))).map Grid.toRows)
private def box22839_12_gram34_run0 : Option (Grid 12) := box22839_12_gram34_run0Rows.map Grid.ofRows
private theorem box22839_12_gram34_run0_eq : (box22839_12_gram32_right.bind (run row22839Orientation.signs 32 0xa475a7b4a5b4b754b4a0b46054bab795b7a4b0a4a754b0546052b4a06490b960b46065baa5b6b9a6a6b5b0546052a640a5b6a6b5b4a56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a054605264906540a574a0439043605243514051649095406540)) = box22839_12_gram34_run0 := by decide +kernel

private def box22839_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram34_run0.bind (run row22839Orientation.signs 23 0xa475a7b4a5b4b754b4a0b46054bab795b7a4b0a4a754b0546052b4a06490b960b46065baa5b6b9a6a6b5b0546052))).map Grid.toRows)
private def box22839_12_gram34_run32 : Option (Grid 12) := box22839_12_gram34_run32Rows.map Grid.ofRows
private theorem box22839_12_gram34_run32_eq : (box22839_12_gram34_run0.bind (run row22839Orientation.signs 23 0xa475a7b4a5b4b754b4a0b46054bab795b7a4b0a4a754b0546052b4a06490b960b46065baa5b6b9a6a6b5b0546052)) = box22839_12_gram34_run32 := by decide +kernel

private theorem box22839_12_gram34_run : box22839_12_gram32_right.bind (run row22839Orientation.signs 55 0xa475a7b4a5b4b754b4a0b46054bab795b7a4b0a4a754b0546052b4a06490b960b46065baa5b6b9a6a6b5b0546052a640a5b6a6b5b4a56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a054605264906540a574a0439043605243514051649095406540) = box22839_12_gram34_run32 :=
  run_from_eq row22839Orientation.signs 32 23 0xa475a7b4a5b4b754b4a0b46054bab795b7a4b0a4a754b0546052b4a06490b960b46065baa5b6b9a6a6b5b0546052a640a5b6a6b5b4a56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a054605264906540a574a0439043605243514051649095406540 box22839_12_gram34_run0_eq (box22839_12_gram34_run32_eq)

def box22839_12_gram34 : Tree 12 := .close 55 0xa475a7b4a5b4b754b4a0b46054bab795b7a4b0a4a754b0546052b4a06490b960b46065baa5b6b9a6a6b5b0546052a640a5b6a6b5b4a56490a6406540a5b6a6b560526490a6406540a5b6a6b560526490a6406540a054605264906540a574a0439043605243514051649095406540
private theorem box22839_12_gram34_checked : box22839_12_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram34_run (by decide +kernel)

def box22839_12_gram32 : Tree 12 := .split 12 0xa57460527532321021536540321021533210405121505310 4 5 (98762039992810) box22839_12_gram33 box22839_12_gram34
private theorem box22839_12_gram32_checked : box22839_12_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram32_run box22839_12_gram32_left_eq box22839_12_gram32_right_eq box22839_12_gram33_checked box22839_12_gram34_checked

def box22839_12_gram30 : Tree 12 := .split 2 0xa7434351 0 5 (200047280141615) box22839_12_gram31 box22839_12_gram32
private theorem box22839_12_gram30_checked : box22839_12_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram30_run box22839_12_gram30_left_eq box22839_12_gram30_right_eq box22839_12_gram31_checked box22839_12_gram32_checked

private theorem box22839_12_gram35_run : box22839_12_gram29_right.bind (run row22839Orientation.signs 0 0x0) = box22839_12_gram29_right :=
  run_from_zero row22839Orientation.signs 0 box22839_12_gram29_right

private def box22839_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram29_right 0 0 0 5 (200047280141615) false).map Grid.toRows)
private def box22839_12_gram35_left : Option (Grid 12) := box22839_12_gram35_leftRows.map Grid.ofRows
private theorem box22839_12_gram35_left_eq : splitChild? row22839Orientation.signs box22839_12_gram29_right 0 0 0 5 (200047280141615) false = box22839_12_gram35_left := by decide +kernel

private def box22839_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram29_right 0 0 0 5 (200047280141615) true).map Grid.toRows)
private def box22839_12_gram35_right : Option (Grid 12) := box22839_12_gram35_rightRows.map Grid.ofRows
private theorem box22839_12_gram35_right_eq : splitChild? row22839Orientation.signs box22839_12_gram29_right 0 0 0 5 (200047280141615) true = box22839_12_gram35_right := by decide +kernel

private def box22839_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram35_left.bind (run row22839Orientation.signs 17 0x80537532803264903210a587a0436052753282717351435140518531215065405310))).map Grid.toRows)
private def box22839_12_gram36_run0 : Option (Grid 12) := box22839_12_gram36_run0Rows.map Grid.ofRows
private theorem box22839_12_gram36_run0_eq : (box22839_12_gram35_left.bind (run row22839Orientation.signs 17 0x80537532803264903210a587a0436052753282717351435140518531215065405310)) = box22839_12_gram36_run0 := by decide +kernel

private theorem box22839_12_gram36_run : box22839_12_gram35_left.bind (run row22839Orientation.signs 17 0x80537532803264903210a587a0436052753282717351435140518531215065405310) = box22839_12_gram36_run0 :=
  box22839_12_gram36_run0_eq

private def box22839_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram36_run0 0 0 4 5 (109240412683124) false).map Grid.toRows)
private def box22839_12_gram36_left : Option (Grid 12) := box22839_12_gram36_leftRows.map Grid.ofRows
private theorem box22839_12_gram36_left_eq : splitChild? row22839Orientation.signs box22839_12_gram36_run0 0 0 4 5 (109240412683124) false = box22839_12_gram36_left := by decide +kernel

private def box22839_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram36_run0 0 0 4 5 (109240412683124) true).map Grid.toRows)
private def box22839_12_gram36_right : Option (Grid 12) := box22839_12_gram36_rightRows.map Grid.ofRows
private theorem box22839_12_gram36_right_eq : splitChild? row22839Orientation.signs box22839_12_gram36_run0 0 0 4 5 (109240412683124) true = box22839_12_gram36_right := by decide +kernel

private def box22839_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram36_left.bind (run row22839Orientation.signs 17 0x54baa5b4b4a0b460b0a4b054b460b054a054b062b460b265a574a743435140516540))).map Grid.toRows)
private def box22839_12_gram37_run0 : Option (Grid 12) := box22839_12_gram37_run0Rows.map Grid.ofRows
private theorem box22839_12_gram37_run0_eq : (box22839_12_gram36_left.bind (run row22839Orientation.signs 17 0x54baa5b4b4a0b460b0a4b054b460b054a054b062b460b265a574a743435140516540)) = box22839_12_gram37_run0 := by decide +kernel

private theorem box22839_12_gram37_run : box22839_12_gram36_left.bind (run row22839Orientation.signs 17 0x54baa5b4b4a0b460b0a4b054b460b054a054b062b460b265a574a743435140516540) = box22839_12_gram37_run0 :=
  box22839_12_gram37_run0_eq

def box22839_12_gram37 : Tree 12 := .close 17 0x54baa5b4b4a0b460b0a4b054b460b054a054b062b460b265a574a743435140516540
private theorem box22839_12_gram37_checked : box22839_12_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram37_run (by decide +kernel)

private def box22839_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram36_right.bind (run row22839Orientation.signs 16 0xb265b354b9a6a6b5a5746052b460a784b062654084308475b265435140516540))).map Grid.toRows)
private def box22839_12_gram38_run0 : Option (Grid 12) := box22839_12_gram38_run0Rows.map Grid.ofRows
private theorem box22839_12_gram38_run0_eq : (box22839_12_gram36_right.bind (run row22839Orientation.signs 16 0xb265b354b9a6a6b5a5746052b460a784b062654084308475b265435140516540)) = box22839_12_gram38_run0 := by decide +kernel

private theorem box22839_12_gram38_run : box22839_12_gram36_right.bind (run row22839Orientation.signs 16 0xb265b354b9a6a6b5a5746052b460a784b062654084308475b265435140516540) = box22839_12_gram38_run0 :=
  box22839_12_gram38_run0_eq

private def box22839_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram38_run0 0 0 0 5 (195775645248103) false).map Grid.toRows)
private def box22839_12_gram38_left : Option (Grid 12) := box22839_12_gram38_leftRows.map Grid.ofRows
private theorem box22839_12_gram38_left_eq : splitChild? row22839Orientation.signs box22839_12_gram38_run0 0 0 0 5 (195775645248103) false = box22839_12_gram38_left := by decide +kernel

private def box22839_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram38_run0 0 0 0 5 (195775645248103) true).map Grid.toRows)
private def box22839_12_gram38_right : Option (Grid 12) := box22839_12_gram38_rightRows.map Grid.ofRows
private theorem box22839_12_gram38_right_eq : splitChild? row22839Orientation.signs box22839_12_gram38_run0 0 0 0 5 (195775645248103) true = box22839_12_gram38_right := by decide +kernel

private def box22839_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram38_left.bind (run row22839Orientation.signs 32 0x654065baa5b9a5b6a6b5a974a674a574a7549754764275326490b9604250954065403210a5b6a6b5a674a754b0549043b06260527642735143514051b4604250215065405310))).map Grid.toRows)
private def box22839_12_gram39_run0 : Option (Grid 12) := box22839_12_gram39_run0Rows.map Grid.ofRows
private theorem box22839_12_gram39_run0_eq : (box22839_12_gram38_left.bind (run row22839Orientation.signs 32 0x654065baa5b9a5b6a6b5a974a674a574a7549754764275326490b9604250954065403210a5b6a6b5a674a754b0549043b06260527642735143514051b4604250215065405310)) = box22839_12_gram39_run0 := by decide +kernel

private def box22839_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram39_run0.bind (run row22839Orientation.signs 3 0x654065baa5b9))).map Grid.toRows)
private def box22839_12_gram39_run32 : Option (Grid 12) := box22839_12_gram39_run32Rows.map Grid.ofRows
private theorem box22839_12_gram39_run32_eq : (box22839_12_gram39_run0.bind (run row22839Orientation.signs 3 0x654065baa5b9)) = box22839_12_gram39_run32 := by decide +kernel

private theorem box22839_12_gram39_run : box22839_12_gram38_left.bind (run row22839Orientation.signs 35 0x654065baa5b9a5b6a6b5a974a674a574a7549754764275326490b9604250954065403210a5b6a6b5a674a754b0549043b06260527642735143514051b4604250215065405310) = box22839_12_gram39_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x654065baa5b9a5b6a6b5a974a674a574a7549754764275326490b9604250954065403210a5b6a6b5a674a754b0549043b06260527642735143514051b4604250215065405310 box22839_12_gram39_run0_eq (box22839_12_gram39_run32_eq)

def box22839_12_gram39 : Tree 12 := .close 35 0x654065baa5b9a5b6a6b5a974a674a574a7549754764275326490b9604250954065403210a5b6a6b5a674a754b0549043b06260527642735143514051b4604250215065405310
private theorem box22839_12_gram39_checked : box22839_12_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram39_run (by decide +kernel)

private def box22839_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram38_right.bind (run row22839Orientation.signs 32 0xb8a4b85484538541b4a0b46085ba84baa5b9a5b6a6b5b895b0a4a974a674a574a7549754b054a0549853764285327532b4a06490b960b4604250954065403210a5b6a6b5b095a674a574a754b054a0549543b043904360527642753282717351435140518531b46042503250215065405310))).map Grid.toRows)
private def box22839_12_gram40_run0 : Option (Grid 12) := box22839_12_gram40_run0Rows.map Grid.ofRows
private theorem box22839_12_gram40_run0_eq : (box22839_12_gram38_right.bind (run row22839Orientation.signs 32 0xb8a4b85484538541b4a0b46085ba84baa5b9a5b6a6b5b895b0a4a974a674a574a7549754b054a0549853764285327532b4a06490b960b4604250954065403210a5b6a6b5b095a674a574a754b054a0549543b043904360527642753282717351435140518531b46042503250215065405310)) = box22839_12_gram40_run0 := by decide +kernel

private def box22839_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram40_run0.bind (run row22839Orientation.signs 25 0xb8a4b85484538541b4a0b46085ba84baa5b9a5b6a6b5b895b0a4a974a674a574a7549754b054a0549853764285327532b4a0))).map Grid.toRows)
private def box22839_12_gram40_run32 : Option (Grid 12) := box22839_12_gram40_run32Rows.map Grid.ofRows
private theorem box22839_12_gram40_run32_eq : (box22839_12_gram40_run0.bind (run row22839Orientation.signs 25 0xb8a4b85484538541b4a0b46085ba84baa5b9a5b6a6b5b895b0a4a974a674a574a7549754b054a0549853764285327532b4a0)) = box22839_12_gram40_run32 := by decide +kernel

private theorem box22839_12_gram40_run : box22839_12_gram38_right.bind (run row22839Orientation.signs 57 0xb8a4b85484538541b4a0b46085ba84baa5b9a5b6a6b5b895b0a4a974a674a574a7549754b054a0549853764285327532b4a06490b960b4604250954065403210a5b6a6b5b095a674a574a754b054a0549543b043904360527642753282717351435140518531b46042503250215065405310) = box22839_12_gram40_run32 :=
  run_from_eq row22839Orientation.signs 32 25 0xb8a4b85484538541b4a0b46085ba84baa5b9a5b6a6b5b895b0a4a974a674a574a7549754b054a0549853764285327532b4a06490b960b4604250954065403210a5b6a6b5b095a674a574a754b054a0549543b043904360527642753282717351435140518531b46042503250215065405310 box22839_12_gram40_run0_eq (box22839_12_gram40_run32_eq)

def box22839_12_gram40 : Tree 12 := .close 57 0xb8a4b85484538541b4a0b46085ba84baa5b9a5b6a6b5b895b0a4a974a674a574a7549754b054a0549853764285327532b4a06490b960b4604250954065403210a5b6a6b5b095a674a574a754b054a0549543b043904360527642753282717351435140518531b46042503250215065405310
private theorem box22839_12_gram40_checked : box22839_12_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram40_run (by decide +kernel)

def box22839_12_gram38 : Tree 12 := .split 16 0xb265b354b9a6a6b5a5746052b460a784b062654084308475b265435140516540 0 5 (195775645248103) box22839_12_gram39 box22839_12_gram40
private theorem box22839_12_gram38_checked : box22839_12_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram38_run box22839_12_gram38_left_eq box22839_12_gram38_right_eq box22839_12_gram39_checked box22839_12_gram40_checked

def box22839_12_gram36 : Tree 12 := .split 17 0x80537532803264903210a587a0436052753282717351435140518531215065405310 4 5 (109240412683124) box22839_12_gram37 box22839_12_gram38
private theorem box22839_12_gram36_checked : box22839_12_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram36_run box22839_12_gram36_left_eq box22839_12_gram36_right_eq box22839_12_gram37_checked box22839_12_gram38_checked

private def box22839_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram35_right.bind (run row22839Orientation.signs 10 0x75323210a5872153a04375324351325021505310))).map Grid.toRows)
private def box22839_12_gram41_run0 : Option (Grid 12) := box22839_12_gram41_run0Rows.map Grid.ofRows
private theorem box22839_12_gram41_run0_eq : (box22839_12_gram35_right.bind (run row22839Orientation.signs 10 0x75323210a5872153a04375324351325021505310)) = box22839_12_gram41_run0 := by decide +kernel

private theorem box22839_12_gram41_run : box22839_12_gram35_right.bind (run row22839Orientation.signs 10 0x75323210a5872153a04375324351325021505310) = box22839_12_gram41_run0 :=
  box22839_12_gram41_run0_eq

private def box22839_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram41_run0 0 0 4 5 (109240412683124) false).map Grid.toRows)
private def box22839_12_gram41_left : Option (Grid 12) := box22839_12_gram41_leftRows.map Grid.ofRows
private theorem box22839_12_gram41_left_eq : splitChild? row22839Orientation.signs box22839_12_gram41_run0 0 0 4 5 (109240412683124) false = box22839_12_gram41_left := by decide +kernel

private def box22839_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram41_run0 0 0 4 5 (109240412683124) true).map Grid.toRows)
private def box22839_12_gram41_right : Option (Grid 12) := box22839_12_gram41_rightRows.map Grid.ofRows
private theorem box22839_12_gram41_right_eq : splitChild? row22839Orientation.signs box22839_12_gram41_run0 0 0 4 5 (109240412683124) true = box22839_12_gram41_right := by decide +kernel

private def box22839_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram41_left.bind (run row22839Orientation.signs 9 0xb9a6b354b4959541a7439543914343514051))).map Grid.toRows)
private def box22839_12_gram42_run0 : Option (Grid 12) := box22839_12_gram42_run0Rows.map Grid.ofRows
private theorem box22839_12_gram42_run0_eq : (box22839_12_gram41_left.bind (run row22839Orientation.signs 9 0xb9a6b354b4959541a7439543914343514051)) = box22839_12_gram42_run0 := by decide +kernel

private theorem box22839_12_gram42_run : box22839_12_gram41_left.bind (run row22839Orientation.signs 9 0xb9a6b354b4959541a7439543914343514051) = box22839_12_gram42_run0 :=
  box22839_12_gram42_run0_eq

private def box22839_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram42_run0 0 0 0 5 (204318915035127) false).map Grid.toRows)
private def box22839_12_gram42_left : Option (Grid 12) := box22839_12_gram42_leftRows.map Grid.ofRows
private theorem box22839_12_gram42_left_eq : splitChild? row22839Orientation.signs box22839_12_gram42_run0 0 0 0 5 (204318915035127) false = box22839_12_gram42_left := by decide +kernel

private def box22839_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram42_run0 0 0 0 5 (204318915035127) true).map Grid.toRows)
private def box22839_12_gram42_right : Option (Grid 12) := box22839_12_gram42_rightRows.map Grid.ofRows
private theorem box22839_12_gram42_right_eq : splitChild? row22839Orientation.signs box22839_12_gram42_run0 0 0 0 5 (204318915035127) true = box22839_12_gram42_right := by decide +kernel

private def box22839_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram42_left.bind (run row22839Orientation.signs 32 0xb064b05464936352605264b0b4a0b460654065baa5b9a6b5a5b4b0a4a974a7549754b054a05460527532b4a06490b960b460a6406540a5b6b095a674a574a7547354b054a054b0436052764275329541732164904250954065403210b9a6a6b5b495a674a574a74395439143904360527642753273514351405142503250215065405310))).map Grid.toRows)
private def box22839_12_gram43_run0 : Option (Grid 12) := box22839_12_gram43_run0Rows.map Grid.ofRows
private theorem box22839_12_gram43_run0_eq : (box22839_12_gram42_left.bind (run row22839Orientation.signs 32 0xb064b05464936352605264b0b4a0b460654065baa5b9a6b5a5b4b0a4a974a7549754b054a05460527532b4a06490b960b460a6406540a5b6b095a674a574a7547354b054a054b0436052764275329541732164904250954065403210b9a6a6b5b495a674a574a74395439143904360527642753273514351405142503250215065405310)) = box22839_12_gram43_run0 := by decide +kernel

private def box22839_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram43_run0.bind (run row22839Orientation.signs 32 0xb064b05464936352605264b0b4a0b460654065baa5b9a6b5a5b4b0a4a974a7549754b054a05460527532b4a06490b960b460a6406540a5b6b095a674a574a7547354b054))).map Grid.toRows)
private def box22839_12_gram43_run32 : Option (Grid 12) := box22839_12_gram43_run32Rows.map Grid.ofRows
private theorem box22839_12_gram43_run32_eq : (box22839_12_gram43_run0.bind (run row22839Orientation.signs 32 0xb064b05464936352605264b0b4a0b460654065baa5b9a6b5a5b4b0a4a974a7549754b054a05460527532b4a06490b960b460a6406540a5b6b095a674a574a7547354b054)) = box22839_12_gram43_run32 := by decide +kernel

private def box22839_12_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram43_run32.bind (run row22839Orientation.signs 2 0xb064b054))).map Grid.toRows)
private def box22839_12_gram43_run64 : Option (Grid 12) := box22839_12_gram43_run64Rows.map Grid.ofRows
private theorem box22839_12_gram43_run64_eq : (box22839_12_gram43_run32.bind (run row22839Orientation.signs 2 0xb064b054)) = box22839_12_gram43_run64 := by decide +kernel

private theorem box22839_12_gram43_run : box22839_12_gram42_left.bind (run row22839Orientation.signs 66 0xb064b05464936352605264b0b4a0b460654065baa5b9a6b5a5b4b0a4a974a7549754b054a05460527532b4a06490b960b460a6406540a5b6b095a674a574a7547354b054a054b0436052764275329541732164904250954065403210b9a6a6b5b495a674a574a74395439143904360527642753273514351405142503250215065405310) = box22839_12_gram43_run64 :=
  run_from_eq row22839Orientation.signs 32 34 0xb064b05464936352605264b0b4a0b460654065baa5b9a6b5a5b4b0a4a974a7549754b054a05460527532b4a06490b960b460a6406540a5b6b095a674a574a7547354b054a054b0436052764275329541732164904250954065403210b9a6a6b5b495a674a574a74395439143904360527642753273514351405142503250215065405310 box22839_12_gram43_run0_eq (run_from_eq row22839Orientation.signs 32 2 0xb064b05464936352605264b0b4a0b460654065baa5b9a6b5a5b4b0a4a974a7549754b054a05460527532b4a06490b960b460a6406540a5b6b095a674a574a7547354b054 box22839_12_gram43_run32_eq (box22839_12_gram43_run64_eq))

def box22839_12_gram43 : Tree 12 := .close 66 0xb064b05464936352605264b0b4a0b460654065baa5b9a6b5a5b4b0a4a974a7549754b054a05460527532b4a06490b960b460a6406540a5b6b095a674a574a7547354b054a054b0436052764275329541732164904250954065403210b9a6a6b5b495a674a574a74395439143904360527642753273514351405142503250215065405310
private theorem box22839_12_gram43_checked : box22839_12_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram43_run (by decide +kernel)

private def box22839_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram42_right.bind (run row22839Orientation.signs 29 0x40b6b4a5a5b4b0a4a054b4a0b460b095b0a4a574a054a7436490b960b460b095a5747354b0549543b04390436052753243514051325065405310))).map Grid.toRows)
private def box22839_12_gram44_run0 : Option (Grid 12) := box22839_12_gram44_run0Rows.map Grid.ofRows
private theorem box22839_12_gram44_run0_eq : (box22839_12_gram42_right.bind (run row22839Orientation.signs 29 0x40b6b4a5a5b4b0a4a054b4a0b460b095b0a4a574a054a7436490b960b460b095a5747354b0549543b04390436052753243514051325065405310)) = box22839_12_gram44_run0 := by decide +kernel

private theorem box22839_12_gram44_run : box22839_12_gram42_right.bind (run row22839Orientation.signs 29 0x40b6b4a5a5b4b0a4a054b4a0b460b095b0a4a574a054a7436490b960b460b095a5747354b0549543b04390436052753243514051325065405310) = box22839_12_gram44_run0 :=
  box22839_12_gram44_run0_eq

def box22839_12_gram44 : Tree 12 := .close 29 0x40b6b4a5a5b4b0a4a054b4a0b460b095b0a4a574a054a7436490b960b460b095a5747354b0549543b04390436052753243514051325065405310
private theorem box22839_12_gram44_checked : box22839_12_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram44_run (by decide +kernel)

def box22839_12_gram42 : Tree 12 := .split 9 0xb9a6b354b4959541a7439543914343514051 0 5 (204318915035127) box22839_12_gram43 box22839_12_gram44
private theorem box22839_12_gram42_checked : box22839_12_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram42_run box22839_12_gram42_left_eq box22839_12_gram42_right_eq box22839_12_gram43_checked box22839_12_gram44_checked

private def box22839_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram41_right.bind (run row22839Orientation.signs 32 0x8243824084ba8475b8a4b85484538541b4a0b46084ba8574b854b0548541b4a084baa0b9b895b0958475a9748574a054985380428541b960b46084bab895a784a5748574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a69754b35498538571827195416490b4957154425395439143904343514051))).map Grid.toRows)
private def box22839_12_gram45_run0 : Option (Grid 12) := box22839_12_gram45_run0Rows.map Grid.ofRows
private theorem box22839_12_gram45_run0_eq : (box22839_12_gram41_right.bind (run row22839Orientation.signs 32 0x8243824084ba8475b8a4b85484538541b4a0b46084ba8574b854b0548541b4a084baa0b9b895b0958475a9748574a054985380428541b960b46084bab895a784a5748574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a69754b35498538571827195416490b4957154425395439143904343514051)) = box22839_12_gram45_run0 := by decide +kernel

private def box22839_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram45_run0.bind (run row22839Orientation.signs 32 0x8243824084ba8475b8a4b85484538541b4a0b46084ba8574b854b0548541b4a084baa0b9b895b0958475a9748574a054985380428541b960b46084bab895a784a5748574b054b960b460))).map Grid.toRows)
private def box22839_12_gram45_run32 : Option (Grid 12) := box22839_12_gram45_run32Rows.map Grid.ofRows
private theorem box22839_12_gram45_run32_eq : (box22839_12_gram45_run0.bind (run row22839Orientation.signs 32 0x8243824084ba8475b8a4b85484538541b4a0b46084ba8574b854b0548541b4a084baa0b9b895b0958475a9748574a054985380428541b960b46084bab895a784a5748574b054b960b460)) = box22839_12_gram45_run32 := by decide +kernel

private def box22839_12_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram45_run32.bind (run row22839Orientation.signs 5 0x8243824084ba8475b8a4))).map Grid.toRows)
private def box22839_12_gram45_run64 : Option (Grid 12) := box22839_12_gram45_run64Rows.map Grid.ofRows
private theorem box22839_12_gram45_run64_eq : (box22839_12_gram45_run32.bind (run row22839Orientation.signs 5 0x8243824084ba8475b8a4)) = box22839_12_gram45_run64 := by decide +kernel

private theorem box22839_12_gram45_run : box22839_12_gram41_right.bind (run row22839Orientation.signs 69 0x8243824084ba8475b8a4b85484538541b4a0b46084ba8574b854b0548541b4a084baa0b9b895b0958475a9748574a054985380428541b960b46084bab895a784a5748574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a69754b35498538571827195416490b4957154425395439143904343514051) = box22839_12_gram45_run64 :=
  run_from_eq row22839Orientation.signs 32 37 0x8243824084ba8475b8a4b85484538541b4a0b46084ba8574b854b0548541b4a084baa0b9b895b0958475a9748574a054985380428541b960b46084bab895a784a5748574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a69754b35498538571827195416490b4957154425395439143904343514051 box22839_12_gram45_run0_eq (run_from_eq row22839Orientation.signs 32 5 0x8243824084ba8475b8a4b85484538541b4a0b46084ba8574b854b0548541b4a084baa0b9b895b0958475a9748574a054985380428541b960b46084bab895a784a5748574b054b960b460 box22839_12_gram45_run32_eq (box22839_12_gram45_run64_eq))

def box22839_12_gram45 : Tree 12 := .close 69 0x8243824084ba8475b8a4b85484538541b4a0b46084ba8574b854b0548541b4a084baa0b9b895b0958475a9748574a054985380428541b960b46084bab895a784a5748574b054b960b46084bab895b095a784b054b960b46084bab895b095b054b960b460b095b054b043b9a69754b35498538571827195416490b4957154425395439143904343514051
private theorem box22839_12_gram45_checked : box22839_12_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram45_run (by decide +kernel)

def box22839_12_gram41 : Tree 12 := .split 10 0x75323210a5872153a04375324351325021505310 4 5 (109240412683124) box22839_12_gram42 box22839_12_gram45
private theorem box22839_12_gram41_checked : box22839_12_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram41_run box22839_12_gram41_left_eq box22839_12_gram41_right_eq box22839_12_gram42_checked box22839_12_gram45_checked

def box22839_12_gram35 : Tree 12 := .split 0 0x0 0 5 (200047280141615) box22839_12_gram36 box22839_12_gram41
private theorem box22839_12_gram35_checked : box22839_12_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram35_run box22839_12_gram35_left_eq box22839_12_gram35_right_eq box22839_12_gram36_checked box22839_12_gram41_checked

def box22839_12_gram29 : Tree 12 := .split 3 0xa58764904051 4 5 (104001226337967) box22839_12_gram30 box22839_12_gram35
private theorem box22839_12_gram29_checked : box22839_12_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram29_run box22839_12_gram29_left_eq box22839_12_gram29_right_eq box22839_12_gram30_checked box22839_12_gram35_checked

def box22839_12_gram23 : Tree 12 := .split 0 0x0 0 5 (191504010354591) box22839_12_gram24 box22839_12_gram29
theorem box22839_12_gram23_checked : box22839_12_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram23_run box22839_12_gram23_left_eq box22839_12_gram23_right_eq box22839_12_gram24_checked box22839_12_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
