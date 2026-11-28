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
private def box22839_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram11_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_15_gram23_run0 : Option (Grid 12) := box22839_15_gram23_run0Rows.map Grid.ofRows
private theorem box22839_15_gram23_run0_eq : (box22839_15_gram11_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_15_gram23_run0 := by decide +kernel

private theorem box22839_15_gram23_run : box22839_15_gram11_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_15_gram23_run0 :=
  box22839_15_gram23_run0_eq

private def box22839_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram23_run0 0 0 0 5 (195563377377153) false).map Grid.toRows)
private def box22839_15_gram23_left : Option (Grid 12) := box22839_15_gram23_leftRows.map Grid.ofRows
private theorem box22839_15_gram23_left_eq : splitChild? row22839Orientation.signs box22839_15_gram23_run0 0 0 0 5 (195563377377153) false = box22839_15_gram23_left := by decide +kernel

private def box22839_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram23_run0 0 0 0 5 (195563377377153) true).map Grid.toRows)
private def box22839_15_gram23_right : Option (Grid 12) := box22839_15_gram23_rightRows.map Grid.ofRows
private theorem box22839_15_gram23_right_eq : splitChild? row22839Orientation.signs box22839_15_gram23_run0 0 0 0 5 (195563377377153) true = box22839_15_gram23_right := by decide +kernel

private def box22839_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram23_left.bind (run row22839Orientation.signs 9 0x753264903210605273518531215065405310))).map Grid.toRows)
private def box22839_15_gram24_run0 : Option (Grid 12) := box22839_15_gram24_run0Rows.map Grid.ofRows
private theorem box22839_15_gram24_run0_eq : (box22839_15_gram23_left.bind (run row22839Orientation.signs 9 0x753264903210605273518531215065405310)) = box22839_15_gram24_run0 := by decide +kernel

private theorem box22839_15_gram24_run : box22839_15_gram23_left.bind (run row22839Orientation.signs 9 0x753264903210605273518531215065405310) = box22839_15_gram24_run0 :=
  box22839_15_gram24_run0_eq

private def box22839_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram24_run0 0 0 4 5 (100908574311821) false).map Grid.toRows)
private def box22839_15_gram24_left : Option (Grid 12) := box22839_15_gram24_leftRows.map Grid.ofRows
private theorem box22839_15_gram24_left_eq : splitChild? row22839Orientation.signs box22839_15_gram24_run0 0 0 4 5 (100908574311821) false = box22839_15_gram24_left := by decide +kernel

private def box22839_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram24_run0 0 0 4 5 (100908574311821) true).map Grid.toRows)
private def box22839_15_gram24_right : Option (Grid 12) := box22839_15_gram24_rightRows.map Grid.ofRows
private theorem box22839_15_gram24_right_eq : splitChild? row22839Orientation.signs box22839_15_gram24_run0 0 0 4 5 (100908574311821) true = box22839_15_gram24_right := by decide +kernel

private def box22839_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram24_left.bind (run row22839Orientation.signs 32 0x21b5b275b175217575b471b4b7a4b264b754b15464b0b460b296b4a5a5b4b054b460b940b4a5a5b4b054b4a5a5b4b460b475b7a4b754b054b4a06490b460b0546052b4a0b4606540b795b0546052b4a0b960b4606540b7a8b854b054b4a0b460b0546490b460b0546052b4606540b9a6b054a0549753b0626490b4608475b265a574845392534253a743605243514051425095406540))).map Grid.toRows)
private def box22839_15_gram25_run0 : Option (Grid 12) := box22839_15_gram25_run0Rows.map Grid.ofRows
private theorem box22839_15_gram25_run0_eq : (box22839_15_gram24_left.bind (run row22839Orientation.signs 32 0x21b5b275b175217575b471b4b7a4b264b754b15464b0b460b296b4a5a5b4b054b460b940b4a5a5b4b054b4a5a5b4b460b475b7a4b754b054b4a06490b460b0546052b4a0b4606540b795b0546052b4a0b960b4606540b7a8b854b054b4a0b460b0546490b460b0546052b4606540b9a6b054a0549753b0626490b4608475b265a574845392534253a743605243514051425095406540)) = box22839_15_gram25_run0 := by decide +kernel

private def box22839_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram25_run0.bind (run row22839Orientation.signs 32 0x21b5b275b175217575b471b4b7a4b264b754b15464b0b460b296b4a5a5b4b054b460b940b4a5a5b4b054b4a5a5b4b460b475b7a4b754b054b4a06490b460b0546052b4a0b4606540b795b0546052b4a0b960b4606540))).map Grid.toRows)
private def box22839_15_gram25_run32 : Option (Grid 12) := box22839_15_gram25_run32Rows.map Grid.ofRows
private theorem box22839_15_gram25_run32_eq : (box22839_15_gram25_run0.bind (run row22839Orientation.signs 32 0x21b5b275b175217575b471b4b7a4b264b754b15464b0b460b296b4a5a5b4b054b460b940b4a5a5b4b054b4a5a5b4b460b475b7a4b754b054b4a06490b460b0546052b4a0b4606540b795b0546052b4a0b960b4606540)) = box22839_15_gram25_run32 := by decide +kernel

private def box22839_15_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram25_run32.bind (run row22839Orientation.signs 11 0x21b5b275b175217575b471b4b7a4b264b754b15464b0))).map Grid.toRows)
private def box22839_15_gram25_run64 : Option (Grid 12) := box22839_15_gram25_run64Rows.map Grid.ofRows
private theorem box22839_15_gram25_run64_eq : (box22839_15_gram25_run32.bind (run row22839Orientation.signs 11 0x21b5b275b175217575b471b4b7a4b264b754b15464b0)) = box22839_15_gram25_run64 := by decide +kernel

private theorem box22839_15_gram25_run : box22839_15_gram24_left.bind (run row22839Orientation.signs 75 0x21b5b275b175217575b471b4b7a4b264b754b15464b0b460b296b4a5a5b4b054b460b940b4a5a5b4b054b4a5a5b4b460b475b7a4b754b054b4a06490b460b0546052b4a0b4606540b795b0546052b4a0b960b4606540b7a8b854b054b4a0b460b0546490b460b0546052b4606540b9a6b054a0549753b0626490b4608475b265a574845392534253a743605243514051425095406540) = box22839_15_gram25_run64 :=
  run_from_eq row22839Orientation.signs 32 43 0x21b5b275b175217575b471b4b7a4b264b754b15464b0b460b296b4a5a5b4b054b460b940b4a5a5b4b054b4a5a5b4b460b475b7a4b754b054b4a06490b460b0546052b4a0b4606540b795b0546052b4a0b960b4606540b7a8b854b054b4a0b460b0546490b460b0546052b4606540b9a6b054a0549753b0626490b4608475b265a574845392534253a743605243514051425095406540 box22839_15_gram25_run0_eq (run_from_eq row22839Orientation.signs 32 11 0x21b5b275b175217575b471b4b7a4b264b754b15464b0b460b296b4a5a5b4b054b460b940b4a5a5b4b054b4a5a5b4b460b475b7a4b754b054b4a06490b460b0546052b4a0b4606540b795b0546052b4a0b960b4606540 box22839_15_gram25_run32_eq (box22839_15_gram25_run64_eq))

def box22839_15_gram25 : Tree 12 := .close 75 0x21b5b275b175217575b471b4b7a4b264b754b15464b0b460b296b4a5a5b4b054b460b940b4a5a5b4b054b4a5a5b4b460b475b7a4b754b054b4a06490b460b0546052b4a0b4606540b795b0546052b4a0b960b4606540b7a8b854b054b4a0b460b0546490b460b0546052b4606540b9a6b054a0549753b0626490b4608475b265a574845392534253a743605243514051425095406540
private theorem box22839_15_gram25_checked : box22839_15_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram25_run (by decide +kernel)

private def box22839_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram24_right.bind (run row22839Orientation.signs 10 0xb054b460b054b460b062b9a6b2656540a5744051))).map Grid.toRows)
private def box22839_15_gram26_run0 : Option (Grid 12) := box22839_15_gram26_run0Rows.map Grid.ofRows
private theorem box22839_15_gram26_run0_eq : (box22839_15_gram24_right.bind (run row22839Orientation.signs 10 0xb054b460b054b460b062b9a6b2656540a5744051)) = box22839_15_gram26_run0 := by decide +kernel

private theorem box22839_15_gram26_run : box22839_15_gram24_right.bind (run row22839Orientation.signs 10 0xb054b460b054b460b062b9a6b2656540a5744051) = box22839_15_gram26_run0 :=
  box22839_15_gram26_run0_eq

private def box22839_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram26_run0 0 0 0 5 (188495637241010) false).map Grid.toRows)
private def box22839_15_gram26_left : Option (Grid 12) := box22839_15_gram26_leftRows.map Grid.ofRows
private theorem box22839_15_gram26_left_eq : splitChild? row22839Orientation.signs box22839_15_gram26_run0 0 0 0 5 (188495637241010) false = box22839_15_gram26_left := by decide +kernel

private def box22839_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram26_run0 0 0 0 5 (188495637241010) true).map Grid.toRows)
private def box22839_15_gram26_right : Option (Grid 12) := box22839_15_gram26_rightRows.map Grid.ofRows
private theorem box22839_15_gram26_right_eq : splitChild? row22839Orientation.signs box22839_15_gram26_run0 0 0 0 5 (188495637241010) true = box22839_15_gram26_right := by decide +kernel

private def box22839_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram26_left.bind (run row22839Orientation.signs 32 0xb56464936352435164b065ba54baa5b9a6b5b4a5a5b4b054b4a0b960b460a6406540a974a574a754b054a054975360527532b4a06490b4609540654032107385a574b054a05460527532735140518531b4603250215065405310))).map Grid.toRows)
private def box22839_15_gram27_run0 : Option (Grid 12) := box22839_15_gram27_run0Rows.map Grid.ofRows
private theorem box22839_15_gram27_run0_eq : (box22839_15_gram26_left.bind (run row22839Orientation.signs 32 0xb56464936352435164b065ba54baa5b9a6b5b4a5a5b4b054b4a0b960b460a6406540a974a574a754b054a054975360527532b4a06490b4609540654032107385a574b054a05460527532735140518531b4603250215065405310)) = box22839_15_gram27_run0 := by decide +kernel

private def box22839_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram27_run0.bind (run row22839Orientation.signs 13 0xb56464936352435164b065ba54baa5b9a6b5b4a5a5b4b054b4a0))).map Grid.toRows)
private def box22839_15_gram27_run32 : Option (Grid 12) := box22839_15_gram27_run32Rows.map Grid.ofRows
private theorem box22839_15_gram27_run32_eq : (box22839_15_gram27_run0.bind (run row22839Orientation.signs 13 0xb56464936352435164b065ba54baa5b9a6b5b4a5a5b4b054b4a0)) = box22839_15_gram27_run32 := by decide +kernel

private theorem box22839_15_gram27_run : box22839_15_gram26_left.bind (run row22839Orientation.signs 45 0xb56464936352435164b065ba54baa5b9a6b5b4a5a5b4b054b4a0b960b460a6406540a974a574a754b054a054975360527532b4a06490b4609540654032107385a574b054a05460527532735140518531b4603250215065405310) = box22839_15_gram27_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0xb56464936352435164b065ba54baa5b9a6b5b4a5a5b4b054b4a0b960b460a6406540a974a574a754b054a054975360527532b4a06490b4609540654032107385a574b054a05460527532735140518531b4603250215065405310 box22839_15_gram27_run0_eq (box22839_15_gram27_run32_eq)

def box22839_15_gram27 : Tree 12 := .close 45 0xb56464936352435164b065ba54baa5b9a6b5b4a5a5b4b054b4a0b960b460a6406540a974a574a754b054a054975360527532b4a06490b4609540654032107385a574b054a05460527532735140518531b4603250215065405310
private theorem box22839_15_gram27_checked : box22839_15_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram27_run (by decide +kernel)

private def box22839_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram26_right.bind (run row22839Orientation.signs 32 0x87a5a785a5b485b4b8a4b8548541b46084ba54bab4a5a5b4b8a4b854b054b4a06490b46084bab854b054a0546052b4a0b460654084bab8958475a574b054a054985375328571b4a06490b960b46095403210a5747154b054a05460527532735140518531b4603250215065405310))).map Grid.toRows)
private def box22839_15_gram28_run0 : Option (Grid 12) := box22839_15_gram28_run0Rows.map Grid.ofRows
private theorem box22839_15_gram28_run0_eq : (box22839_15_gram26_right.bind (run row22839Orientation.signs 32 0x87a5a785a5b485b4b8a4b8548541b46084ba54bab4a5a5b4b8a4b854b054b4a06490b46084bab854b054a0546052b4a0b460654084bab8958475a574b054a054985375328571b4a06490b960b46095403210a5747154b054a05460527532735140518531b4603250215065405310)) = box22839_15_gram28_run0 := by decide +kernel

private def box22839_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram28_run0.bind (run row22839Orientation.signs 23 0x87a5a785a5b485b4b8a4b8548541b46084ba54bab4a5a5b4b8a4b854b054b4a06490b46084bab854b054a0546052))).map Grid.toRows)
private def box22839_15_gram28_run32 : Option (Grid 12) := box22839_15_gram28_run32Rows.map Grid.ofRows
private theorem box22839_15_gram28_run32_eq : (box22839_15_gram28_run0.bind (run row22839Orientation.signs 23 0x87a5a785a5b485b4b8a4b8548541b46084ba54bab4a5a5b4b8a4b854b054b4a06490b46084bab854b054a0546052)) = box22839_15_gram28_run32 := by decide +kernel

private theorem box22839_15_gram28_run : box22839_15_gram26_right.bind (run row22839Orientation.signs 55 0x87a5a785a5b485b4b8a4b8548541b46084ba54bab4a5a5b4b8a4b854b054b4a06490b46084bab854b054a0546052b4a0b460654084bab8958475a574b054a054985375328571b4a06490b960b46095403210a5747154b054a05460527532735140518531b4603250215065405310) = box22839_15_gram28_run32 :=
  run_from_eq row22839Orientation.signs 32 23 0x87a5a785a5b485b4b8a4b8548541b46084ba54bab4a5a5b4b8a4b854b054b4a06490b46084bab854b054a0546052b4a0b460654084bab8958475a574b054a054985375328571b4a06490b960b46095403210a5747154b054a05460527532735140518531b4603250215065405310 box22839_15_gram28_run0_eq (box22839_15_gram28_run32_eq)

def box22839_15_gram28 : Tree 12 := .close 55 0x87a5a785a5b485b4b8a4b8548541b46084ba54bab4a5a5b4b8a4b854b054b4a06490b46084bab854b054a0546052b4a0b460654084bab8958475a574b054a054985375328571b4a06490b960b46095403210a5747154b054a05460527532735140518531b4603250215065405310
private theorem box22839_15_gram28_checked : box22839_15_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram28_run (by decide +kernel)

def box22839_15_gram26 : Tree 12 := .split 10 0xb054b460b054b460b062b9a6b2656540a5744051 0 5 (188495637241010) box22839_15_gram27 box22839_15_gram28
private theorem box22839_15_gram26_checked : box22839_15_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram26_run box22839_15_gram26_left_eq box22839_15_gram26_right_eq box22839_15_gram27_checked box22839_15_gram28_checked

def box22839_15_gram24 : Tree 12 := .split 9 0x753264903210605273518531215065405310 4 5 (100908574311821) box22839_15_gram25 box22839_15_gram26
private theorem box22839_15_gram24_checked : box22839_15_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram24_run box22839_15_gram24_left_eq box22839_15_gram24_right_eq box22839_15_gram25_checked box22839_15_gram26_checked

private theorem box22839_15_gram29_run : box22839_15_gram23_right.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram23_right :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram23_right

private def box22839_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram23_right 0 0 4 5 (100908574311821) false).map Grid.toRows)
private def box22839_15_gram29_left : Option (Grid 12) := box22839_15_gram29_leftRows.map Grid.ofRows
private theorem box22839_15_gram29_left_eq : splitChild? row22839Orientation.signs box22839_15_gram23_right 0 0 4 5 (100908574311821) false = box22839_15_gram29_left := by decide +kernel

private def box22839_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram23_right 0 0 4 5 (100908574311821) true).map Grid.toRows)
private def box22839_15_gram29_right : Option (Grid 12) := box22839_15_gram29_rightRows.map Grid.ofRows
private theorem box22839_15_gram29_right_eq : splitChild? row22839Orientation.signs box22839_15_gram23_right 0 0 4 5 (100908574311821) true = box22839_15_gram29_right := by decide +kernel

private theorem box22839_15_gram30_run : box22839_15_gram29_left.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram29_left :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram29_left

private def box22839_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram29_left 0 0 0 5 (202631117513296) false).map Grid.toRows)
private def box22839_15_gram30_left : Option (Grid 12) := box22839_15_gram30_leftRows.map Grid.ofRows
private theorem box22839_15_gram30_left_eq : splitChild? row22839Orientation.signs box22839_15_gram29_left 0 0 0 5 (202631117513296) false = box22839_15_gram30_left := by decide +kernel

private def box22839_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram29_left 0 0 0 5 (202631117513296) true).map Grid.toRows)
private def box22839_15_gram30_right : Option (Grid 12) := box22839_15_gram30_rightRows.map Grid.ofRows
private theorem box22839_15_gram30_right_eq : splitChild? row22839Orientation.signs box22839_15_gram29_left 0 0 0 5 (202631117513296) true = box22839_15_gram30_right := by decide +kernel

private def box22839_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram30_left.bind (run row22839Orientation.signs 32 0x40b6b4a5a5b4a574b054b46054bab4a5a5b4b054b4a0b460b0546052b4a06490b4606540b0546052b4a0b054b460b054b062b460b265b0626540b265a05460526540a57460527532649065403210a0436052735143514051215065405310))).map Grid.toRows)
private def box22839_15_gram31_run0 : Option (Grid 12) := box22839_15_gram31_run0Rows.map Grid.ofRows
private theorem box22839_15_gram31_run0_eq : (box22839_15_gram30_left.bind (run row22839Orientation.signs 32 0x40b6b4a5a5b4a574b054b46054bab4a5a5b4b054b4a0b460b0546052b4a06490b4606540b0546052b4a0b054b460b054b062b460b265b0626540b265a05460526540a57460527532649065403210a0436052735143514051215065405310)) = box22839_15_gram31_run0 := by decide +kernel

private def box22839_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram31_run0.bind (run row22839Orientation.signs 15 0x40b6b4a5a5b4a574b054b46054bab4a5a5b4b054b4a0b460b0546052b4a0))).map Grid.toRows)
private def box22839_15_gram31_run32 : Option (Grid 12) := box22839_15_gram31_run32Rows.map Grid.ofRows
private theorem box22839_15_gram31_run32_eq : (box22839_15_gram31_run0.bind (run row22839Orientation.signs 15 0x40b6b4a5a5b4a574b054b46054bab4a5a5b4b054b4a0b460b0546052b4a0)) = box22839_15_gram31_run32 := by decide +kernel

private theorem box22839_15_gram31_run : box22839_15_gram30_left.bind (run row22839Orientation.signs 47 0x40b6b4a5a5b4a574b054b46054bab4a5a5b4b054b4a0b460b0546052b4a06490b4606540b0546052b4a0b054b460b054b062b460b265b0626540b265a05460526540a57460527532649065403210a0436052735143514051215065405310) = box22839_15_gram31_run32 :=
  run_from_eq row22839Orientation.signs 32 15 0x40b6b4a5a5b4a574b054b46054bab4a5a5b4b054b4a0b460b0546052b4a06490b4606540b0546052b4a0b054b460b054b062b460b265b0626540b265a05460526540a57460527532649065403210a0436052735143514051215065405310 box22839_15_gram31_run0_eq (box22839_15_gram31_run32_eq)

def box22839_15_gram31 : Tree 12 := .close 47 0x40b6b4a5a5b4a574b054b46054bab4a5a5b4b054b4a0b460b0546052b4a06490b4606540b0546052b4a0b054b460b054b062b460b265b0626540b265a05460526540a57460527532649065403210a0436052735143514051215065405310
private theorem box22839_15_gram31_checked : box22839_15_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram31_run (by decide +kernel)

private def box22839_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram30_right.bind (run row22839Orientation.signs 4 0x7532321021505310))).map Grid.toRows)
private def box22839_15_gram32_run0 : Option (Grid 12) := box22839_15_gram32_run0Rows.map Grid.ofRows
private theorem box22839_15_gram32_run0_eq : (box22839_15_gram30_right.bind (run row22839Orientation.signs 4 0x7532321021505310)) = box22839_15_gram32_run0 := by decide +kernel

private theorem box22839_15_gram32_run : box22839_15_gram30_right.bind (run row22839Orientation.signs 4 0x7532321021505310) = box22839_15_gram32_run0 :=
  box22839_15_gram32_run0_eq

private def box22839_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram32_run0 0 0 4 5 (96111810687897) false).map Grid.toRows)
private def box22839_15_gram32_left : Option (Grid 12) := box22839_15_gram32_leftRows.map Grid.ofRows
private theorem box22839_15_gram32_left_eq : splitChild? row22839Orientation.signs box22839_15_gram32_run0 0 0 4 5 (96111810687897) false = box22839_15_gram32_left := by decide +kernel

private def box22839_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram32_run0 0 0 4 5 (96111810687897) true).map Grid.toRows)
private def box22839_15_gram32_right : Option (Grid 12) := box22839_15_gram32_rightRows.map Grid.ofRows
private theorem box22839_15_gram32_right_eq : splitChild? row22839Orientation.signs box22839_15_gram32_run0 0 0 4 5 (96111810687897) true = box22839_15_gram32_right := by decide +kernel

private def box22839_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram32_left.bind (run row22839Orientation.signs 26 0x65baa5b6a6b5a640654065baa5b6a6b560526490a6406540a5b6a6b560526490a6406540a054605264906540a574904343514051))).map Grid.toRows)
private def box22839_15_gram33_run0 : Option (Grid 12) := box22839_15_gram33_run0Rows.map Grid.ofRows
private theorem box22839_15_gram33_run0_eq : (box22839_15_gram32_left.bind (run row22839Orientation.signs 26 0x65baa5b6a6b5a640654065baa5b6a6b560526490a6406540a5b6a6b560526490a6406540a054605264906540a574904343514051)) = box22839_15_gram33_run0 := by decide +kernel

private theorem box22839_15_gram33_run : box22839_15_gram32_left.bind (run row22839Orientation.signs 26 0x65baa5b6a6b5a640654065baa5b6a6b560526490a6406540a5b6a6b560526490a6406540a054605264906540a574904343514051) = box22839_15_gram33_run0 :=
  box22839_15_gram33_run0_eq

def box22839_15_gram33 : Tree 12 := .close 26 0x65baa5b6a6b5a640654065baa5b6a6b560526490a6406540a5b6a6b560526490a6406540a054605264906540a574904343514051
private theorem box22839_15_gram33_checked : box22839_15_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram33_run (by decide +kernel)

private def box22839_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram32_right.bind (run row22839Orientation.signs 32 0x9064605264b065baa6b5b4a5a5b4b054b4a0b460a6406540b054b4a06490b460b095b054b043605264906540b9a6b354b495a054a6409540a5749543a043904343514051))).map Grid.toRows)
private def box22839_15_gram34_run0 : Option (Grid 12) := box22839_15_gram34_run0Rows.map Grid.ofRows
private theorem box22839_15_gram34_run0_eq : (box22839_15_gram32_right.bind (run row22839Orientation.signs 32 0x9064605264b065baa6b5b4a5a5b4b054b4a0b460a6406540b054b4a06490b460b095b054b043605264906540b9a6b354b495a054a6409540a5749543a043904343514051)) = box22839_15_gram34_run0 := by decide +kernel

private def box22839_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram34_run0.bind (run row22839Orientation.signs 2 0x90646052))).map Grid.toRows)
private def box22839_15_gram34_run32 : Option (Grid 12) := box22839_15_gram34_run32Rows.map Grid.ofRows
private theorem box22839_15_gram34_run32_eq : (box22839_15_gram34_run0.bind (run row22839Orientation.signs 2 0x90646052)) = box22839_15_gram34_run32 := by decide +kernel

private theorem box22839_15_gram34_run : box22839_15_gram32_right.bind (run row22839Orientation.signs 34 0x9064605264b065baa6b5b4a5a5b4b054b4a0b460a6406540b054b4a06490b460b095b054b043605264906540b9a6b354b495a054a6409540a5749543a043904343514051) = box22839_15_gram34_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x9064605264b065baa6b5b4a5a5b4b054b4a0b460a6406540b054b4a06490b460b095b054b043605264906540b9a6b354b495a054a6409540a5749543a043904343514051 box22839_15_gram34_run0_eq (box22839_15_gram34_run32_eq)

def box22839_15_gram34 : Tree 12 := .close 34 0x9064605264b065baa6b5b4a5a5b4b054b4a0b460a6406540b054b4a06490b460b095b054b043605264906540b9a6b354b495a054a6409540a5749543a043904343514051
private theorem box22839_15_gram34_checked : box22839_15_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram34_run (by decide +kernel)

def box22839_15_gram32 : Tree 12 := .split 4 0x7532321021505310 4 5 (96111810687897) box22839_15_gram33 box22839_15_gram34
private theorem box22839_15_gram32_checked : box22839_15_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram32_run box22839_15_gram32_left_eq box22839_15_gram32_right_eq box22839_15_gram33_checked box22839_15_gram34_checked

def box22839_15_gram30 : Tree 12 := .split 0 0x0 0 5 (202631117513296) box22839_15_gram31 box22839_15_gram32
private theorem box22839_15_gram30_checked : box22839_15_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram30_run box22839_15_gram30_left_eq box22839_15_gram30_right_eq box22839_15_gram31_checked box22839_15_gram32_checked

private theorem box22839_15_gram35_run : box22839_15_gram29_right.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram29_right :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram29_right

private def box22839_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram29_right 0 0 0 5 (202631117513296) false).map Grid.toRows)
private def box22839_15_gram35_left : Option (Grid 12) := box22839_15_gram35_leftRows.map Grid.ofRows
private theorem box22839_15_gram35_left_eq : splitChild? row22839Orientation.signs box22839_15_gram29_right 0 0 0 5 (202631117513296) false = box22839_15_gram35_left := by decide +kernel

private def box22839_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram29_right 0 0 0 5 (202631117513296) true).map Grid.toRows)
private def box22839_15_gram35_right : Option (Grid 12) := box22839_15_gram35_rightRows.map Grid.ofRows
private theorem box22839_15_gram35_right_eq : splitChild? row22839Orientation.signs box22839_15_gram29_right 0 0 0 5 (202631117513296) true = box22839_15_gram35_right := by decide +kernel

private def box22839_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram35_left.bind (run row22839Orientation.signs 6 0x753232107351853121505310))).map Grid.toRows)
private def box22839_15_gram36_run0 : Option (Grid 12) := box22839_15_gram36_run0Rows.map Grid.ofRows
private theorem box22839_15_gram36_run0_eq : (box22839_15_gram35_left.bind (run row22839Orientation.signs 6 0x753232107351853121505310)) = box22839_15_gram36_run0 := by decide +kernel

private theorem box22839_15_gram36_run : box22839_15_gram35_left.bind (run row22839Orientation.signs 6 0x753232107351853121505310) = box22839_15_gram36_run0 :=
  box22839_15_gram36_run0_eq

private def box22839_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram36_run0 0 0 4 5 (105705337935745) false).map Grid.toRows)
private def box22839_15_gram36_left : Option (Grid 12) := box22839_15_gram36_leftRows.map Grid.ofRows
private theorem box22839_15_gram36_left_eq : splitChild? row22839Orientation.signs box22839_15_gram36_run0 0 0 4 5 (105705337935745) false = box22839_15_gram36_left := by decide +kernel

private def box22839_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram36_run0 0 0 4 5 (105705337935745) true).map Grid.toRows)
private def box22839_15_gram36_right : Option (Grid 12) := box22839_15_gram36_rightRows.map Grid.ofRows
private theorem box22839_15_gram36_right_eq : splitChild? row22839Orientation.signs box22839_15_gram36_run0 0 0 4 5 (105705337935745) true = box22839_15_gram36_right := by decide +kernel

private def box22839_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram36_left.bind (run row22839Orientation.signs 32 0x40b6b4a5a5b4b05460526490b46065baa6b5b4a5a5b4b0546052b4a0b460a6406540b054b4a06490b460b095b054b0626052b9a6a6b5b265a6406540b495a0546052649095406540a57490436052435140516540))).map Grid.toRows)
private def box22839_15_gram37_run0 : Option (Grid 12) := box22839_15_gram37_run0Rows.map Grid.ofRows
private theorem box22839_15_gram37_run0_eq : (box22839_15_gram36_left.bind (run row22839Orientation.signs 32 0x40b6b4a5a5b4b05460526490b46065baa6b5b4a5a5b4b0546052b4a0b460a6406540b054b4a06490b460b095b054b0626052b9a6a6b5b265a6406540b495a0546052649095406540a57490436052435140516540)) = box22839_15_gram37_run0 := by decide +kernel

private def box22839_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram37_run0.bind (run row22839Orientation.signs 10 0x40b6b4a5a5b4b05460526490b46065baa6b5b4a5))).map Grid.toRows)
private def box22839_15_gram37_run32 : Option (Grid 12) := box22839_15_gram37_run32Rows.map Grid.ofRows
private theorem box22839_15_gram37_run32_eq : (box22839_15_gram37_run0.bind (run row22839Orientation.signs 10 0x40b6b4a5a5b4b05460526490b46065baa6b5b4a5)) = box22839_15_gram37_run32 := by decide +kernel

private theorem box22839_15_gram37_run : box22839_15_gram36_left.bind (run row22839Orientation.signs 42 0x40b6b4a5a5b4b05460526490b46065baa6b5b4a5a5b4b0546052b4a0b460a6406540b054b4a06490b460b095b054b0626052b9a6a6b5b265a6406540b495a0546052649095406540a57490436052435140516540) = box22839_15_gram37_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0x40b6b4a5a5b4b05460526490b46065baa6b5b4a5a5b4b0546052b4a0b460a6406540b054b4a06490b460b095b054b0626052b9a6a6b5b265a6406540b495a0546052649095406540a57490436052435140516540 box22839_15_gram37_run0_eq (box22839_15_gram37_run32_eq)

def box22839_15_gram37 : Tree 12 := .close 42 0x40b6b4a5a5b4b05460526490b46065baa6b5b4a5a5b4b0546052b4a0b460a6406540b054b4a06490b460b095b054b0626052b9a6a6b5b265a6406540b495a0546052649095406540a57490436052435140516540
private theorem box22839_15_gram37_checked : box22839_15_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram37_run (by decide +kernel)

private def box22839_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram36_right.bind (run row22839Orientation.signs 32 0x804343818451803185ba84ba81ba80b4b8a4b854b154a1548541b46084bab4a5a5b4b8a4b854b054b4a0b46084bab854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b9a6b054b0436052b354b495a054985395408475a574435140516540))).map Grid.toRows)
private def box22839_15_gram38_run0 : Option (Grid 12) := box22839_15_gram38_run0Rows.map Grid.ofRows
private theorem box22839_15_gram38_run0_eq : (box22839_15_gram36_right.bind (run row22839Orientation.signs 32 0x804343818451803185ba84ba81ba80b4b8a4b854b154a1548541b46084bab4a5a5b4b8a4b854b054b4a0b46084bab854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b9a6b054b0436052b354b495a054985395408475a574435140516540)) = box22839_15_gram38_run0 := by decide +kernel

private def box22839_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram38_run0.bind (run row22839Orientation.signs 21 0x804343818451803185ba84ba81ba80b4b8a4b854b154a1548541b46084bab4a5a5b4b8a4b854b054b4a0))).map Grid.toRows)
private def box22839_15_gram38_run32 : Option (Grid 12) := box22839_15_gram38_run32Rows.map Grid.ofRows
private theorem box22839_15_gram38_run32_eq : (box22839_15_gram38_run0.bind (run row22839Orientation.signs 21 0x804343818451803185ba84ba81ba80b4b8a4b854b154a1548541b46084bab4a5a5b4b8a4b854b054b4a0)) = box22839_15_gram38_run32 := by decide +kernel

private theorem box22839_15_gram38_run : box22839_15_gram36_right.bind (run row22839Orientation.signs 53 0x804343818451803185ba84ba81ba80b4b8a4b854b154a1548541b46084bab4a5a5b4b8a4b854b054b4a0b46084bab854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b9a6b054b0436052b354b495a054985395408475a574435140516540) = box22839_15_gram38_run32 :=
  run_from_eq row22839Orientation.signs 32 21 0x804343818451803185ba84ba81ba80b4b8a4b854b154a1548541b46084bab4a5a5b4b8a4b854b054b4a0b46084bab854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b9a6b054b0436052b354b495a054985395408475a574435140516540 box22839_15_gram38_run0_eq (box22839_15_gram38_run32_eq)

def box22839_15_gram38 : Tree 12 := .close 53 0x804343818451803185ba84ba81ba80b4b8a4b854b154a1548541b46084bab4a5a5b4b8a4b854b054b4a0b46084bab854b054b4a06490b46084bab895b0546052b4a0b960b4606540b0546490b460b9a6b054b0436052b354b495a054985395408475a574435140516540
private theorem box22839_15_gram38_checked : box22839_15_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram38_run (by decide +kernel)

def box22839_15_gram36 : Tree 12 := .split 6 0x753232107351853121505310 4 5 (105705337935745) box22839_15_gram37 box22839_15_gram38
private theorem box22839_15_gram36_checked : box22839_15_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram36_run box22839_15_gram36_left_eq box22839_15_gram36_right_eq box22839_15_gram37_checked box22839_15_gram38_checked

private def box22839_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram35_right.bind (run row22839Orientation.signs 7 0x75323210b4959543435121505310))).map Grid.toRows)
private def box22839_15_gram39_run0 : Option (Grid 12) := box22839_15_gram39_run0Rows.map Grid.ofRows
private theorem box22839_15_gram39_run0_eq : (box22839_15_gram35_right.bind (run row22839Orientation.signs 7 0x75323210b4959543435121505310)) = box22839_15_gram39_run0 := by decide +kernel

private theorem box22839_15_gram39_run : box22839_15_gram35_right.bind (run row22839Orientation.signs 7 0x75323210b4959543435121505310) = box22839_15_gram39_run0 :=
  box22839_15_gram39_run0_eq

private def box22839_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram39_run0 0 0 4 5 (105705337935745) false).map Grid.toRows)
private def box22839_15_gram39_left : Option (Grid 12) := box22839_15_gram39_leftRows.map Grid.ofRows
private theorem box22839_15_gram39_left_eq : splitChild? row22839Orientation.signs box22839_15_gram39_run0 0 0 4 5 (105705337935745) false = box22839_15_gram39_left := by decide +kernel

private def box22839_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram39_run0 0 0 4 5 (105705337935745) true).map Grid.toRows)
private def box22839_15_gram39_right : Option (Grid 12) := box22839_15_gram39_rightRows.map Grid.ofRows
private theorem box22839_15_gram39_right_eq : splitChild? row22839Orientation.signs box22839_15_gram39_run0 0 0 4 5 (105705337935745) true = box22839_15_gram39_right := by decide +kernel

private def box22839_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram39_left.bind (run row22839Orientation.signs 32 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4b8a4b7a4b854b754b054b271a6b0b960b460b940a94084bab4a5b895b175a5b4a0b4b7a4b954b154b054b4a0b960b460a640b054b4a06490b460b795b095b054b74360526490b960b4606540b095b054b04360526540b354a054985385719231649042509540b9a6a6b5b4958475a57471549753954391439043435140516540))).map Grid.toRows)
private def box22839_15_gram40_run0 : Option (Grid 12) := box22839_15_gram40_run0Rows.map Grid.ofRows
private theorem box22839_15_gram40_run0_eq : (box22839_15_gram39_left.bind (run row22839Orientation.signs 32 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4b8a4b7a4b854b754b054b271a6b0b960b460b940a94084bab4a5b895b175a5b4a0b4b7a4b954b154b054b4a0b960b460a640b054b4a06490b460b795b095b054b74360526490b960b4606540b095b054b04360526540b354a054985385719231649042509540b9a6a6b5b4958475a57471549753954391439043435140516540)) = box22839_15_gram40_run0 := by decide +kernel

private def box22839_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram40_run0.bind (run row22839Orientation.signs 32 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4b8a4b7a4b854b754b054b271a6b0b960b460b940a94084bab4a5b895b175a5b4a0b4b7a4b954b154b054b4a0b960b460a640b054b4a06490b460b795b095b054))).map Grid.toRows)
private def box22839_15_gram40_run32 : Option (Grid 12) := box22839_15_gram40_run32Rows.map Grid.ofRows
private theorem box22839_15_gram40_run32_eq : (box22839_15_gram40_run0.bind (run row22839Orientation.signs 32 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4b8a4b7a4b854b754b054b271a6b0b960b460b940a94084bab4a5b895b175a5b4a0b4b7a4b954b154b054b4a0b960b460a640b054b4a06490b460b795b095b054)) = box22839_15_gram40_run32 := by decide +kernel

private def box22839_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram40_run32.bind (run row22839Orientation.signs 29 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4))).map Grid.toRows)
private def box22839_15_gram40_run64 : Option (Grid 12) := box22839_15_gram40_run64Rows.map Grid.ofRows
private theorem box22839_15_gram40_run64_eq : (box22839_15_gram40_run32.bind (run row22839Orientation.signs 29 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4)) = box22839_15_gram40_run64 := by decide +kernel

private theorem box22839_15_gram40_run : box22839_15_gram39_left.bind (run row22839Orientation.signs 93 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4b8a4b7a4b854b754b054b271a6b0b960b460b940a94084bab4a5b895b175a5b4a0b4b7a4b954b154b054b4a0b960b460a640b054b4a06490b460b795b095b054b74360526490b960b4606540b095b054b04360526540b354a054985385719231649042509540b9a6a6b5b4958475a57471549753954391439043435140516540) = box22839_15_gram40_run64 :=
  run_from_eq row22839Orientation.signs 32 61 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4b8a4b7a4b854b754b054b271a6b0b960b460b940a94084bab4a5b895b175a5b4a0b4b7a4b954b154b054b4a0b960b460a640b054b4a06490b460b795b095b054b74360526490b960b4606540b095b054b04360526540b354a054985385719231649042509540b9a6a6b5b4958475a57471549753954391439043435140516540 box22839_15_gram40_run0_eq (run_from_eq row22839Orientation.signs 32 29 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4b8a4b7a4b854b754b054b271a6b0b960b460b940a94084bab4a5b895b175a5b4a0b4b7a4b954b154b054b4a0b960b460a640b054b4a06490b460b795b095b054 box22839_15_gram40_run32_eq (box22839_15_gram40_run64_eq))

def box22839_15_gram40 : Tree 12 := .close 93 0xa3b6b3a6b37673a5a385a5b485b4b8a4b7a46394a674b354a3548453635276428541a6b064b0b46085ba65ba84baa5b942b7b296b4a5a5b4a0b4b8a4b7a4b854b754b054b271a6b0b960b460b940a94084bab4a5b895b175a5b4a0b4b7a4b954b154b054b4a0b960b460a640b054b4a06490b460b795b095b054b74360526490b960b4606540b095b054b04360526540b354a054985385719231649042509540b9a6a6b5b4958475a57471549753954391439043435140516540
private theorem box22839_15_gram40_checked : box22839_15_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram40_run (by decide +kernel)

private def box22839_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram39_right.bind (run row22839Orientation.signs 32 0x85a4a58484538543854184baa5b98475b8a48574b8548541b4a0b960b460a94084bab8a4b854b054a054b4a0b46084baa5b9b8a4b854b054b4a0b960b460b94084baa974b854a754b054b4a0b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a0549853b04395416490b9a6b4958475a5749754b35495439143904343514051))).map Grid.toRows)
private def box22839_15_gram41_run0 : Option (Grid 12) := box22839_15_gram41_run0Rows.map Grid.ofRows
private theorem box22839_15_gram41_run0_eq : (box22839_15_gram39_right.bind (run row22839Orientation.signs 32 0x85a4a58484538543854184baa5b98475b8a48574b8548541b4a0b960b460a94084bab8a4b854b054a054b4a0b46084baa5b9b8a4b854b054b4a0b960b460b94084baa974b854a754b054b4a0b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a0549853b04395416490b9a6b4958475a5749754b35495439143904343514051)) = box22839_15_gram41_run0 := by decide +kernel

private def box22839_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram41_run0.bind (run row22839Orientation.signs 32 0x85a4a58484538543854184baa5b98475b8a48574b8548541b4a0b960b460a94084bab8a4b854b054a054b4a0b46084baa5b9b8a4b854b054b4a0b960b460b94084baa974b854a754b054b4a0))).map Grid.toRows)
private def box22839_15_gram41_run32 : Option (Grid 12) := box22839_15_gram41_run32Rows.map Grid.ofRows
private theorem box22839_15_gram41_run32_eq : (box22839_15_gram41_run0.bind (run row22839Orientation.signs 32 0x85a4a58484538543854184baa5b98475b8a48574b8548541b4a0b960b460a94084bab8a4b854b054a054b4a0b46084baa5b9b8a4b854b054b4a0b960b460b94084baa974b854a754b054b4a0)) = box22839_15_gram41_run32 := by decide +kernel

private def box22839_15_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram41_run32.bind (run row22839Orientation.signs 6 0x85a4a58484538543854184ba))).map Grid.toRows)
private def box22839_15_gram41_run64 : Option (Grid 12) := box22839_15_gram41_run64Rows.map Grid.ofRows
private theorem box22839_15_gram41_run64_eq : (box22839_15_gram41_run32.bind (run row22839Orientation.signs 6 0x85a4a58484538543854184ba)) = box22839_15_gram41_run64 := by decide +kernel

private theorem box22839_15_gram41_run : box22839_15_gram39_right.bind (run row22839Orientation.signs 70 0x85a4a58484538543854184baa5b98475b8a48574b8548541b4a0b960b460a94084bab8a4b854b054a054b4a0b46084baa5b9b8a4b854b054b4a0b960b460b94084baa974b854a754b054b4a0b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a0549853b04395416490b9a6b4958475a5749754b35495439143904343514051) = box22839_15_gram41_run64 :=
  run_from_eq row22839Orientation.signs 32 38 0x85a4a58484538543854184baa5b98475b8a48574b8548541b4a0b960b460a94084bab8a4b854b054a054b4a0b46084baa5b9b8a4b854b054b4a0b960b460b94084baa974b854a754b054b4a0b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a0549853b04395416490b9a6b4958475a5749754b35495439143904343514051 box22839_15_gram41_run0_eq (run_from_eq row22839Orientation.signs 32 6 0x85a4a58484538543854184baa5b98475b8a48574b8548541b4a0b960b460a94084bab8a4b854b054a054b4a0b46084baa5b9b8a4b854b054b4a0b960b460b94084baa974b854a754b054b4a0 box22839_15_gram41_run32_eq (box22839_15_gram41_run64_eq))

def box22839_15_gram41 : Tree 12 := .close 70 0x85a4a58484538543854184baa5b98475b8a48574b8548541b4a0b960b460a94084bab8a4b854b054a054b4a0b46084baa5b9b8a4b854b054b4a0b960b460b94084baa974b854a754b054b4a0b46084bab895a5b4b054b4a0b960b460b054b4a0b460b095b054b960b460b054a0549853b04395416490b9a6b4958475a5749754b35495439143904343514051
private theorem box22839_15_gram41_checked : box22839_15_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram41_run (by decide +kernel)

def box22839_15_gram39 : Tree 12 := .split 7 0x75323210b4959543435121505310 4 5 (105705337935745) box22839_15_gram40 box22839_15_gram41
private theorem box22839_15_gram39_checked : box22839_15_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram39_run box22839_15_gram39_left_eq box22839_15_gram39_right_eq box22839_15_gram40_checked box22839_15_gram41_checked

def box22839_15_gram35 : Tree 12 := .split 0 0x0 0 5 (202631117513296) box22839_15_gram36 box22839_15_gram39
private theorem box22839_15_gram35_checked : box22839_15_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram35_run box22839_15_gram35_left_eq box22839_15_gram35_right_eq box22839_15_gram36_checked box22839_15_gram39_checked

def box22839_15_gram29 : Tree 12 := .split 0 0x0 4 5 (100908574311821) box22839_15_gram30 box22839_15_gram35
private theorem box22839_15_gram29_checked : box22839_15_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram29_run box22839_15_gram29_left_eq box22839_15_gram29_right_eq box22839_15_gram30_checked box22839_15_gram35_checked

def box22839_15_gram23 : Tree 12 := .split 2 0x64904051 0 5 (195563377377153) box22839_15_gram24 box22839_15_gram29
theorem box22839_15_gram23_checked : box22839_15_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram23_run box22839_15_gram23_left_eq box22839_15_gram23_right_eq box22839_15_gram24_checked box22839_15_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
