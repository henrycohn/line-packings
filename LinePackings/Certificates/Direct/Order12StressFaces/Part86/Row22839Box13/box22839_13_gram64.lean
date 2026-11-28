module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13.Bounds

/-! # Gram checks for row 22839 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram56_right.bind (run row22839Orientation.signs 9 0x753232102153321021533210215332102153))).map Grid.toRows)
private def box22839_13_gram64_run0 : Option (Grid 12) := box22839_13_gram64_run0Rows.map Grid.ofRows
private theorem box22839_13_gram64_run0_eq : (box22839_13_gram56_right.bind (run row22839Orientation.signs 9 0x753232102153321021533210215332102153)) = box22839_13_gram64_run0 := by decide +kernel

private theorem box22839_13_gram64_run : box22839_13_gram56_right.bind (run row22839Orientation.signs 9 0x753232102153321021533210215332102153) = box22839_13_gram64_run0 :=
  box22839_13_gram64_run0_eq

private def box22839_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram64_run0 0 0 4 5 (122356058917445) false).map Grid.toRows)
private def box22839_13_gram64_left : Option (Grid 12) := box22839_13_gram64_leftRows.map Grid.ofRows
private theorem box22839_13_gram64_left_eq : splitChild? row22839Orientation.signs box22839_13_gram64_run0 0 0 4 5 (122356058917445) false = box22839_13_gram64_left := by decide +kernel

private def box22839_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram64_run0 0 0 4 5 (122356058917445) true).map Grid.toRows)
private def box22839_13_gram64_right : Option (Grid 12) := box22839_13_gram64_rightRows.map Grid.ofRows
private theorem box22839_13_gram64_right_eq : splitChild? row22839Orientation.signs box22839_13_gram64_run0 0 0 4 5 (122356058917445) true = box22839_13_gram64_right := by decide +kernel

private def box22839_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram64_left.bind (run row22839Orientation.signs 2 0x85717154))).map Grid.toRows)
private def box22839_13_gram65_run0 : Option (Grid 12) := box22839_13_gram65_run0Rows.map Grid.ofRows
private theorem box22839_13_gram65_run0_eq : (box22839_13_gram64_left.bind (run row22839Orientation.signs 2 0x85717154)) = box22839_13_gram65_run0 := by decide +kernel

private theorem box22839_13_gram65_run : box22839_13_gram64_left.bind (run row22839Orientation.signs 2 0x85717154) = box22839_13_gram65_run0 :=
  box22839_13_gram65_run0_eq

private def box22839_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram65_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22839_13_gram65_left : Option (Grid 12) := box22839_13_gram65_leftRows.map Grid.ofRows
private theorem box22839_13_gram65_left_eq : splitChild? row22839Orientation.signs box22839_13_gram65_run0 0 0 0 5 (200919752232830) false = box22839_13_gram65_left := by decide +kernel

private def box22839_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram65_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22839_13_gram65_right : Option (Grid 12) := box22839_13_gram65_rightRows.map Grid.ofRows
private theorem box22839_13_gram65_right_eq : splitChild? row22839Orientation.signs box22839_13_gram65_run0 0 0 0 5 (200919752232830) true = box22839_13_gram65_right := by decide +kernel

private def box22839_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram65_left.bind (run row22839Orientation.signs 19 0xa58775328571649032107154a743a04360527532735143518051405185313250215065405310))).map Grid.toRows)
private def box22839_13_gram66_run0 : Option (Grid 12) := box22839_13_gram66_run0Rows.map Grid.ofRows
private theorem box22839_13_gram66_run0_eq : (box22839_13_gram65_left.bind (run row22839Orientation.signs 19 0xa58775328571649032107154a743a04360527532735143518051405185313250215065405310)) = box22839_13_gram66_run0 := by decide +kernel

private theorem box22839_13_gram66_run : box22839_13_gram65_left.bind (run row22839Orientation.signs 19 0xa58775328571649032107154a743a04360527532735143518051405185313250215065405310) = box22839_13_gram66_run0 :=
  box22839_13_gram66_run0_eq

private def box22839_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram66_run0 0 0 4 5 (117744795873805) false).map Grid.toRows)
private def box22839_13_gram66_left : Option (Grid 12) := box22839_13_gram66_leftRows.map Grid.ofRows
private theorem box22839_13_gram66_left_eq : splitChild? row22839Orientation.signs box22839_13_gram66_run0 0 0 4 5 (117744795873805) false = box22839_13_gram66_left := by decide +kernel

private def box22839_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram66_run0 0 0 4 5 (117744795873805) true).map Grid.toRows)
private def box22839_13_gram66_right : Option (Grid 12) := box22839_13_gram66_rightRows.map Grid.ofRows
private theorem box22839_13_gram66_right_eq : splitChild? row22839Orientation.signs box22839_13_gram66_run0 0 0 4 5 (117744795873805) true = box22839_13_gram66_right := by decide +kernel

private def box22839_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram66_left.bind (run row22839Orientation.signs 32 0xb48585b4b8a484538541b4a0b46085ba84baa5b9a5b4b8a4a974a574b854b054b4a0b960b46084bab895a784b054a054b4a0b960b46084bab895a574b054a054b960b460b095a784b054b0438430b9a6a6b59754b3549853975380538571b4958475a5747154a743435140519540))).map Grid.toRows)
private def box22839_13_gram67_run0 : Option (Grid 12) := box22839_13_gram67_run0Rows.map Grid.ofRows
private theorem box22839_13_gram67_run0_eq : (box22839_13_gram66_left.bind (run row22839Orientation.signs 32 0xb48585b4b8a484538541b4a0b46085ba84baa5b9a5b4b8a4a974a574b854b054b4a0b960b46084bab895a784b054a054b4a0b960b46084bab895a574b054a054b960b460b095a784b054b0438430b9a6a6b59754b3549853975380538571b4958475a5747154a743435140519540)) = box22839_13_gram67_run0 := by decide +kernel

private def box22839_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram67_run0.bind (run row22839Orientation.signs 23 0xb48585b4b8a484538541b4a0b46085ba84baa5b9a5b4b8a4a974a574b854b054b4a0b960b46084bab895a784b054))).map Grid.toRows)
private def box22839_13_gram67_run32 : Option (Grid 12) := box22839_13_gram67_run32Rows.map Grid.ofRows
private theorem box22839_13_gram67_run32_eq : (box22839_13_gram67_run0.bind (run row22839Orientation.signs 23 0xb48585b4b8a484538541b4a0b46085ba84baa5b9a5b4b8a4a974a574b854b054b4a0b960b46084bab895a784b054)) = box22839_13_gram67_run32 := by decide +kernel

private theorem box22839_13_gram67_run : box22839_13_gram66_left.bind (run row22839Orientation.signs 55 0xb48585b4b8a484538541b4a0b46085ba84baa5b9a5b4b8a4a974a574b854b054b4a0b960b46084bab895a784b054a054b4a0b960b46084bab895a574b054a054b960b460b095a784b054b0438430b9a6a6b59754b3549853975380538571b4958475a5747154a743435140519540) = box22839_13_gram67_run32 :=
  run_from_eq row22839Orientation.signs 32 23 0xb48585b4b8a484538541b4a0b46085ba84baa5b9a5b4b8a4a974a574b854b054b4a0b960b46084bab895a784b054a054b4a0b960b46084bab895a574b054a054b960b460b095a784b054b0438430b9a6a6b59754b3549853975380538571b4958475a5747154a743435140519540 box22839_13_gram67_run0_eq (box22839_13_gram67_run32_eq)

def box22839_13_gram67 : Tree 12 := .close 55 0xb48585b4b8a484538541b4a0b46085ba84baa5b9a5b4b8a4a974a574b854b054b4a0b960b46084bab895a784b054a054b4a0b960b46084bab895a574b054a054b960b460b095a784b054b0438430b9a6a6b59754b3549853975380538571b4958475a5747154a743435140519540
private theorem box22839_13_gram67_checked : box22839_13_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram67_run (by decide +kernel)

private def box22839_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram66_right.bind (run row22839Orientation.signs 32 0x548384538543854184ba8475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b054b460b9a6b0549853b0438571954164909540b4958475b354715495439143904343514051b4609540))).map Grid.toRows)
private def box22839_13_gram68_run0 : Option (Grid 12) := box22839_13_gram68_run0Rows.map Grid.ofRows
private theorem box22839_13_gram68_run0_eq : (box22839_13_gram66_right.bind (run row22839Orientation.signs 32 0x548384538543854184ba8475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b054b460b9a6b0549853b0438571954164909540b4958475b354715495439143904343514051b4609540)) = box22839_13_gram68_run0 := by decide +kernel

private def box22839_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram68_run0.bind (run row22839Orientation.signs 15 0x548384538543854184ba8475b8a48574b8548541b46084bab4a8b8958475))).map Grid.toRows)
private def box22839_13_gram68_run32 : Option (Grid 12) := box22839_13_gram68_run32Rows.map Grid.ofRows
private theorem box22839_13_gram68_run32_eq : (box22839_13_gram68_run0.bind (run row22839Orientation.signs 15 0x548384538543854184ba8475b8a48574b8548541b46084bab4a8b8958475)) = box22839_13_gram68_run32 := by decide +kernel

private theorem box22839_13_gram68_run : box22839_13_gram66_right.bind (run row22839Orientation.signs 47 0x548384538543854184ba8475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b054b460b9a6b0549853b0438571954164909540b4958475b354715495439143904343514051b4609540) = box22839_13_gram68_run32 :=
  run_from_eq row22839Orientation.signs 32 15 0x548384538543854184ba8475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b054b460b9a6b0549853b0438571954164909540b4958475b354715495439143904343514051b4609540 box22839_13_gram68_run0_eq (box22839_13_gram68_run32_eq)

def box22839_13_gram68 : Tree 12 := .close 47 0x548384538543854184ba8475b8a48574b8548541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b054b460b9a6b0549853b0438571954164909540b4958475b354715495439143904343514051b4609540
private theorem box22839_13_gram68_checked : box22839_13_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram68_run (by decide +kernel)

def box22839_13_gram66 : Tree 12 := .split 19 0xa58775328571649032107154a743a04360527532735143518051405185313250215065405310 4 5 (117744795873805) box22839_13_gram67 box22839_13_gram68
private theorem box22839_13_gram66_checked : box22839_13_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram66_run box22839_13_gram66_left_eq box22839_13_gram66_right_eq box22839_13_gram67_checked box22839_13_gram68_checked

private def box22839_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram65_right.bind (run row22839Orientation.signs 10 0x7532b3543210b9a6b49595434351215095405310))).map Grid.toRows)
private def box22839_13_gram69_run0 : Option (Grid 12) := box22839_13_gram69_run0Rows.map Grid.ofRows
private theorem box22839_13_gram69_run0_eq : (box22839_13_gram65_right.bind (run row22839Orientation.signs 10 0x7532b3543210b9a6b49595434351215095405310)) = box22839_13_gram69_run0 := by decide +kernel

private theorem box22839_13_gram69_run : box22839_13_gram65_right.bind (run row22839Orientation.signs 10 0x7532b3543210b9a6b49595434351215095405310) = box22839_13_gram69_run0 :=
  box22839_13_gram69_run0_eq

private def box22839_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram69_run0 0 0 4 5 (117744795873805) false).map Grid.toRows)
private def box22839_13_gram69_left : Option (Grid 12) := box22839_13_gram69_leftRows.map Grid.ofRows
private theorem box22839_13_gram69_left_eq : splitChild? row22839Orientation.signs box22839_13_gram69_run0 0 0 4 5 (117744795873805) false = box22839_13_gram69_left := by decide +kernel

private def box22839_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram69_run0 0 0 4 5 (117744795873805) true).map Grid.toRows)
private def box22839_13_gram69_right : Option (Grid 12) := box22839_13_gram69_rightRows.map Grid.ofRows
private theorem box22839_13_gram69_right_eq : splitChild? row22839Orientation.signs box22839_13_gram69_run0 0 0 4 5 (117744795873805) true = box22839_13_gram69_right := by decide +kernel

private def box22839_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram69_left.bind (run row22839Orientation.signs 32 0xb960b460b095b054b960b460a574b054b460a587b095a784b054b960b46084bab895b054985380328571827195416490b960b460954084757154b0549143b043a043904343514051))).map Grid.toRows)
private def box22839_13_gram70_run0 : Option (Grid 12) := box22839_13_gram70_run0Rows.map Grid.ofRows
private theorem box22839_13_gram70_run0_eq : (box22839_13_gram69_left.bind (run row22839Orientation.signs 32 0xb960b460b095b054b960b460a574b054b460a587b095a784b054b960b46084bab895b054985380328571827195416490b960b460954084757154b0549143b043a043904343514051)) = box22839_13_gram70_run0 := by decide +kernel

private def box22839_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram70_run0.bind (run row22839Orientation.signs 4 0xb960b460b095b054))).map Grid.toRows)
private def box22839_13_gram70_run32 : Option (Grid 12) := box22839_13_gram70_run32Rows.map Grid.ofRows
private theorem box22839_13_gram70_run32_eq : (box22839_13_gram70_run0.bind (run row22839Orientation.signs 4 0xb960b460b095b054)) = box22839_13_gram70_run32 := by decide +kernel

private theorem box22839_13_gram70_run : box22839_13_gram69_left.bind (run row22839Orientation.signs 36 0xb960b460b095b054b960b460a574b054b460a587b095a784b054b960b46084bab895b054985380328571827195416490b960b460954084757154b0549143b043a043904343514051) = box22839_13_gram70_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0xb960b460b095b054b960b460a574b054b460a587b095a784b054b960b46084bab895b054985380328571827195416490b960b460954084757154b0549143b043a043904343514051 box22839_13_gram70_run0_eq (box22839_13_gram70_run32_eq)

private def box22839_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram70_run32 0 0 0 5 (204939869034201) false).map Grid.toRows)
private def box22839_13_gram70_left : Option (Grid 12) := box22839_13_gram70_leftRows.map Grid.ofRows
private theorem box22839_13_gram70_left_eq : splitChild? row22839Orientation.signs box22839_13_gram70_run32 0 0 0 5 (204939869034201) false = box22839_13_gram70_left := by decide +kernel

private def box22839_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram70_run32 0 0 0 5 (204939869034201) true).map Grid.toRows)
private def box22839_13_gram70_right : Option (Grid 12) := box22839_13_gram70_rightRows.map Grid.ofRows
private theorem box22839_13_gram70_right_eq : splitChild? row22839Orientation.signs box22839_13_gram70_run32 0 0 0 5 (204939869034201) true = box22839_13_gram70_right := by decide +kernel

private def box22839_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram70_left.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b85484538541b4a0b46084bab895b8a48574b054a054985385328541b4a06490b960b46095408430321084bab895b095a574b054a05498538053954390436052853275328271735143514051853132502150954065405310))).map Grid.toRows)
private def box22839_13_gram71_run0 : Option (Grid 12) := box22839_13_gram71_run0Rows.map Grid.ofRows
private theorem box22839_13_gram71_run0_eq : (box22839_13_gram70_left.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b85484538541b4a0b46084bab895b8a48574b054a054985385328541b4a06490b960b46095408430321084bab895b095a574b054a05498538053954390436052853275328271735143514051853132502150954065405310)) = box22839_13_gram71_run0 := by decide +kernel

private def box22839_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram71_run0.bind (run row22839Orientation.signs 15 0x84ba8475b8a4b85484538541b4a0b46084bab895b8a48574b054a0549853))).map Grid.toRows)
private def box22839_13_gram71_run32 : Option (Grid 12) := box22839_13_gram71_run32Rows.map Grid.ofRows
private theorem box22839_13_gram71_run32_eq : (box22839_13_gram71_run0.bind (run row22839Orientation.signs 15 0x84ba8475b8a4b85484538541b4a0b46084bab895b8a48574b054a0549853)) = box22839_13_gram71_run32 := by decide +kernel

private theorem box22839_13_gram71_run : box22839_13_gram70_left.bind (run row22839Orientation.signs 47 0x84ba8475b8a4b85484538541b4a0b46084bab895b8a48574b054a054985385328541b4a06490b960b46095408430321084bab895b095a574b054a05498538053954390436052853275328271735143514051853132502150954065405310) = box22839_13_gram71_run32 :=
  run_from_eq row22839Orientation.signs 32 15 0x84ba8475b8a4b85484538541b4a0b46084bab895b8a48574b054a054985385328541b4a06490b960b46095408430321084bab895b095a574b054a05498538053954390436052853275328271735143514051853132502150954065405310 box22839_13_gram71_run0_eq (box22839_13_gram71_run32_eq)

def box22839_13_gram71 : Tree 12 := .close 47 0x84ba8475b8a4b85484538541b4a0b46084bab895b8a48574b054a054985385328541b4a06490b960b46095408430321084bab895b095a574b054a05498538053954390436052853275328271735143514051853132502150954065405310
private theorem box22839_13_gram71_checked : box22839_13_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram70_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram71_run (by decide +kernel)

private def box22839_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram70_right.bind (run row22839Orientation.signs 26 0x82538543824384bab895b8a48541b4a0b960b460321084bab895b095b054a0549853845342539543853282714351325021505310))).map Grid.toRows)
private def box22839_13_gram72_run0 : Option (Grid 12) := box22839_13_gram72_run0Rows.map Grid.ofRows
private theorem box22839_13_gram72_run0_eq : (box22839_13_gram70_right.bind (run row22839Orientation.signs 26 0x82538543824384bab895b8a48541b4a0b960b460321084bab895b095b054a0549853845342539543853282714351325021505310)) = box22839_13_gram72_run0 := by decide +kernel

private theorem box22839_13_gram72_run : box22839_13_gram70_right.bind (run row22839Orientation.signs 26 0x82538543824384bab895b8a48541b4a0b960b460321084bab895b095b054a0549853845342539543853282714351325021505310) = box22839_13_gram72_run0 :=
  box22839_13_gram72_run0_eq

def box22839_13_gram72 : Tree 12 := .close 26 0x82538543824384bab895b8a48541b4a0b960b460321084bab895b095b054a0549853845342539543853282714351325021505310
private theorem box22839_13_gram72_checked : box22839_13_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram72_run (by decide +kernel)

def box22839_13_gram70 : Tree 12 := .split 36 0xb960b460b095b054b960b460a574b054b460a587b095a784b054b960b46084bab895b054985380328571827195416490b960b460954084757154b0549143b043a043904343514051 0 5 (204939869034201) box22839_13_gram71 box22839_13_gram72
private theorem box22839_13_gram70_checked : box22839_13_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram70_run box22839_13_gram70_left_eq box22839_13_gram70_right_eq box22839_13_gram71_checked box22839_13_gram72_checked

private def box22839_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram69_right.bind (run row22839Orientation.signs 28 0xb960b460b095b054b960b460b095b054b960b460b095b054b960b460b054b460b0548032827164909540b49571549543b043904343514051))).map Grid.toRows)
private def box22839_13_gram73_run0 : Option (Grid 12) := box22839_13_gram73_run0Rows.map Grid.ofRows
private theorem box22839_13_gram73_run0_eq : (box22839_13_gram69_right.bind (run row22839Orientation.signs 28 0xb960b460b095b054b960b460b095b054b960b460b095b054b960b460b054b460b0548032827164909540b49571549543b043904343514051)) = box22839_13_gram73_run0 := by decide +kernel

private theorem box22839_13_gram73_run : box22839_13_gram69_right.bind (run row22839Orientation.signs 28 0xb960b460b095b054b960b460b095b054b960b460b095b054b960b460b054b460b0548032827164909540b49571549543b043904343514051) = box22839_13_gram73_run0 :=
  box22839_13_gram73_run0_eq

private def box22839_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram73_run0 0 0 0 5 (204939869034201) false).map Grid.toRows)
private def box22839_13_gram73_left : Option (Grid 12) := box22839_13_gram73_leftRows.map Grid.ofRows
private theorem box22839_13_gram73_left_eq : splitChild? row22839Orientation.signs box22839_13_gram73_run0 0 0 0 5 (204939869034201) false = box22839_13_gram73_left := by decide +kernel

private def box22839_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram73_run0 0 0 0 5 (204939869034201) true).map Grid.toRows)
private def box22839_13_gram73_right : Option (Grid 12) := box22839_13_gram73_rightRows.map Grid.ofRows
private theorem box22839_13_gram73_right_eq : splitChild? row22839Orientation.signs box22839_13_gram73_run0 0 0 0 5 (204939869034201) true = box22839_13_gram73_right := by decide +kernel

private def box22839_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram73_left.bind (run row22839Orientation.signs 32 0x54838543854184bab895b8a485749853853282718541b960b46095408430321084bab8957154b0549853805395439043605285327532827143514051853132502150954065405310))).map Grid.toRows)
private def box22839_13_gram74_run0 : Option (Grid 12) := box22839_13_gram74_run0Rows.map Grid.ofRows
private theorem box22839_13_gram74_run0_eq : (box22839_13_gram73_left.bind (run row22839Orientation.signs 32 0x54838543854184bab895b8a485749853853282718541b960b46095408430321084bab8957154b0549853805395439043605285327532827143514051853132502150954065405310)) = box22839_13_gram74_run0 := by decide +kernel

private def box22839_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram74_run0.bind (run row22839Orientation.signs 4 0x54838543854184ba))).map Grid.toRows)
private def box22839_13_gram74_run32 : Option (Grid 12) := box22839_13_gram74_run32Rows.map Grid.ofRows
private theorem box22839_13_gram74_run32_eq : (box22839_13_gram74_run0.bind (run row22839Orientation.signs 4 0x54838543854184ba)) = box22839_13_gram74_run32 := by decide +kernel

private theorem box22839_13_gram74_run : box22839_13_gram73_left.bind (run row22839Orientation.signs 36 0x54838543854184bab895b8a485749853853282718541b960b46095408430321084bab8957154b0549853805395439043605285327532827143514051853132502150954065405310) = box22839_13_gram74_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x54838543854184bab895b8a485749853853282718541b960b46095408430321084bab8957154b0549853805395439043605285327532827143514051853132502150954065405310 box22839_13_gram74_run0_eq (box22839_13_gram74_run32_eq)

def box22839_13_gram74 : Tree 12 := .close 36 0x54838543854184bab895b8a485749853853282718541b960b46095408430321084bab8957154b0549853805395439043605285327532827143514051853132502150954065405310
private theorem box22839_13_gram74_checked : box22839_13_gram74.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram74_run (by decide +kernel)

private def box22839_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram73_right.bind (run row22839Orientation.signs 26 0x8253854382438541843084bab8958574985342538532b960b460321084bab895b054985395438532827143514051325021505310))).map Grid.toRows)
private def box22839_13_gram75_run0 : Option (Grid 12) := box22839_13_gram75_run0Rows.map Grid.ofRows
private theorem box22839_13_gram75_run0_eq : (box22839_13_gram73_right.bind (run row22839Orientation.signs 26 0x8253854382438541843084bab8958574985342538532b960b460321084bab895b054985395438532827143514051325021505310)) = box22839_13_gram75_run0 := by decide +kernel

private theorem box22839_13_gram75_run : box22839_13_gram73_right.bind (run row22839Orientation.signs 26 0x8253854382438541843084bab8958574985342538532b960b460321084bab895b054985395438532827143514051325021505310) = box22839_13_gram75_run0 :=
  box22839_13_gram75_run0_eq

def box22839_13_gram75 : Tree 12 := .close 26 0x8253854382438541843084bab8958574985342538532b960b460321084bab895b054985395438532827143514051325021505310
private theorem box22839_13_gram75_checked : box22839_13_gram75.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram75_run (by decide +kernel)

def box22839_13_gram73 : Tree 12 := .split 28 0xb960b460b095b054b960b460b095b054b960b460b095b054b960b460b054b460b0548032827164909540b49571549543b043904343514051 0 5 (204939869034201) box22839_13_gram74 box22839_13_gram75
private theorem box22839_13_gram73_checked : box22839_13_gram73.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram73_run box22839_13_gram73_left_eq box22839_13_gram73_right_eq box22839_13_gram74_checked box22839_13_gram75_checked

def box22839_13_gram69 : Tree 12 := .split 10 0x7532b3543210b9a6b49595434351215095405310 4 5 (117744795873805) box22839_13_gram70 box22839_13_gram73
private theorem box22839_13_gram69_checked : box22839_13_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram69_run box22839_13_gram69_left_eq box22839_13_gram69_right_eq box22839_13_gram70_checked box22839_13_gram73_checked

def box22839_13_gram65 : Tree 12 := .split 2 0x85717154 0 5 (200919752232830) box22839_13_gram66 box22839_13_gram69
private theorem box22839_13_gram65_checked : box22839_13_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram65_run box22839_13_gram65_left_eq box22839_13_gram65_right_eq box22839_13_gram66_checked box22839_13_gram69_checked

private def box22839_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram64_right.bind (run row22839Orientation.signs 2 0x9541a154))).map Grid.toRows)
private def box22839_13_gram76_run0 : Option (Grid 12) := box22839_13_gram76_run0Rows.map Grid.ofRows
private theorem box22839_13_gram76_run0_eq : (box22839_13_gram64_right.bind (run row22839Orientation.signs 2 0x9541a154)) = box22839_13_gram76_run0 := by decide +kernel

private theorem box22839_13_gram76_run : box22839_13_gram64_right.bind (run row22839Orientation.signs 2 0x9541a154) = box22839_13_gram76_run0 :=
  box22839_13_gram76_run0_eq

private def box22839_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram76_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22839_13_gram76_left : Option (Grid 12) := box22839_13_gram76_leftRows.map Grid.ofRows
private theorem box22839_13_gram76_left_eq : splitChild? row22839Orientation.signs box22839_13_gram76_run0 0 0 0 5 (200919752232830) false = box22839_13_gram76_left := by decide +kernel

private def box22839_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram76_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22839_13_gram76_right : Option (Grid 12) := box22839_13_gram76_rightRows.map Grid.ofRows
private theorem box22839_13_gram76_right_eq : splitChild? row22839Orientation.signs box22839_13_gram76_run0 0 0 0 5 (200919752232830) true = box22839_13_gram76_right := by decide +kernel

private def box22839_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram76_left.bind (run row22839Orientation.signs 17 0xb354b460b9a6b043a640b354a0416490605275327351435140518531325065405310))).map Grid.toRows)
private def box22839_13_gram77_run0 : Option (Grid 12) := box22839_13_gram77_run0Rows.map Grid.ofRows
private theorem box22839_13_gram77_run0_eq : (box22839_13_gram76_left.bind (run row22839Orientation.signs 17 0xb354b460b9a6b043a640b354a0416490605275327351435140518531325065405310)) = box22839_13_gram77_run0 := by decide +kernel

private theorem box22839_13_gram77_run : box22839_13_gram76_left.bind (run row22839Orientation.signs 17 0xb354b460b9a6b043a640b354a0416490605275327351435140518531325065405310) = box22839_13_gram77_run0 :=
  box22839_13_gram77_run0_eq

private def box22839_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram77_run0 0 0 4 5 (126967321961085) false).map Grid.toRows)
private def box22839_13_gram77_left : Option (Grid 12) := box22839_13_gram77_leftRows.map Grid.ofRows
private theorem box22839_13_gram77_left_eq : splitChild? row22839Orientation.signs box22839_13_gram77_run0 0 0 4 5 (126967321961085) false = box22839_13_gram77_left := by decide +kernel

private def box22839_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram77_run0 0 0 4 5 (126967321961085) true).map Grid.toRows)
private def box22839_13_gram77_right : Option (Grid 12) := box22839_13_gram77_rightRows.map Grid.ofRows
private theorem box22839_13_gram77_right_eq : splitChild? row22839Orientation.signs box22839_13_gram77_run0 0 0 4 5 (126967321961085) true = box22839_13_gram77_right := by decide +kernel

private def box22839_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram77_left.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b854854184bab4a8b8958475b8a485748541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540))).map Grid.toRows)
private def box22839_13_gram78_run0 : Option (Grid 12) := box22839_13_gram78_run0Rows.map Grid.ofRows
private theorem box22839_13_gram78_run0_eq : (box22839_13_gram77_left.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b854854184bab4a8b8958475b8a485748541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540)) = box22839_13_gram78_run0 := by decide +kernel

private def box22839_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram78_run0.bind (run row22839Orientation.signs 4 0x84ba8475b8a4b854))).map Grid.toRows)
private def box22839_13_gram78_run32 : Option (Grid 12) := box22839_13_gram78_run32Rows.map Grid.ofRows
private theorem box22839_13_gram78_run32_eq : (box22839_13_gram78_run0.bind (run row22839Orientation.signs 4 0x84ba8475b8a4b854)) = box22839_13_gram78_run32 := by decide +kernel

private theorem box22839_13_gram78_run : box22839_13_gram77_left.bind (run row22839Orientation.signs 36 0x84ba8475b8a4b854854184bab4a8b8958475b8a485748541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540) = box22839_13_gram78_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x84ba8475b8a4b854854184bab4a8b8958475b8a485748541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540 box22839_13_gram78_run0_eq (box22839_13_gram78_run32_eq)

def box22839_13_gram78 : Tree 12 := .close 36 0x84ba8475b8a4b854854184bab4a8b8958475b8a485748541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540
private theorem box22839_13_gram78_checked : box22839_13_gram78.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram78_run (by decide +kernel)

private def box22839_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram77_right.bind (run row22839Orientation.signs 32 0x804384ba8475b8a4b854805384518541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540))).map Grid.toRows)
private def box22839_13_gram79_run0 : Option (Grid 12) := box22839_13_gram79_run0Rows.map Grid.ofRows
private theorem box22839_13_gram79_run0_eq : (box22839_13_gram77_right.bind (run row22839Orientation.signs 32 0x804384ba8475b8a4b854805384518541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540)) = box22839_13_gram79_run0 := by decide +kernel

private def box22839_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram79_run0.bind (run row22839Orientation.signs 9 0x804384ba8475b8a4b854805384518541b460))).map Grid.toRows)
private def box22839_13_gram79_run32 : Option (Grid 12) := box22839_13_gram79_run32Rows.map Grid.ofRows
private theorem box22839_13_gram79_run32_eq : (box22839_13_gram79_run0.bind (run row22839Orientation.signs 9 0x804384ba8475b8a4b854805384518541b460)) = box22839_13_gram79_run32 := by decide +kernel

private theorem box22839_13_gram79_run : box22839_13_gram77_right.bind (run row22839Orientation.signs 41 0x804384ba8475b8a4b854805384518541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540) = box22839_13_gram79_run32 :=
  run_from_eq row22839Orientation.signs 32 9 0x804384ba8475b8a4b854805384518541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540 box22839_13_gram79_run0_eq (box22839_13_gram79_run32_eq)

def box22839_13_gram79 : Tree 12 := .close 41 0x804384ba8475b8a4b854805384518541b46084bab4a8b8958475b8a48574b0548541b960b46084bab895b054b960b460b0549853857195416490b4609540b09584757154b0549143b0439043435140519540
private theorem box22839_13_gram79_checked : box22839_13_gram79.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram79_run (by decide +kernel)

def box22839_13_gram77 : Tree 12 := .split 17 0xb354b460b9a6b043a640b354a0416490605275327351435140518531325065405310 4 5 (126967321961085) box22839_13_gram78 box22839_13_gram79
private theorem box22839_13_gram77_checked : box22839_13_gram77.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram77_run box22839_13_gram77_left_eq box22839_13_gram77_right_eq box22839_13_gram78_checked box22839_13_gram79_checked

private def box22839_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram76_right.bind (run row22839Orientation.signs 24 0xb095b054b960b460b054b460b054b0433210b9a6b35421537532a04164903210b4959543914390434351405121505310))).map Grid.toRows)
private def box22839_13_gram80_run0 : Option (Grid 12) := box22839_13_gram80_run0Rows.map Grid.ofRows
private theorem box22839_13_gram80_run0_eq : (box22839_13_gram76_right.bind (run row22839Orientation.signs 24 0xb095b054b960b460b054b460b054b0433210b9a6b35421537532a04164903210b4959543914390434351405121505310)) = box22839_13_gram80_run0 := by decide +kernel

private theorem box22839_13_gram80_run : box22839_13_gram76_right.bind (run row22839Orientation.signs 24 0xb095b054b960b460b054b460b054b0433210b9a6b35421537532a04164903210b4959543914390434351405121505310) = box22839_13_gram80_run0 :=
  box22839_13_gram80_run0_eq

private def box22839_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram80_run0 0 0 4 5 (126967321961085) false).map Grid.toRows)
private def box22839_13_gram80_left : Option (Grid 12) := box22839_13_gram80_leftRows.map Grid.ofRows
private theorem box22839_13_gram80_left_eq : splitChild? row22839Orientation.signs box22839_13_gram80_run0 0 0 4 5 (126967321961085) false = box22839_13_gram80_left := by decide +kernel

private def box22839_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram80_run0 0 0 4 5 (126967321961085) true).map Grid.toRows)
private def box22839_13_gram80_right : Option (Grid 12) := box22839_13_gram80_rightRows.map Grid.ofRows
private theorem box22839_13_gram80_right_eq : splitChild? row22839Orientation.signs box22839_13_gram80_run0 0 0 4 5 (126967321961085) true = box22839_13_gram80_right := by decide +kernel

private def box22839_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram80_left.bind (run row22839Orientation.signs 32 0x84bab8959785a7848574985384bab8958574985384bab89585749853b960b46084bab895b0958574b054b960b46084bab895b095b0549853b960b460a054a587b095a784b05485716490b960b46084bab895b0958095847597547154b054985395439043435140519541b960b460))).map Grid.toRows)
private def box22839_13_gram81_run0 : Option (Grid 12) := box22839_13_gram81_run0Rows.map Grid.ofRows
private theorem box22839_13_gram81_run0_eq : (box22839_13_gram80_left.bind (run row22839Orientation.signs 32 0x84bab8959785a7848574985384bab8958574985384bab89585749853b960b46084bab895b0958574b054b960b46084bab895b095b0549853b960b460a054a587b095a784b05485716490b960b46084bab895b0958095847597547154b054985395439043435140519541b960b460)) = box22839_13_gram81_run0 := by decide +kernel

private def box22839_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram81_run0.bind (run row22839Orientation.signs 23 0x84bab8959785a7848574985384bab8958574985384bab89585749853b960b46084bab895b0958574b054b960b460))).map Grid.toRows)
private def box22839_13_gram81_run32 : Option (Grid 12) := box22839_13_gram81_run32Rows.map Grid.ofRows
private theorem box22839_13_gram81_run32_eq : (box22839_13_gram81_run0.bind (run row22839Orientation.signs 23 0x84bab8959785a7848574985384bab8958574985384bab89585749853b960b46084bab895b0958574b054b960b460)) = box22839_13_gram81_run32 := by decide +kernel

private theorem box22839_13_gram81_run : box22839_13_gram80_left.bind (run row22839Orientation.signs 55 0x84bab8959785a7848574985384bab8958574985384bab89585749853b960b46084bab895b0958574b054b960b46084bab895b095b0549853b960b460a054a587b095a784b05485716490b960b46084bab895b0958095847597547154b054985395439043435140519541b960b460) = box22839_13_gram81_run32 :=
  run_from_eq row22839Orientation.signs 32 23 0x84bab8959785a7848574985384bab8958574985384bab89585749853b960b46084bab895b0958574b054b960b46084bab895b095b0549853b960b460a054a587b095a784b05485716490b960b46084bab895b0958095847597547154b054985395439043435140519541b960b460 box22839_13_gram81_run0_eq (box22839_13_gram81_run32_eq)

private def box22839_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram81_run32 0 0 0 5 (204939869034201) false).map Grid.toRows)
private def box22839_13_gram81_left : Option (Grid 12) := box22839_13_gram81_leftRows.map Grid.ofRows
private theorem box22839_13_gram81_left_eq : splitChild? row22839Orientation.signs box22839_13_gram81_run32 0 0 0 5 (204939869034201) false = box22839_13_gram81_left := by decide +kernel

private def box22839_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram81_run32 0 0 0 5 (204939869034201) true).map Grid.toRows)
private def box22839_13_gram81_right : Option (Grid 12) := box22839_13_gram81_rightRows.map Grid.ofRows
private theorem box22839_13_gram81_right_eq : splitChild? row22839Orientation.signs box22839_13_gram81_run32 0 0 0 5 (204939869034201) true = box22839_13_gram81_right := by decide +kernel

private def box22839_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram81_left.bind (run row22839Orientation.signs 31 0x825385438243854184bab85482718541b4a0b4608430321084baa098b895b095a974b0549853425380539543904360524351405185312150954065405310))).map Grid.toRows)
private def box22839_13_gram82_run0 : Option (Grid 12) := box22839_13_gram82_run0Rows.map Grid.ofRows
private theorem box22839_13_gram82_run0_eq : (box22839_13_gram81_left.bind (run row22839Orientation.signs 31 0x825385438243854184bab85482718541b4a0b4608430321084baa098b895b095a974b0549853425380539543904360524351405185312150954065405310)) = box22839_13_gram82_run0 := by decide +kernel

private theorem box22839_13_gram82_run : box22839_13_gram81_left.bind (run row22839Orientation.signs 31 0x825385438243854184bab85482718541b4a0b4608430321084baa098b895b095a974b0549853425380539543904360524351405185312150954065405310) = box22839_13_gram82_run0 :=
  box22839_13_gram82_run0_eq

def box22839_13_gram82 : Tree 12 := .close 31 0x825385438243854184bab85482718541b4a0b4608430321084baa098b895b095a974b0549853425380539543904360524351405185312150954065405310
private theorem box22839_13_gram82_checked : box22839_13_gram82.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box22839_13_gram82_run (by decide +kernel)

private def box22839_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram81_right.bind (run row22839Orientation.signs 32 0x85438541843085ba84baa5b9a5b4b8a4a584a974b854805385328271b4a0b960b4608430321084baa098b895b0959785a784a9747154b0549853845380539543904385327532827143514051325021505310))).map Grid.toRows)
private def box22839_13_gram83_run0 : Option (Grid 12) := box22839_13_gram83_run0Rows.map Grid.ofRows
private theorem box22839_13_gram83_run0_eq : (box22839_13_gram81_right.bind (run row22839Orientation.signs 32 0x85438541843085ba84baa5b9a5b4b8a4a584a974b854805385328271b4a0b960b4608430321084baa098b895b0959785a784a9747154b0549853845380539543904385327532827143514051325021505310)) = box22839_13_gram83_run0 := by decide +kernel

private def box22839_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram83_run0.bind (run row22839Orientation.signs 9 0x85438541843085ba84baa5b9a5b4b8a4a584))).map Grid.toRows)
private def box22839_13_gram83_run32 : Option (Grid 12) := box22839_13_gram83_run32Rows.map Grid.ofRows
private theorem box22839_13_gram83_run32_eq : (box22839_13_gram83_run0.bind (run row22839Orientation.signs 9 0x85438541843085ba84baa5b9a5b4b8a4a584)) = box22839_13_gram83_run32 := by decide +kernel

private theorem box22839_13_gram83_run : box22839_13_gram81_right.bind (run row22839Orientation.signs 41 0x85438541843085ba84baa5b9a5b4b8a4a584a974b854805385328271b4a0b960b4608430321084baa098b895b0959785a784a9747154b0549853845380539543904385327532827143514051325021505310) = box22839_13_gram83_run32 :=
  run_from_eq row22839Orientation.signs 32 9 0x85438541843085ba84baa5b9a5b4b8a4a584a974b854805385328271b4a0b960b4608430321084baa098b895b0959785a784a9747154b0549853845380539543904385327532827143514051325021505310 box22839_13_gram83_run0_eq (box22839_13_gram83_run32_eq)

def box22839_13_gram83 : Tree 12 := .close 41 0x85438541843085ba84baa5b9a5b4b8a4a584a974b854805385328271b4a0b960b4608430321084baa098b895b0959785a784a9747154b0549853845380539543904385327532827143514051325021505310
private theorem box22839_13_gram83_checked : box22839_13_gram83.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram83_run (by decide +kernel)

def box22839_13_gram81 : Tree 12 := .split 55 0x84bab8959785a7848574985384bab8958574985384bab89585749853b960b46084bab895b0958574b054b960b46084bab895b095b0549853b960b460a054a587b095a784b05485716490b960b46084bab895b0958095847597547154b054985395439043435140519541b960b460 0 5 (204939869034201) box22839_13_gram82 box22839_13_gram83
private theorem box22839_13_gram81_checked : box22839_13_gram81.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box22839_13_gram81_run box22839_13_gram81_left_eq box22839_13_gram81_right_eq box22839_13_gram82_checked box22839_13_gram83_checked

private def box22839_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram80_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0b960b46084baa09897858574b854b05498538541b4a0b460843084baa098b895b095a784a9748574b054a0549853805360426490b960b46084baa587b895a7848574b05460426490b960b46084bab895b095809597858475b05498534253604285716490b960b4603240b09597547154b054425395439043435140519541b460))).map Grid.toRows)
private def box22839_13_gram84_run0 : Option (Grid 12) := box22839_13_gram84_run0Rows.map Grid.ofRows
private theorem box22839_13_gram84_run0_eq : (box22839_13_gram80_right.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0b960b46084baa09897858574b854b05498538541b4a0b460843084baa098b895b095a784a9748574b054a0549853805360426490b960b46084baa587b895a7848574b05460426490b960b46084bab895b095809597858475b05498534253604285716490b960b4603240b09597547154b054425395439043435140519541b460)) = box22839_13_gram84_run0 := by decide +kernel

private def box22839_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram84_run0.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0b960b46084baa09897858574b854b05498538541b4a0b460843084baa098b895b095a784a9748574b054a0549853805360426490b960b46084baa587b895a784))).map Grid.toRows)
private def box22839_13_gram84_run32 : Option (Grid 12) := box22839_13_gram84_run32Rows.map Grid.ofRows
private theorem box22839_13_gram84_run32_eq : (box22839_13_gram84_run0.bind (run row22839Orientation.signs 32 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0b960b46084baa09897858574b854b05498538541b4a0b460843084baa098b895b095a784a9748574b054a0549853805360426490b960b46084baa587b895a784)) = box22839_13_gram84_run32 := by decide +kernel

private def box22839_13_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram84_run32.bind (run row22839Orientation.signs 11 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0))).map Grid.toRows)
private def box22839_13_gram84_run64 : Option (Grid 12) := box22839_13_gram84_run64Rows.map Grid.ofRows
private theorem box22839_13_gram84_run64_eq : (box22839_13_gram84_run32.bind (run row22839Orientation.signs 11 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0)) = box22839_13_gram84_run64 := by decide +kernel

private theorem box22839_13_gram84_run : box22839_13_gram80_right.bind (run row22839Orientation.signs 75 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0b960b46084baa09897858574b854b05498538541b4a0b460843084baa098b895b095a784a9748574b054a0549853805360426490b960b46084baa587b895a7848574b05460426490b960b46084bab895b095809597858475b05498534253604285716490b960b4603240b09597547154b054425395439043435140519541b460) = box22839_13_gram84_run64 :=
  run_from_eq row22839Orientation.signs 32 43 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0b960b46084baa09897858574b854b05498538541b4a0b460843084baa098b895b095a784a9748574b054a0549853805360426490b960b46084baa587b895a7848574b05460426490b960b46084bab895b095809597858475b05498534253604285716490b960b4603240b09597547154b054425395439043435140519541b460 box22839_13_gram84_run0_eq (run_from_eq row22839Orientation.signs 32 11 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0b960b46084baa09897858574b854b05498538541b4a0b460843084baa098b895b095a784a9748574b054a0549853805360426490b960b46084baa587b895a784 box22839_13_gram84_run32_eq (box22839_13_gram84_run64_eq))

def box22839_13_gram84 : Tree 12 := .close 75 0x854185ba84baa5b9b8a4a584a974b85484538541b4a0b960b46084baa09897858574b854b05498538541b4a0b460843084baa098b895b095a784a9748574b054a0549853805360426490b960b46084baa587b895a7848574b05460426490b960b46084bab895b095809597858475b05498534253604285716490b960b4603240b09597547154b054425395439043435140519541b460
private theorem box22839_13_gram84_checked : box22839_13_gram84.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box22839_13_gram84_run (by decide +kernel)

def box22839_13_gram80 : Tree 12 := .split 24 0xb095b054b960b460b054b460b054b0433210b9a6b35421537532a04164903210b4959543914390434351405121505310 4 5 (126967321961085) box22839_13_gram81 box22839_13_gram84
private theorem box22839_13_gram80_checked : box22839_13_gram80.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram80_run box22839_13_gram80_left_eq box22839_13_gram80_right_eq box22839_13_gram81_checked box22839_13_gram84_checked

def box22839_13_gram76 : Tree 12 := .split 2 0x9541a154 0 5 (200919752232830) box22839_13_gram77 box22839_13_gram80
private theorem box22839_13_gram76_checked : box22839_13_gram76.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram76_run box22839_13_gram76_left_eq box22839_13_gram76_right_eq box22839_13_gram77_checked box22839_13_gram80_checked

def box22839_13_gram64 : Tree 12 := .split 9 0x753232102153321021533210215332102153 4 5 (122356058917445) box22839_13_gram65 box22839_13_gram76
theorem box22839_13_gram64_checked : box22839_13_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box22839_13_gram64_run box22839_13_gram64_left_eq box22839_13_gram64_right_eq box22839_13_gram65_checked box22839_13_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
