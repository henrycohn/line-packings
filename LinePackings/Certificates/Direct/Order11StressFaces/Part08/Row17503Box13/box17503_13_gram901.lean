module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram855_right.bind (run row17503Orientation.signs 8 0x619464a961a9a9419031a194a941934191a887a18431))).map Grid.toRows)
private def box17503_13_gram901_run0 : Option (Grid 11) := box17503_13_gram901_run0Rows.map Grid.ofRows
private theorem box17503_13_gram901_run0_eq : (box17503_13_gram855_right.bind (run row17503Orientation.signs 8 0x619464a961a9a9419031a194a941934191a887a18431)) = box17503_13_gram901_run0 := by decide +kernel

private def box17503_13_gram901_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram901_run0.bind (run row17503Orientation.signs 3 0x619464a961a9))).map Grid.toRows)
private def box17503_13_gram901_run8 : Option (Grid 11) := box17503_13_gram901_run8Rows.map Grid.ofRows
private theorem box17503_13_gram901_run8_eq : (box17503_13_gram901_run0.bind (run row17503Orientation.signs 3 0x619464a961a9)) = box17503_13_gram901_run8 := by decide +kernel

private theorem box17503_13_gram901_run : box17503_13_gram855_right.bind (run row17503Orientation.signs 11 0x619464a961a9a9419031a194a941934191a887a18431) = box17503_13_gram901_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a961a9a9419031a194a941934191a887a18431 box17503_13_gram901_run0_eq (box17503_13_gram901_run8_eq)

private def box17503_13_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram901_run8 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram901_left : Option (Grid 11) := box17503_13_gram901_leftRows.map Grid.ofRows
private theorem box17503_13_gram901_left_eq : splitChild? row17503Orientation.signs box17503_13_gram901_run8 0 0 8 10 (-175480232555113) false = box17503_13_gram901_left := by decide +kernel

private def box17503_13_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram901_run8 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram901_right : Option (Grid 11) := box17503_13_gram901_rightRows.map Grid.ofRows
private theorem box17503_13_gram901_right_eq : splitChild? row17503Orientation.signs box17503_13_gram901_run8 0 0 8 10 (-175480232555113) true = box17503_13_gram901_right := by decide +kernel

private def box17503_13_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram901_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_13_gram902_run0 : Option (Grid 11) := box17503_13_gram902_run0Rows.map Grid.ofRows
private theorem box17503_13_gram902_run0_eq : (box17503_13_gram901_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_13_gram902_run0 := by decide +kernel

private theorem box17503_13_gram902_run : box17503_13_gram901_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_13_gram902_run0 :=
  box17503_13_gram902_run0_eq

def box17503_13_gram902 : Tree 11 := .close 1 0xa081
private theorem box17503_13_gram902_checked : box17503_13_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram901_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram902_run (by decide +kernel)

private def box17503_13_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram901_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_13_gram903_run0 : Option (Grid 11) := box17503_13_gram903_run0Rows.map Grid.ofRows
private theorem box17503_13_gram903_run0_eq : (box17503_13_gram901_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_13_gram903_run0 := by decide +kernel

private theorem box17503_13_gram903_run : box17503_13_gram901_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_13_gram903_run0 :=
  box17503_13_gram903_run0_eq

private def box17503_13_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram903_run0 0 0 1 8 (172786595662746) false).map Grid.toRows)
private def box17503_13_gram903_left : Option (Grid 11) := box17503_13_gram903_leftRows.map Grid.ofRows
private theorem box17503_13_gram903_left_eq : splitChild? row17503Orientation.signs box17503_13_gram903_run0 0 0 1 8 (172786595662746) false = box17503_13_gram903_left := by decide +kernel

private def box17503_13_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram903_run0 0 0 1 8 (172786595662746) true).map Grid.toRows)
private def box17503_13_gram903_right : Option (Grid 11) := box17503_13_gram903_rightRows.map Grid.ofRows
private theorem box17503_13_gram903_right_eq : splitChild? row17503Orientation.signs box17503_13_gram903_run0 0 0 1 8 (172786595662746) true = box17503_13_gram903_right := by decide +kernel

private def box17503_13_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram903_left.bind (run row17503Orientation.signs 8 0x4031a69797814381a398718384a19381a08190818031))).map Grid.toRows)
private def box17503_13_gram904_run0 : Option (Grid 11) := box17503_13_gram904_run0Rows.map Grid.ofRows
private theorem box17503_13_gram904_run0_eq : (box17503_13_gram903_left.bind (run row17503Orientation.signs 8 0x4031a69797814381a398718384a19381a08190818031)) = box17503_13_gram904_run0 := by decide +kernel

private def box17503_13_gram904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram904_run0.bind (run row17503Orientation.signs 3 0x4031a6979781))).map Grid.toRows)
private def box17503_13_gram904_run8 : Option (Grid 11) := box17503_13_gram904_run8Rows.map Grid.ofRows
private theorem box17503_13_gram904_run8_eq : (box17503_13_gram904_run0.bind (run row17503Orientation.signs 3 0x4031a6979781)) = box17503_13_gram904_run8 := by decide +kernel

private theorem box17503_13_gram904_run : box17503_13_gram903_left.bind (run row17503Orientation.signs 11 0x4031a69797814381a398718384a19381a08190818031) = box17503_13_gram904_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x4031a69797814381a398718384a19381a08190818031 box17503_13_gram904_run0_eq (box17503_13_gram904_run8_eq)

private def box17503_13_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram904_run8 0 0 1 10 (117087303416158) false).map Grid.toRows)
private def box17503_13_gram904_left : Option (Grid 11) := box17503_13_gram904_leftRows.map Grid.ofRows
private theorem box17503_13_gram904_left_eq : splitChild? row17503Orientation.signs box17503_13_gram904_run8 0 0 1 10 (117087303416158) false = box17503_13_gram904_left := by decide +kernel

private def box17503_13_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram904_run8 0 0 1 10 (117087303416158) true).map Grid.toRows)
private def box17503_13_gram904_right : Option (Grid 11) := box17503_13_gram904_rightRows.map Grid.ofRows
private theorem box17503_13_gram904_right_eq : splitChild? row17503Orientation.signs box17503_13_gram904_run8 0 0 1 10 (117087303416158) true = box17503_13_gram904_right := by decide +kernel

private def box17503_13_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram904_left.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a041403161a953a8519895a34381a671a31061a953a851a884a140a1a381a671a941a041))).map Grid.toRows)
private def box17503_13_gram905_run0 : Option (Grid 11) := box17503_13_gram905_run0Rows.map Grid.ofRows
private theorem box17503_13_gram905_run0_eq : (box17503_13_gram904_left.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a041403161a953a8519895a34381a671a31061a953a851a884a140a1a381a671a941a041)) = box17503_13_gram905_run0 := by decide +kernel

private def box17503_13_gram905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run0.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a041403161a953a8519895a34381a671a31061a9))).map Grid.toRows)
private def box17503_13_gram905_run8 : Option (Grid 11) := box17503_13_gram905_run8Rows.map Grid.ofRows
private theorem box17503_13_gram905_run8_eq : (box17503_13_gram905_run0.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a041403161a953a8519895a34381a671a31061a9)) = box17503_13_gram905_run8 := by decide +kernel

private def box17503_13_gram905_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run8.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a0414031))).map Grid.toRows)
private def box17503_13_gram905_run16 : Option (Grid 11) := box17503_13_gram905_run16Rows.map Grid.ofRows
private theorem box17503_13_gram905_run16_eq : (box17503_13_gram905_run8.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a0414031)) = box17503_13_gram905_run16 := by decide +kernel

private def box17503_13_gram905_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run16.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0))).map Grid.toRows)
private def box17503_13_gram905_run24 : Option (Grid 11) := box17503_13_gram905_run24Rows.map Grid.ofRows
private theorem box17503_13_gram905_run24_eq : (box17503_13_gram905_run16.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0)) = box17503_13_gram905_run24 := by decide +kernel

private def box17503_13_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run24.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671))).map Grid.toRows)
private def box17503_13_gram905_run32 : Option (Grid 11) := box17503_13_gram905_run32Rows.map Grid.ofRows
private theorem box17503_13_gram905_run32_eq : (box17503_13_gram905_run24.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671)) = box17503_13_gram905_run32 := by decide +kernel

private def box17503_13_gram905_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run32.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571))).map Grid.toRows)
private def box17503_13_gram905_run40 : Option (Grid 11) := box17503_13_gram905_run40Rows.map Grid.ofRows
private theorem box17503_13_gram905_run40_eq : (box17503_13_gram905_run32.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571)) = box17503_13_gram905_run40 := by decide +kernel

private def box17503_13_gram905_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run40.bind (run row17503Orientation.signs 8 0xa08551a45062657154806194608450626571869064806194608490626052657186906480619460849062605265718690648061946084605265718690648061946084))).map Grid.toRows)
private def box17503_13_gram905_run48 : Option (Grid 11) := box17503_13_gram905_run48Rows.map Grid.ofRows
private theorem box17503_13_gram905_run48_eq : (box17503_13_gram905_run40.bind (run row17503Orientation.signs 8 0xa08551a45062657154806194608450626571869064806194608490626052657186906480619460849062605265718690648061946084605265718690648061946084)) = box17503_13_gram905_run48 := by decide +kernel

private def box17503_13_gram905_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run48.bind (run row17503Orientation.signs 8 0xa08551a450626571548061946084506265718690648061946084906260526571869064806194608490626052657186906480))).map Grid.toRows)
private def box17503_13_gram905_run56 : Option (Grid 11) := box17503_13_gram905_run56Rows.map Grid.ofRows
private theorem box17503_13_gram905_run56_eq : (box17503_13_gram905_run48.bind (run row17503Orientation.signs 8 0xa08551a450626571548061946084506265718690648061946084906260526571869064806194608490626052657186906480)) = box17503_13_gram905_run56 := by decide +kernel

private def box17503_13_gram905_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run56.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690))).map Grid.toRows)
private def box17503_13_gram905_run64 : Option (Grid 11) := box17503_13_gram905_run64Rows.map Grid.ofRows
private theorem box17503_13_gram905_run64_eq : (box17503_13_gram905_run56.bind (run row17503Orientation.signs 8 0xa08551a4506265715480619460845062657186906480619460849062605265718690)) = box17503_13_gram905_run64 := by decide +kernel

private def box17503_13_gram905_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run64.bind (run row17503Orientation.signs 8 0xa08551a45062657154806194608450626571))).map Grid.toRows)
private def box17503_13_gram905_run72 : Option (Grid 11) := box17503_13_gram905_run72Rows.map Grid.ofRows
private theorem box17503_13_gram905_run72_eq : (box17503_13_gram905_run64.bind (run row17503Orientation.signs 8 0xa08551a45062657154806194608450626571)) = box17503_13_gram905_run72 := by decide +kernel

private def box17503_13_gram905_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_run72.bind (run row17503Orientation.signs 1 0xa085))).map Grid.toRows)
private def box17503_13_gram905_run80 : Option (Grid 11) := box17503_13_gram905_run80Rows.map Grid.ofRows
private theorem box17503_13_gram905_run80_eq : (box17503_13_gram905_run72.bind (run row17503Orientation.signs 1 0xa085)) = box17503_13_gram905_run80 := by decide +kernel

private theorem box17503_13_gram905_run : box17503_13_gram904_left.bind (run row17503Orientation.signs 81 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a041403161a953a8519895a34381a671a31061a953a851a884a140a1a381a671a941a041) = box17503_13_gram905_run80 :=
  run_from_eq row17503Orientation.signs 8 73 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a041403161a953a8519895a34381a671a31061a953a851a884a140a1a381a671a941a041 box17503_13_gram905_run0_eq (run_from_eq row17503Orientation.signs 8 65 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a041403161a953a8519895a34381a671a31061a9 box17503_13_gram905_run8_eq (run_from_eq row17503Orientation.signs 8 57 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a0414031 box17503_13_gram905_run16_eq (run_from_eq row17503Orientation.signs 8 49 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0 box17503_13_gram905_run24_eq (run_from_eq row17503Orientation.signs 8 41 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671 box17503_13_gram905_run32_eq (run_from_eq row17503Orientation.signs 8 33 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571 box17503_13_gram905_run40_eq (run_from_eq row17503Orientation.signs 8 25 0xa08551a45062657154806194608450626571869064806194608490626052657186906480619460849062605265718690648061946084605265718690648061946084 box17503_13_gram905_run48_eq (run_from_eq row17503Orientation.signs 8 17 0xa08551a450626571548061946084506265718690648061946084906260526571869064806194608490626052657186906480 box17503_13_gram905_run56_eq (run_from_eq row17503Orientation.signs 8 9 0xa08551a4506265715480619460845062657186906480619460849062605265718690 box17503_13_gram905_run64_eq (run_from_eq row17503Orientation.signs 8 1 0xa08551a45062657154806194608450626571 box17503_13_gram905_run72_eq (box17503_13_gram905_run80_eq))))))))))

private def box17503_13_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram905_run80 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram905_left : Option (Grid 11) := box17503_13_gram905_leftRows.map Grid.ofRows
private theorem box17503_13_gram905_left_eq : splitChild? row17503Orientation.signs box17503_13_gram905_run80 0 0 8 10 (-163102426405526) false = box17503_13_gram905_left := by decide +kernel

private def box17503_13_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram905_run80 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram905_right : Option (Grid 11) := box17503_13_gram905_rightRows.map Grid.ofRows
private theorem box17503_13_gram905_right_eq : splitChild? row17503Orientation.signs box17503_13_gram905_run80 0 0 8 10 (-163102426405526) true = box17503_13_gram905_right := by decide +kernel

private def box17503_13_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_left.bind (run row17503Orientation.signs 8 0x605265a160a150a1a081a671a0516180))).map Grid.toRows)
private def box17503_13_gram906_run0 : Option (Grid 11) := box17503_13_gram906_run0Rows.map Grid.ofRows
private theorem box17503_13_gram906_run0_eq : (box17503_13_gram905_left.bind (run row17503Orientation.signs 8 0x605265a160a150a1a081a671a0516180)) = box17503_13_gram906_run0 := by decide +kernel

private theorem box17503_13_gram906_run : box17503_13_gram905_left.bind (run row17503Orientation.signs 8 0x605265a160a150a1a081a671a0516180) = box17503_13_gram906_run0 :=
  box17503_13_gram906_run0_eq

def box17503_13_gram906 : Tree 11 := .close 8 0x605265a160a150a1a081a671a0516180
private theorem box17503_13_gram906_checked : box17503_13_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram905_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram906_run (by decide +kernel)

private def box17503_13_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram905_right.bind (run row17503Orientation.signs 8 0x605265a160a150a1a671a05151a06180))).map Grid.toRows)
private def box17503_13_gram907_run0 : Option (Grid 11) := box17503_13_gram907_run0Rows.map Grid.ofRows
private theorem box17503_13_gram907_run0_eq : (box17503_13_gram905_right.bind (run row17503Orientation.signs 8 0x605265a160a150a1a671a05151a06180)) = box17503_13_gram907_run0 := by decide +kernel

private theorem box17503_13_gram907_run : box17503_13_gram905_right.bind (run row17503Orientation.signs 8 0x605265a160a150a1a671a05151a06180) = box17503_13_gram907_run0 :=
  box17503_13_gram907_run0_eq

def box17503_13_gram907 : Tree 11 := .close 8 0x605265a160a150a1a671a05151a06180
private theorem box17503_13_gram907_checked : box17503_13_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram905_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram907_run (by decide +kernel)

def box17503_13_gram905 : Tree 11 := .split 81 0xa08551a4506265715480619460845062657186906480619460849062605265718690648061946084906260526571869064806194608460526571869064806194608460528671657164806194605286716571648061a95043605275a154a1a6718671657161a953a8519895a392a1a67121a0a31061a9504375a154a1a671a041403161a953a8519895a34381a671a31061a953a851a884a140a1a381a671a941a041 8 10 (-163102426405526) box17503_13_gram906 box17503_13_gram907
private theorem box17503_13_gram905_checked : box17503_13_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram904_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram905_run box17503_13_gram905_left_eq box17503_13_gram905_right_eq box17503_13_gram906_checked box17503_13_gram907_checked

private def box17503_13_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram904_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram908_run0 : Option (Grid 11) := box17503_13_gram908_run0Rows.map Grid.ofRows
private theorem box17503_13_gram908_run0_eq : (box17503_13_gram904_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram908_run0 := by decide +kernel

private theorem box17503_13_gram908_run : box17503_13_gram904_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram908_run0 :=
  box17503_13_gram908_run0_eq

def box17503_13_gram908 : Tree 11 := .close 1 0x91a8
private theorem box17503_13_gram908_checked : box17503_13_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram904_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram908_run (by decide +kernel)

def box17503_13_gram904 : Tree 11 := .split 11 0x4031a69797814381a398718384a19381a08190818031 1 10 (117087303416158) box17503_13_gram905 box17503_13_gram908
private theorem box17503_13_gram904_checked : box17503_13_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram903_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram904_run box17503_13_gram904_left_eq box17503_13_gram904_right_eq box17503_13_gram905_checked box17503_13_gram908_checked

private def box17503_13_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram903_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_13_gram909_run0 : Option (Grid 11) := box17503_13_gram909_run0Rows.map Grid.ofRows
private theorem box17503_13_gram909_run0_eq : (box17503_13_gram903_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_13_gram909_run0 := by decide +kernel

private theorem box17503_13_gram909_run : box17503_13_gram903_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_13_gram909_run0 :=
  box17503_13_gram909_run0_eq

def box17503_13_gram909 : Tree 11 := .close 1 0xa081
private theorem box17503_13_gram909_checked : box17503_13_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram903_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram909_run (by decide +kernel)

def box17503_13_gram903 : Tree 11 := .split 1 0x75a8 1 8 (172786595662746) box17503_13_gram904 box17503_13_gram909
private theorem box17503_13_gram903_checked : box17503_13_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram901_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram903_run box17503_13_gram903_left_eq box17503_13_gram903_right_eq box17503_13_gram904_checked box17503_13_gram909_checked

def box17503_13_gram901 : Tree 11 := .split 11 0x619464a961a9a9419031a194a941934191a887a18431 8 10 (-175480232555113) box17503_13_gram902 box17503_13_gram903
theorem box17503_13_gram901_checked : box17503_13_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram855_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram901_run box17503_13_gram901_left_eq box17503_13_gram901_right_eq box17503_13_gram902_checked box17503_13_gram903_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
