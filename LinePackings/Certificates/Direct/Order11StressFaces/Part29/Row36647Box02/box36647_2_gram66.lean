module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram65_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_2_gram66_run0 : Option (Grid 11) := box36647_2_gram66_run0Rows.map Grid.ofRows
private theorem box36647_2_gram66_run0_eq : (box36647_2_gram65_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_2_gram66_run0 := by decide +kernel

private theorem box36647_2_gram66_run : box36647_2_gram65_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_2_gram66_run0 :=
  box36647_2_gram66_run0_eq

private def box36647_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram66_run0 0 0 4 6 (-143861397634744) false).map Grid.toRows)
private def box36647_2_gram66_left : Option (Grid 11) := box36647_2_gram66_leftRows.map Grid.ofRows
private theorem box36647_2_gram66_left_eq : splitChild? row36647Orientation.signs box36647_2_gram66_run0 0 0 4 6 (-143861397634744) false = box36647_2_gram66_left := by decide +kernel

private def box36647_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram66_run0 0 0 4 6 (-143861397634744) true).map Grid.toRows)
private def box36647_2_gram66_right : Option (Grid 11) := box36647_2_gram66_rightRows.map Grid.ofRows
private theorem box36647_2_gram66_right_eq : splitChild? row36647Orientation.signs box36647_2_gram66_run0 0 0 4 6 (-143861397634744) true = box36647_2_gram66_right := by decide +kernel

private def box36647_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram66_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
private def box36647_2_gram67_run0 : Option (Grid 11) := box36647_2_gram67_run0Rows.map Grid.ofRows
private theorem box36647_2_gram67_run0_eq : (box36647_2_gram66_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_2_gram67_run0 := by decide +kernel

private theorem box36647_2_gram67_run : box36647_2_gram66_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_2_gram67_run0 :=
  box36647_2_gram67_run0_eq

private def box36647_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram67_run0 0 0 4 5 (14746568900760) false).map Grid.toRows)
private def box36647_2_gram67_left : Option (Grid 11) := box36647_2_gram67_leftRows.map Grid.ofRows
private theorem box36647_2_gram67_left_eq : splitChild? row36647Orientation.signs box36647_2_gram67_run0 0 0 4 5 (14746568900760) false = box36647_2_gram67_left := by decide +kernel

private def box36647_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram67_run0 0 0 4 5 (14746568900760) true).map Grid.toRows)
private def box36647_2_gram67_right : Option (Grid 11) := box36647_2_gram67_rightRows.map Grid.ofRows
private theorem box36647_2_gram67_right_eq : splitChild? row36647Orientation.signs box36647_2_gram67_run0 0 0 4 5 (14746568900760) true = box36647_2_gram67_right := by decide +kernel

private def box36647_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram67_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_2_gram68_run0 : Option (Grid 11) := box36647_2_gram68_run0Rows.map Grid.ofRows
private theorem box36647_2_gram68_run0_eq : (box36647_2_gram67_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_2_gram68_run0 := by decide +kernel

private theorem box36647_2_gram68_run : box36647_2_gram67_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_2_gram68_run0 :=
  box36647_2_gram68_run0_eq

private def box36647_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram68_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram68_left : Option (Grid 11) := box36647_2_gram68_leftRows.map Grid.ofRows
private theorem box36647_2_gram68_left_eq : splitChild? row36647Orientation.signs box36647_2_gram68_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram68_left := by decide +kernel

private def box36647_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram68_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram68_right : Option (Grid 11) := box36647_2_gram68_rightRows.map Grid.ofRows
private theorem box36647_2_gram68_right_eq : splitChild? row36647Orientation.signs box36647_2_gram68_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram68_right := by decide +kernel

private def box36647_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram68_left.bind (run row36647Orientation.signs 6 0x21a66194915485a686949564))).map Grid.toRows)
private def box36647_2_gram69_run0 : Option (Grid 11) := box36647_2_gram69_run0Rows.map Grid.ofRows
private theorem box36647_2_gram69_run0_eq : (box36647_2_gram68_left.bind (run row36647Orientation.signs 6 0x21a66194915485a686949564)) = box36647_2_gram69_run0 := by decide +kernel

private theorem box36647_2_gram69_run : box36647_2_gram68_left.bind (run row36647Orientation.signs 6 0x21a66194915485a686949564) = box36647_2_gram69_run0 :=
  box36647_2_gram69_run0_eq

private def box36647_2_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram69_run0 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram69_left : Option (Grid 11) := box36647_2_gram69_leftRows.map Grid.ofRows
private theorem box36647_2_gram69_left_eq : splitChild? row36647Orientation.signs box36647_2_gram69_run0 0 0 5 6 (118038431887946) false = box36647_2_gram69_left := by decide +kernel

private def box36647_2_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram69_run0 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram69_right : Option (Grid 11) := box36647_2_gram69_rightRows.map Grid.ofRows
private theorem box36647_2_gram69_right_eq : splitChild? row36647Orientation.signs box36647_2_gram69_run0 0 0 5 6 (118038431887946) true = box36647_2_gram69_right := by decide +kernel

private def box36647_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram69_left.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194a984916486549154615260524051502185a642a686a5a465a265216595648564))).map Grid.toRows)
private def box36647_2_gram70_run0 : Option (Grid 11) := box36647_2_gram70_run0Rows.map Grid.ofRows
private theorem box36647_2_gram70_run0_eq : (box36647_2_gram69_left.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194a984916486549154615260524051502185a642a686a5a465a265216595648564)) = box36647_2_gram70_run0 := by decide +kernel

private def box36647_2_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram70_run0.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194a9849164865491546152605240515021))).map Grid.toRows)
private def box36647_2_gram70_run8 : Option (Grid 11) := box36647_2_gram70_run8Rows.map Grid.ofRows
private theorem box36647_2_gram70_run8_eq : (box36647_2_gram70_run0.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194a9849164865491546152605240515021)) = box36647_2_gram70_run8 := by decide +kernel

private def box36647_2_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram70_run8.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194))).map Grid.toRows)
private def box36647_2_gram70_run16 : Option (Grid 11) := box36647_2_gram70_run16Rows.map Grid.ofRows
private theorem box36647_2_gram70_run16_eq : (box36647_2_gram70_run8.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194)) = box36647_2_gram70_run16 := by decide +kernel

private def box36647_2_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram70_run16.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a695868165))).map Grid.toRows)
private def box36647_2_gram70_run24 : Option (Grid 11) := box36647_2_gram70_run24Rows.map Grid.ofRows
private theorem box36647_2_gram70_run24_eq : (box36647_2_gram70_run16.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a695868165)) = box36647_2_gram70_run24 := by decide +kernel

private def box36647_2_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram70_run24.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a695867495819498648654925491548054))).map Grid.toRows)
private def box36647_2_gram70_run32 : Option (Grid 11) := box36647_2_gram70_run32Rows.map Grid.ofRows
private theorem box36647_2_gram70_run32_eq : (box36647_2_gram70_run24.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a695867495819498648654925491548054)) = box36647_2_gram70_run32 := by decide +kernel

private def box36647_2_gram70_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram70_run32.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a6))).map Grid.toRows)
private def box36647_2_gram70_run40 : Option (Grid 11) := box36647_2_gram70_run40Rows.map Grid.ofRows
private theorem box36647_2_gram70_run40_eq : (box36647_2_gram70_run32.bind (run row36647Orientation.signs 8 0x805480734053879243825062704243816081408181208210539785a682a6)) = box36647_2_gram70_run40 := by decide +kernel

private def box36647_2_gram70_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram70_run40.bind (run row36647Orientation.signs 7 0x8054807340538792438250627042))).map Grid.toRows)
private def box36647_2_gram70_run48 : Option (Grid 11) := box36647_2_gram70_run48Rows.map Grid.ofRows
private theorem box36647_2_gram70_run48_eq : (box36647_2_gram70_run40.bind (run row36647Orientation.signs 7 0x8054807340538792438250627042)) = box36647_2_gram70_run48 := by decide +kernel

private theorem box36647_2_gram70_run : box36647_2_gram69_left.bind (run row36647Orientation.signs 55 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194a984916486549154615260524051502185a642a686a5a465a265216595648564) = box36647_2_gram70_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194a984916486549154615260524051502185a642a686a5a465a265216595648564 box36647_2_gram70_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194a9849164865491546152605240515021 box36647_2_gram70_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194 box36647_2_gram70_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a695868165 box36647_2_gram70_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x805480734053879243825062704243816081408181208210539785a682a695867495819498648654925491548054 box36647_2_gram70_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x805480734053879243825062704243816081408181208210539785a682a6 box36647_2_gram70_run40_eq (box36647_2_gram70_run48_eq))))))

def box36647_2_gram70 : Tree 11 := .close 55 0x805480734053879243825062704243816081408181208210539785a682a69586749581949864865492549154805493828210321085a692a682a69586816580659864865460525061312085a68194a984916486549154615260524051502185a642a686a5a465a265216595648564
private theorem box36647_2_gram70_checked : box36647_2_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram69_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram70_run (by decide +kernel)

private def box36647_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram69_right.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a6865485a6865485a6865485a686a46152a465216550626152))).map Grid.toRows)
private def box36647_2_gram71_run0 : Option (Grid 11) := box36647_2_gram71_run0Rows.map Grid.ofRows
private theorem box36647_2_gram71_run0_eq : (box36647_2_gram69_right.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a6865485a6865485a6865485a686a46152a465216550626152)) = box36647_2_gram71_run0 := by decide +kernel

private def box36647_2_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram71_run0.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_2_gram71_run8 : Option (Grid 11) := box36647_2_gram71_run8Rows.map Grid.ofRows
private theorem box36647_2_gram71_run8_eq : (box36647_2_gram71_run0.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a6865485a6865485a6)) = box36647_2_gram71_run8 := by decide +kernel

private def box36647_2_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram71_run8.bind (run row36647Orientation.signs 2 0x85a69586))).map Grid.toRows)
private def box36647_2_gram71_run16 : Option (Grid 11) := box36647_2_gram71_run16Rows.map Grid.ofRows
private theorem box36647_2_gram71_run16_eq : (box36647_2_gram71_run8.bind (run row36647Orientation.signs 2 0x85a69586)) = box36647_2_gram71_run16 := by decide +kernel

private theorem box36647_2_gram71_run : box36647_2_gram69_right.bind (run row36647Orientation.signs 18 0x85a6958685949864865485a6865485a6865485a6865485a686a46152a465216550626152) = box36647_2_gram71_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6958685949864865485a6865485a6865485a6865485a686a46152a465216550626152 box36647_2_gram71_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6958685949864865485a6865485a6865485a6 box36647_2_gram71_run8_eq (box36647_2_gram71_run16_eq))

private def box36647_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram71_run16 0 0 5 6 (130949914761344) false).map Grid.toRows)
private def box36647_2_gram71_left : Option (Grid 11) := box36647_2_gram71_leftRows.map Grid.ofRows
private theorem box36647_2_gram71_left_eq : splitChild? row36647Orientation.signs box36647_2_gram71_run16 0 0 5 6 (130949914761344) false = box36647_2_gram71_left := by decide +kernel

private def box36647_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram71_run16 0 0 5 6 (130949914761344) true).map Grid.toRows)
private def box36647_2_gram71_right : Option (Grid 11) := box36647_2_gram71_rightRows.map Grid.ofRows
private theorem box36647_2_gram71_right_eq : splitChild? row36647Orientation.signs box36647_2_gram71_run16 0 0 5 6 (130949914761344) true = box36647_2_gram71_right := by decide +kernel

private def box36647_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram71_left.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a6a26581658065859481949564916486549154615260525061))).map Grid.toRows)
private def box36647_2_gram72_run0 : Option (Grid 11) := box36647_2_gram72_run0Rows.map Grid.ofRows
private theorem box36647_2_gram72_run0_eq : (box36647_2_gram71_left.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a6a26581658065859481949564916486549154615260525061)) = box36647_2_gram72_run0 := by decide +kernel

private def box36647_2_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram72_run0.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a6a265816580658594))).map Grid.toRows)
private def box36647_2_gram72_run8 : Option (Grid 11) := box36647_2_gram72_run8Rows.map Grid.ofRows
private theorem box36647_2_gram72_run8_eq : (box36647_2_gram72_run0.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a6a265816580658594)) = box36647_2_gram72_run8 := by decide +kernel

private def box36647_2_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram72_run8.bind (run row36647Orientation.signs 3 0x408140515021))).map Grid.toRows)
private def box36647_2_gram72_run16 : Option (Grid 11) := box36647_2_gram72_run16Rows.map Grid.ofRows
private theorem box36647_2_gram72_run16_eq : (box36647_2_gram72_run8.bind (run row36647Orientation.signs 3 0x408140515021)) = box36647_2_gram72_run16 := by decide +kernel

private theorem box36647_2_gram72_run : box36647_2_gram71_left.bind (run row36647Orientation.signs 19 0x40814051502121808120821082a6a26581658065859481949564916486549154615260525061) = box36647_2_gram72_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40814051502121808120821082a6a26581658065859481949564916486549154615260525061 box36647_2_gram72_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40814051502121808120821082a6a265816580658594 box36647_2_gram72_run8_eq (box36647_2_gram72_run16_eq))

def box36647_2_gram72 : Tree 11 := .close 19 0x40814051502121808120821082a6a26581658065859481949564916486549154615260525061
private theorem box36647_2_gram72_checked : box36647_2_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram71_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram72_run (by decide +kernel)

private def box36647_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram71_right.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a681a6a26580658594819486549154506260525061))).map Grid.toRows)
private def box36647_2_gram73_run0 : Option (Grid 11) := box36647_2_gram73_run0Rows.map Grid.ofRows
private theorem box36647_2_gram73_run0_eq : (box36647_2_gram71_right.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a681a6a26580658594819486549154506260525061)) = box36647_2_gram73_run0 := by decide +kernel

private def box36647_2_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram73_run0.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a681a6a265))).map Grid.toRows)
private def box36647_2_gram73_run8 : Option (Grid 11) := box36647_2_gram73_run8Rows.map Grid.ofRows
private theorem box36647_2_gram73_run8_eq : (box36647_2_gram73_run0.bind (run row36647Orientation.signs 8 0x40814051502121808120821082a681a6a265)) = box36647_2_gram73_run8 := by decide +kernel

private def box36647_2_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram73_run8.bind (run row36647Orientation.signs 1 0x4081))).map Grid.toRows)
private def box36647_2_gram73_run16 : Option (Grid 11) := box36647_2_gram73_run16Rows.map Grid.ofRows
private theorem box36647_2_gram73_run16_eq : (box36647_2_gram73_run8.bind (run row36647Orientation.signs 1 0x4081)) = box36647_2_gram73_run16 := by decide +kernel

private theorem box36647_2_gram73_run : box36647_2_gram71_right.bind (run row36647Orientation.signs 17 0x40814051502121808120821082a681a6a26580658594819486549154506260525061) = box36647_2_gram73_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x40814051502121808120821082a681a6a26580658594819486549154506260525061 box36647_2_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x40814051502121808120821082a681a6a265 box36647_2_gram73_run8_eq (box36647_2_gram73_run16_eq))

def box36647_2_gram73 : Tree 11 := .close 17 0x40814051502121808120821082a681a6a26580658594819486549154506260525061
private theorem box36647_2_gram73_checked : box36647_2_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram71_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram73_run (by decide +kernel)

def box36647_2_gram71 : Tree 11 := .split 18 0x85a6958685949864865485a6865485a6865485a6865485a686a46152a465216550626152 5 6 (130949914761344) box36647_2_gram72 box36647_2_gram73
private theorem box36647_2_gram71_checked : box36647_2_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram69_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram71_run box36647_2_gram71_left_eq box36647_2_gram71_right_eq box36647_2_gram72_checked box36647_2_gram73_checked

def box36647_2_gram69 : Tree 11 := .split 6 0x21a66194915485a686949564 5 6 (118038431887946) box36647_2_gram70 box36647_2_gram71
private theorem box36647_2_gram69_checked : box36647_2_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram68_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram69_run box36647_2_gram69_left_eq box36647_2_gram69_right_eq box36647_2_gram70_checked box36647_2_gram71_checked

private def box36647_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram68_right.bind (run row36647Orientation.signs 8 0x86a1819498649164615286a13120216586a48194619491649154615243a821a6a465619498649564))).map Grid.toRows)
private def box36647_2_gram74_run0 : Option (Grid 11) := box36647_2_gram74_run0Rows.map Grid.ofRows
private theorem box36647_2_gram74_run0_eq : (box36647_2_gram68_right.bind (run row36647Orientation.signs 8 0x86a1819498649164615286a13120216586a48194619491649154615243a821a6a465619498649564)) = box36647_2_gram74_run0 := by decide +kernel

private def box36647_2_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram74_run0.bind (run row36647Orientation.signs 8 0x86a1819498649164615286a13120216586a4819461949164))).map Grid.toRows)
private def box36647_2_gram74_run8 : Option (Grid 11) := box36647_2_gram74_run8Rows.map Grid.ofRows
private theorem box36647_2_gram74_run8_eq : (box36647_2_gram74_run0.bind (run row36647Orientation.signs 8 0x86a1819498649164615286a13120216586a4819461949164)) = box36647_2_gram74_run8 := by decide +kernel

private def box36647_2_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram74_run8.bind (run row36647Orientation.signs 4 0x86a1819498649164))).map Grid.toRows)
private def box36647_2_gram74_run16 : Option (Grid 11) := box36647_2_gram74_run16Rows.map Grid.ofRows
private theorem box36647_2_gram74_run16_eq : (box36647_2_gram74_run8.bind (run row36647Orientation.signs 4 0x86a1819498649164)) = box36647_2_gram74_run16 := by decide +kernel

private theorem box36647_2_gram74_run : box36647_2_gram68_right.bind (run row36647Orientation.signs 20 0x86a1819498649164615286a13120216586a48194619491649154615243a821a6a465619498649564) = box36647_2_gram74_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x86a1819498649164615286a13120216586a48194619491649154615243a821a6a465619498649564 box36647_2_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x86a1819498649164615286a13120216586a4819461949164 box36647_2_gram74_run8_eq (box36647_2_gram74_run16_eq))

private def box36647_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram74_run16 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram74_left : Option (Grid 11) := box36647_2_gram74_leftRows.map Grid.ofRows
private theorem box36647_2_gram74_left_eq : splitChild? row36647Orientation.signs box36647_2_gram74_run16 0 0 5 6 (118038431887946) false = box36647_2_gram74_left := by decide +kernel

private def box36647_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram74_run16 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram74_right : Option (Grid 11) := box36647_2_gram74_rightRows.map Grid.ofRows
private theorem box36647_2_gram74_right_eq : splitChild? row36647Orientation.signs box36647_2_gram74_run16 0 0 5 6 (118038431887946) true = box36647_2_gram74_right := by decide +kernel

private def box36647_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram74_left.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a185615061405150213120321085a642a6a465a265a16521658194956491646152))).map Grid.toRows)
private def box36647_2_gram75_run0 : Option (Grid 11) := box36647_2_gram75_run0Rows.map Grid.ofRows
private theorem box36647_2_gram75_run0_eq : (box36647_2_gram74_left.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a185615061405150213120321085a642a6a465a265a16521658194956491646152)) = box36647_2_gram75_run0 := by decide +kernel

private def box36647_2_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram75_run0.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a185615061405150213120321085a642a6))).map Grid.toRows)
private def box36647_2_gram75_run8 : Option (Grid 11) := box36647_2_gram75_run8Rows.map Grid.ofRows
private theorem box36647_2_gram75_run8_eq : (box36647_2_gram75_run0.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a185615061405150213120321085a642a6)) = box36647_2_gram75_run8 := by decide +kernel

private def box36647_2_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram75_run8.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a1))).map Grid.toRows)
private def box36647_2_gram75_run16 : Option (Grid 11) := box36647_2_gram75_run16Rows.map Grid.ofRows
private theorem box36647_2_gram75_run16_eq : (box36647_2_gram75_run8.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a1)) = box36647_2_gram75_run16 := by decide +kernel

private def box36647_2_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram75_run16.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a6))).map Grid.toRows)
private def box36647_2_gram75_run24 : Option (Grid 11) := box36647_2_gram75_run24Rows.map Grid.ofRows
private theorem box36647_2_gram75_run24_eq : (box36647_2_gram75_run16.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a6)) = box36647_2_gram75_run24 := by decide +kernel

private def box36647_2_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram75_run24.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a1856150619041))).map Grid.toRows)
private def box36647_2_gram75_run32 : Option (Grid 11) := box36647_2_gram75_run32Rows.map Grid.ofRows
private theorem box36647_2_gram75_run32_eq : (box36647_2_gram75_run24.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a1856150619041)) = box36647_2_gram75_run32 := by decide +kernel

private def box36647_2_gram75_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram75_run32.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286))).map Grid.toRows)
private def box36647_2_gram75_run40 : Option (Grid 11) := box36647_2_gram75_run40Rows.map Grid.ofRows
private theorem box36647_2_gram75_run40_eq : (box36647_2_gram75_run32.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286)) = box36647_2_gram75_run40 := by decide +kernel

private def box36647_2_gram75_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram75_run40.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a99286325470838273))).map Grid.toRows)
private def box36647_2_gram75_run48 : Option (Grid 11) := box36647_2_gram75_run48Rows.map Grid.ofRows
private theorem box36647_2_gram75_run48_eq : (box36647_2_gram75_run40.bind (run row36647Orientation.signs 8 0x93829372986292708230321082a99286325470838273)) = box36647_2_gram75_run48 := by decide +kernel

private def box36647_2_gram75_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram75_run48.bind (run row36647Orientation.signs 3 0x938293729862))).map Grid.toRows)
private def box36647_2_gram75_run56 : Option (Grid 11) := box36647_2_gram75_run56Rows.map Grid.ofRows
private theorem box36647_2_gram75_run56_eq : (box36647_2_gram75_run48.bind (run row36647Orientation.signs 3 0x938293729862)) = box36647_2_gram75_run56 := by decide +kernel

private theorem box36647_2_gram75_run : box36647_2_gram74_left.bind (run row36647Orientation.signs 59 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a185615061405150213120321085a642a6a465a265a16521658194956491646152) = box36647_2_gram75_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a185615061405150213120321085a642a6a465a265a16521658194956491646152 box36647_2_gram75_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a185615061405150213120321085a642a6 box36647_2_gram75_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a1 box36647_2_gram75_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a6 box36647_2_gram75_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a1856150619041 box36647_2_gram75_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286 box36647_2_gram75_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x93829372986292708230321082a99286325470838273 box36647_2_gram75_run48_eq (box36647_2_gram75_run56_eq)))))))

def box36647_2_gram75 : Tree 11 := .close 59 0x93829372986292708230321082a9928632547083827387924382806131208210321053979286806598649382605286a18561506190416041312082104210321085a692a682a681a680658194a984a9649864605286a185615061405150213120321085a642a6a465a265a16521658194956491646152
private theorem box36647_2_gram75_checked : box36647_2_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram74_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram75_run (by decide +kernel)

private def box36647_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram74_right.bind (run row36647Orientation.signs 8 0x806185a682a681a66152605286a150615021a2652165819491646152))).map Grid.toRows)
private def box36647_2_gram76_run0 : Option (Grid 11) := box36647_2_gram76_run0Rows.map Grid.ofRows
private theorem box36647_2_gram76_run0_eq : (box36647_2_gram74_right.bind (run row36647Orientation.signs 8 0x806185a682a681a66152605286a150615021a2652165819491646152)) = box36647_2_gram76_run0 := by decide +kernel

private def box36647_2_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram76_run0.bind (run row36647Orientation.signs 6 0x806185a682a681a661526052))).map Grid.toRows)
private def box36647_2_gram76_run8 : Option (Grid 11) := box36647_2_gram76_run8Rows.map Grid.ofRows
private theorem box36647_2_gram76_run8_eq : (box36647_2_gram76_run0.bind (run row36647Orientation.signs 6 0x806185a682a681a661526052)) = box36647_2_gram76_run8 := by decide +kernel

private theorem box36647_2_gram76_run : box36647_2_gram74_right.bind (run row36647Orientation.signs 14 0x806185a682a681a66152605286a150615021a2652165819491646152) = box36647_2_gram76_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x806185a682a681a66152605286a150615021a2652165819491646152 box36647_2_gram76_run0_eq (box36647_2_gram76_run8_eq)

private def box36647_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram76_run8 0 0 4 6 (-156772880508143) false).map Grid.toRows)
private def box36647_2_gram76_left : Option (Grid 11) := box36647_2_gram76_leftRows.map Grid.ofRows
private theorem box36647_2_gram76_left_eq : splitChild? row36647Orientation.signs box36647_2_gram76_run8 0 0 4 6 (-156772880508143) false = box36647_2_gram76_left := by decide +kernel

private def box36647_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram76_run8 0 0 4 6 (-156772880508143) true).map Grid.toRows)
private def box36647_2_gram76_right : Option (Grid 11) := box36647_2_gram76_rightRows.map Grid.ofRows
private theorem box36647_2_gram76_right_eq : splitChild? row36647Orientation.signs box36647_2_gram76_run8 0 0 4 6 (-156772880508143) true = box36647_2_gram76_right := by decide +kernel

private def box36647_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram76_left.bind (run row36647Orientation.signs 8 0x105250424281408121808120821082a642a681a6a46586946194))).map Grid.toRows)
private def box36647_2_gram77_run0 : Option (Grid 11) := box36647_2_gram77_run0Rows.map Grid.ofRows
private theorem box36647_2_gram77_run0_eq : (box36647_2_gram76_left.bind (run row36647Orientation.signs 8 0x105250424281408121808120821082a642a681a6a46586946194)) = box36647_2_gram77_run0 := by decide +kernel

private def box36647_2_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram77_run0.bind (run row36647Orientation.signs 5 0x10525042428140812180))).map Grid.toRows)
private def box36647_2_gram77_run8 : Option (Grid 11) := box36647_2_gram77_run8Rows.map Grid.ofRows
private theorem box36647_2_gram77_run8_eq : (box36647_2_gram77_run0.bind (run row36647Orientation.signs 5 0x10525042428140812180)) = box36647_2_gram77_run8 := by decide +kernel

private theorem box36647_2_gram77_run : box36647_2_gram76_left.bind (run row36647Orientation.signs 13 0x105250424281408121808120821082a642a681a6a46586946194) = box36647_2_gram77_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x105250424281408121808120821082a642a681a6a46586946194 box36647_2_gram77_run0_eq (box36647_2_gram77_run8_eq)

def box36647_2_gram77 : Tree 11 := .close 13 0x105250424281408121808120821082a642a681a6a46586946194
private theorem box36647_2_gram77_checked : box36647_2_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram76_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram77_run (by decide +kernel)

private def box36647_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram76_right.bind (run row36647Orientation.signs 8 0x90859075986470835062874286a15061904160418210421042a681a67495a465a165406581946194986495649164))).map Grid.toRows)
private def box36647_2_gram78_run0 : Option (Grid 11) := box36647_2_gram78_run0Rows.map Grid.ofRows
private theorem box36647_2_gram78_run0_eq : (box36647_2_gram76_right.bind (run row36647Orientation.signs 8 0x90859075986470835062874286a15061904160418210421042a681a67495a465a165406581946194986495649164)) = box36647_2_gram78_run0 := by decide +kernel

private def box36647_2_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram78_run0.bind (run row36647Orientation.signs 8 0x90859075986470835062874286a15061904160418210421042a681a67495))).map Grid.toRows)
private def box36647_2_gram78_run8 : Option (Grid 11) := box36647_2_gram78_run8Rows.map Grid.ofRows
private theorem box36647_2_gram78_run8_eq : (box36647_2_gram78_run0.bind (run row36647Orientation.signs 8 0x90859075986470835062874286a15061904160418210421042a681a67495)) = box36647_2_gram78_run8 := by decide +kernel

private def box36647_2_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram78_run8.bind (run row36647Orientation.signs 7 0x90859075986470835062874286a1))).map Grid.toRows)
private def box36647_2_gram78_run16 : Option (Grid 11) := box36647_2_gram78_run16Rows.map Grid.ofRows
private theorem box36647_2_gram78_run16_eq : (box36647_2_gram78_run8.bind (run row36647Orientation.signs 7 0x90859075986470835062874286a1)) = box36647_2_gram78_run16 := by decide +kernel

private theorem box36647_2_gram78_run : box36647_2_gram76_right.bind (run row36647Orientation.signs 23 0x90859075986470835062874286a15061904160418210421042a681a67495a465a165406581946194986495649164) = box36647_2_gram78_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x90859075986470835062874286a15061904160418210421042a681a67495a465a165406581946194986495649164 box36647_2_gram78_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x90859075986470835062874286a15061904160418210421042a681a67495 box36647_2_gram78_run8_eq (box36647_2_gram78_run16_eq))

def box36647_2_gram78 : Tree 11 := .close 23 0x90859075986470835062874286a15061904160418210421042a681a67495a465a165406581946194986495649164
private theorem box36647_2_gram78_checked : box36647_2_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram76_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram78_run (by decide +kernel)

def box36647_2_gram76 : Tree 11 := .split 14 0x806185a682a681a66152605286a150615021a2652165819491646152 4 6 (-156772880508143) box36647_2_gram77 box36647_2_gram78
private theorem box36647_2_gram76_checked : box36647_2_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram74_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram76_run box36647_2_gram76_left_eq box36647_2_gram76_right_eq box36647_2_gram77_checked box36647_2_gram78_checked

def box36647_2_gram74 : Tree 11 := .split 20 0x86a1819498649164615286a13120216586a48194619491649154615243a821a6a465619498649564 5 6 (118038431887946) box36647_2_gram75 box36647_2_gram76
private theorem box36647_2_gram74_checked : box36647_2_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram68_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram74_run box36647_2_gram74_left_eq box36647_2_gram74_right_eq box36647_2_gram75_checked box36647_2_gram76_checked

def box36647_2_gram68 : Tree 11 := .split 2 0x9154a451 4 6 (-169684363381541) box36647_2_gram69 box36647_2_gram74
private theorem box36647_2_gram68_checked : box36647_2_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram67_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram68_run box36647_2_gram68_left_eq box36647_2_gram68_right_eq box36647_2_gram69_checked box36647_2_gram74_checked

private theorem box36647_2_gram79_run : box36647_2_gram67_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram67_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram67_right

private def box36647_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram67_right 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram79_left : Option (Grid 11) := box36647_2_gram79_leftRows.map Grid.ofRows
private theorem box36647_2_gram79_left_eq : splitChild? row36647Orientation.signs box36647_2_gram67_right 0 0 4 6 (-169684363381541) false = box36647_2_gram79_left := by decide +kernel

private def box36647_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram67_right 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram79_right : Option (Grid 11) := box36647_2_gram79_rightRows.map Grid.ofRows
private theorem box36647_2_gram79_right_eq : splitChild? row36647Orientation.signs box36647_2_gram67_right 0 0 4 6 (-169684363381541) true = box36647_2_gram79_right := by decide +kernel

private def box36647_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram79_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564))).map Grid.toRows)
private def box36647_2_gram80_run0 : Option (Grid 11) := box36647_2_gram80_run0Rows.map Grid.ofRows
private theorem box36647_2_gram80_run0_eq : (box36647_2_gram79_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564)) = box36647_2_gram80_run0 := by decide +kernel

private theorem box36647_2_gram80_run : box36647_2_gram79_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564) = box36647_2_gram80_run0 :=
  box36647_2_gram80_run0_eq

private def box36647_2_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram80_run0 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram80_left : Option (Grid 11) := box36647_2_gram80_leftRows.map Grid.ofRows
private theorem box36647_2_gram80_left_eq : splitChild? row36647Orientation.signs box36647_2_gram80_run0 0 0 5 6 (118038431887946) false = box36647_2_gram80_left := by decide +kernel

private def box36647_2_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram80_run0 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram80_right : Option (Grid 11) := box36647_2_gram80_rightRows.map Grid.ofRows
private theorem box36647_2_gram80_right_eq : splitChild? row36647Orientation.signs box36647_2_gram80_run0 0 0 5 6 (118038431887946) true = box36647_2_gram80_right := by decide +kernel

private def box36647_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram80_left.bind (run row36647Orientation.signs 8 0x85a686546052506185a68654502185a686546154215485a6216586a4619491546152425142a621a6a465a2659564))).map Grid.toRows)
private def box36647_2_gram81_run0 : Option (Grid 11) := box36647_2_gram81_run0Rows.map Grid.ofRows
private theorem box36647_2_gram81_run0_eq : (box36647_2_gram80_left.bind (run row36647Orientation.signs 8 0x85a686546052506185a68654502185a686546154215485a6216586a4619491546152425142a621a6a465a2659564)) = box36647_2_gram81_run0 := by decide +kernel

private def box36647_2_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram81_run0.bind (run row36647Orientation.signs 8 0x85a686546052506185a68654502185a686546154215485a6216586a46194))).map Grid.toRows)
private def box36647_2_gram81_run8 : Option (Grid 11) := box36647_2_gram81_run8Rows.map Grid.ofRows
private theorem box36647_2_gram81_run8_eq : (box36647_2_gram81_run0.bind (run row36647Orientation.signs 8 0x85a686546052506185a68654502185a686546154215485a6216586a46194)) = box36647_2_gram81_run8 := by decide +kernel

private def box36647_2_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram81_run8.bind (run row36647Orientation.signs 7 0x85a686546052506185a686545021))).map Grid.toRows)
private def box36647_2_gram81_run16 : Option (Grid 11) := box36647_2_gram81_run16Rows.map Grid.ofRows
private theorem box36647_2_gram81_run16_eq : (box36647_2_gram81_run8.bind (run row36647Orientation.signs 7 0x85a686546052506185a686545021)) = box36647_2_gram81_run16 := by decide +kernel

private theorem box36647_2_gram81_run : box36647_2_gram80_left.bind (run row36647Orientation.signs 23 0x85a686546052506185a68654502185a686546154215485a6216586a4619491546152425142a621a6a465a2659564) = box36647_2_gram81_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a686546052506185a68654502185a686546154215485a6216586a4619491546152425142a621a6a465a2659564 box36647_2_gram81_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a686546052506185a68654502185a686546154215485a6216586a46194 box36647_2_gram81_run8_eq (box36647_2_gram81_run16_eq))

private def box36647_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram81_run16 0 0 4 5 (27658051774158) false).map Grid.toRows)
private def box36647_2_gram81_left : Option (Grid 11) := box36647_2_gram81_leftRows.map Grid.ofRows
private theorem box36647_2_gram81_left_eq : splitChild? row36647Orientation.signs box36647_2_gram81_run16 0 0 4 5 (27658051774158) false = box36647_2_gram81_left := by decide +kernel

private def box36647_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram81_run16 0 0 4 5 (27658051774158) true).map Grid.toRows)
private def box36647_2_gram81_right : Option (Grid 11) := box36647_2_gram81_rightRows.map Grid.ofRows
private theorem box36647_2_gram81_right_eq : splitChild? row36647Orientation.signs box36647_2_gram81_run16 0 0 4 5 (27658051774158) true = box36647_2_gram81_right := by decide +kernel

private def box36647_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram81_left.bind (run row36647Orientation.signs 8 0x108280418120821082a6869481949164865421548054645240814051502185a642a681a6a465a1658065869481949164865491546154215464524251))).map Grid.toRows)
private def box36647_2_gram82_run0 : Option (Grid 11) := box36647_2_gram82_run0Rows.map Grid.ofRows
private theorem box36647_2_gram82_run0_eq : (box36647_2_gram81_left.bind (run row36647Orientation.signs 8 0x108280418120821082a6869481949164865421548054645240814051502185a642a681a6a465a1658065869481949164865491546154215464524251)) = box36647_2_gram82_run0 := by decide +kernel

private def box36647_2_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram82_run0.bind (run row36647Orientation.signs 8 0x108280418120821082a6869481949164865421548054645240814051502185a642a681a6a465a16580658694))).map Grid.toRows)
private def box36647_2_gram82_run8 : Option (Grid 11) := box36647_2_gram82_run8Rows.map Grid.ofRows
private theorem box36647_2_gram82_run8_eq : (box36647_2_gram82_run0.bind (run row36647Orientation.signs 8 0x108280418120821082a6869481949164865421548054645240814051502185a642a681a6a465a16580658694)) = box36647_2_gram82_run8 := by decide +kernel

private def box36647_2_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram82_run8.bind (run row36647Orientation.signs 8 0x108280418120821082a6869481949164865421548054645240814051))).map Grid.toRows)
private def box36647_2_gram82_run16 : Option (Grid 11) := box36647_2_gram82_run16Rows.map Grid.ofRows
private theorem box36647_2_gram82_run16_eq : (box36647_2_gram82_run8.bind (run row36647Orientation.signs 8 0x108280418120821082a6869481949164865421548054645240814051)) = box36647_2_gram82_run16 := by decide +kernel

private def box36647_2_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram82_run16.bind (run row36647Orientation.signs 6 0x108280418120821082a68694))).map Grid.toRows)
private def box36647_2_gram82_run24 : Option (Grid 11) := box36647_2_gram82_run24Rows.map Grid.ofRows
private theorem box36647_2_gram82_run24_eq : (box36647_2_gram82_run16.bind (run row36647Orientation.signs 6 0x108280418120821082a68694)) = box36647_2_gram82_run24 := by decide +kernel

private theorem box36647_2_gram82_run : box36647_2_gram81_left.bind (run row36647Orientation.signs 30 0x108280418120821082a6869481949164865421548054645240814051502185a642a681a6a465a1658065869481949164865491546154215464524251) = box36647_2_gram82_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x108280418120821082a6869481949164865421548054645240814051502185a642a681a6a465a1658065869481949164865491546154215464524251 box36647_2_gram82_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x108280418120821082a6869481949164865421548054645240814051502185a642a681a6a465a16580658694 box36647_2_gram82_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x108280418120821082a6869481949164865421548054645240814051 box36647_2_gram82_run16_eq (box36647_2_gram82_run24_eq)))

def box36647_2_gram82 : Tree 11 := .close 30 0x108280418120821082a6869481949164865421548054645240814051502185a642a681a6a465a1658065869481949164865491546154215464524251
private theorem box36647_2_gram82_checked : box36647_2_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram81_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram82_run (by decide +kernel)

private def box36647_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram81_right.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a68194916486549154815421548054645240814051502185a642a681a6a465a16580658694956486546154215464524251))).map Grid.toRows)
private def box36647_2_gram83_run0 : Option (Grid 11) := box36647_2_gram83_run0Rows.map Grid.ofRows
private theorem box36647_2_gram83_run0_eq : (box36647_2_gram81_right.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a68194916486549154815421548054645240814051502185a642a681a6a465a16580658694956486546154215464524251)) = box36647_2_gram83_run0 := by decide +kernel

private def box36647_2_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram83_run0.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a68194916486549154815421548054645240814051502185a642a681a6a465a165))).map Grid.toRows)
private def box36647_2_gram83_run8 : Option (Grid 11) := box36647_2_gram83_run8Rows.map Grid.ofRows
private theorem box36647_2_gram83_run8_eq : (box36647_2_gram83_run0.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a68194916486549154815421548054645240814051502185a642a681a6a465a165)) = box36647_2_gram83_run8 := by decide +kernel

private def box36647_2_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram83_run8.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a681949164865491548154215480546452))).map Grid.toRows)
private def box36647_2_gram83_run16 : Option (Grid 11) := box36647_2_gram83_run16Rows.map Grid.ofRows
private theorem box36647_2_gram83_run16_eq : (box36647_2_gram83_run8.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a681949164865491548154215480546452)) = box36647_2_gram83_run16 := by decide +kernel

private def box36647_2_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram83_run16.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a6))).map Grid.toRows)
private def box36647_2_gram83_run24 : Option (Grid 11) := box36647_2_gram83_run24Rows.map Grid.ofRows
private theorem box36647_2_gram83_run24_eq : (box36647_2_gram83_run16.bind (run row36647Orientation.signs 8 0x108280424081405150218120821082a6)) = box36647_2_gram83_run24 := by decide +kernel

private theorem box36647_2_gram83_run : box36647_2_gram81_right.bind (run row36647Orientation.signs 32 0x108280424081405150218120821082a68194916486549154815421548054645240814051502185a642a681a6a465a16580658694956486546154215464524251) = box36647_2_gram83_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x108280424081405150218120821082a68194916486549154815421548054645240814051502185a642a681a6a465a16580658694956486546154215464524251 box36647_2_gram83_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x108280424081405150218120821082a68194916486549154815421548054645240814051502185a642a681a6a465a165 box36647_2_gram83_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x108280424081405150218120821082a681949164865491548154215480546452 box36647_2_gram83_run16_eq (box36647_2_gram83_run24_eq)))

def box36647_2_gram83 : Tree 11 := .close 32 0x108280424081405150218120821082a68194916486549154815421548054645240814051502185a642a681a6a465a16580658694956486546154215464524251
private theorem box36647_2_gram83_checked : box36647_2_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram81_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram83_run (by decide +kernel)

def box36647_2_gram81 : Tree 11 := .split 23 0x85a686546052506185a68654502185a686546154215485a6216586a4619491546152425142a621a6a465a2659564 4 5 (27658051774158) box36647_2_gram82 box36647_2_gram83
private theorem box36647_2_gram81_checked : box36647_2_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram80_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram81_run box36647_2_gram81_left_eq box36647_2_gram81_right_eq box36647_2_gram82_checked box36647_2_gram83_checked

private def box36647_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram80_right.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_2_gram84_run0 : Option (Grid 11) := box36647_2_gram84_run0Rows.map Grid.ofRows
private theorem box36647_2_gram84_run0_eq : (box36647_2_gram80_right.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_2_gram84_run0 := by decide +kernel

private theorem box36647_2_gram84_run : box36647_2_gram80_right.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_2_gram84_run0 :=
  box36647_2_gram84_run0_eq

private def box36647_2_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram84_run0 0 0 4 5 (27658051774158) false).map Grid.toRows)
private def box36647_2_gram84_left : Option (Grid 11) := box36647_2_gram84_leftRows.map Grid.ofRows
private theorem box36647_2_gram84_left_eq : splitChild? row36647Orientation.signs box36647_2_gram84_run0 0 0 4 5 (27658051774158) false = box36647_2_gram84_left := by decide +kernel

private def box36647_2_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram84_run0 0 0 4 5 (27658051774158) true).map Grid.toRows)
private def box36647_2_gram84_right : Option (Grid 11) := box36647_2_gram84_rightRows.map Grid.ofRows
private theorem box36647_2_gram84_right_eq : splitChild? row36647Orientation.signs box36647_2_gram84_run0 0 0 4 5 (27658051774158) true = box36647_2_gram84_right := by decide +kernel

private def box36647_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram84_left.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a68694619486549154215464526152425185a6216586a48694956464526152425121a6a465426561949154))).map Grid.toRows)
private def box36647_2_gram85_run0 : Option (Grid 11) := box36647_2_gram85_run0Rows.map Grid.ofRows
private theorem box36647_2_gram85_run0_eq : (box36647_2_gram84_left.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a68694619486549154215464526152425185a6216586a48694956464526152425121a6a465426561949154)) = box36647_2_gram85_run0 := by decide +kernel

private def box36647_2_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram85_run0.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a68694619486549154215464526152425185a6216586a486949564))).map Grid.toRows)
private def box36647_2_gram85_run8 : Option (Grid 11) := box36647_2_gram85_run8Rows.map Grid.ofRows
private theorem box36647_2_gram85_run8_eq : (box36647_2_gram85_run0.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a68694619486549154215464526152425185a6216586a486949564)) = box36647_2_gram85_run8 := by decide +kernel

private def box36647_2_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram85_run8.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a686946194865491542154))).map Grid.toRows)
private def box36647_2_gram85_run16 : Option (Grid 11) := box36647_2_gram85_run16Rows.map Grid.ofRows
private theorem box36647_2_gram85_run16_eq : (box36647_2_gram85_run8.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a686946194865491542154)) = box36647_2_gram85_run16 := by decide +kernel

private def box36647_2_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram85_run16.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a681a68065865482546154605250614051))).map Grid.toRows)
private def box36647_2_gram85_run24 : Option (Grid 11) := box36647_2_gram85_run24Rows.map Grid.ofRows
private theorem box36647_2_gram85_run24_eq : (box36647_2_gram85_run16.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a681a68065865482546154605250614051)) = box36647_2_gram85_run24 := by decide +kernel

private def box36647_2_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram85_run24.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a6))).map Grid.toRows)
private def box36647_2_gram85_run32 : Option (Grid 11) := box36647_2_gram85_run32Rows.map Grid.ofRows
private theorem box36647_2_gram85_run32_eq : (box36647_2_gram85_run24.bind (run row36647Orientation.signs 8 0x5042408181205084825440818041812085a6)) = box36647_2_gram85_run32 := by decide +kernel

private def box36647_2_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram85_run32.bind (run row36647Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36647_2_gram85_run40 : Option (Grid 11) := box36647_2_gram85_run40Rows.map Grid.ofRows
private theorem box36647_2_gram85_run40_eq : (box36647_2_gram85_run32.bind (run row36647Orientation.signs 1 0x5042)) = box36647_2_gram85_run40 := by decide +kernel

private theorem box36647_2_gram85_run : box36647_2_gram84_left.bind (run row36647Orientation.signs 41 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a68694619486549154215464526152425185a6216586a48694956464526152425121a6a465426561949154) = box36647_2_gram85_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a68694619486549154215464526152425185a6216586a48694956464526152425121a6a465426561949154 box36647_2_gram85_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a68694619486549154215464526152425185a6216586a486949564 box36647_2_gram85_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a686946194865491542154 box36647_2_gram85_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x5042408181205084825440818041812085a681a68065865482546154605250614051 box36647_2_gram85_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x5042408181205084825440818041812085a6 box36647_2_gram85_run32_eq (box36647_2_gram85_run40_eq)))))

def box36647_2_gram85 : Tree 11 := .close 41 0x5042408181205084825440818041812085a681a68065865482546154605250614051502185a682a68694619486549154215464526152425185a6216586a48694956464526152425121a6a465426561949154
private theorem box36647_2_gram85_checked : box36647_2_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram84_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram85_run (by decide +kernel)

private def box36647_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram84_right.bind (run row36647Orientation.signs 8 0x85a6804186a99854a96181a6915461546152405150218694a964956421546452425185a621a68694619491546452425121a642659564))).map Grid.toRows)
private def box36647_2_gram86_run0 : Option (Grid 11) := box36647_2_gram86_run0Rows.map Grid.ofRows
private theorem box36647_2_gram86_run0_eq : (box36647_2_gram84_right.bind (run row36647Orientation.signs 8 0x85a6804186a99854a96181a6915461546152405150218694a964956421546452425185a621a68694619491546452425121a642659564)) = box36647_2_gram86_run0 := by decide +kernel

private def box36647_2_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram86_run0.bind (run row36647Orientation.signs 8 0x85a6804186a99854a96181a6915461546152405150218694a964956421546452425185a621a6))).map Grid.toRows)
private def box36647_2_gram86_run8 : Option (Grid 11) := box36647_2_gram86_run8Rows.map Grid.ofRows
private theorem box36647_2_gram86_run8_eq : (box36647_2_gram86_run0.bind (run row36647Orientation.signs 8 0x85a6804186a99854a96181a6915461546152405150218694a964956421546452425185a621a6)) = box36647_2_gram86_run8 := by decide +kernel

private def box36647_2_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram86_run8.bind (run row36647Orientation.signs 8 0x85a6804186a99854a96181a691546154615240515021))).map Grid.toRows)
private def box36647_2_gram86_run16 : Option (Grid 11) := box36647_2_gram86_run16Rows.map Grid.ofRows
private theorem box36647_2_gram86_run16_eq : (box36647_2_gram86_run8.bind (run row36647Orientation.signs 8 0x85a6804186a99854a96181a691546154615240515021)) = box36647_2_gram86_run16 := by decide +kernel

private def box36647_2_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram86_run16.bind (run row36647Orientation.signs 3 0x85a6804186a9))).map Grid.toRows)
private def box36647_2_gram86_run24 : Option (Grid 11) := box36647_2_gram86_run24Rows.map Grid.ofRows
private theorem box36647_2_gram86_run24_eq : (box36647_2_gram86_run16.bind (run row36647Orientation.signs 3 0x85a6804186a9)) = box36647_2_gram86_run24 := by decide +kernel

private theorem box36647_2_gram86_run : box36647_2_gram84_right.bind (run row36647Orientation.signs 27 0x85a6804186a99854a96181a6915461546152405150218694a964956421546452425185a621a68694619491546452425121a642659564) = box36647_2_gram86_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x85a6804186a99854a96181a6915461546152405150218694a964956421546452425185a621a68694619491546452425121a642659564 box36647_2_gram86_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x85a6804186a99854a96181a6915461546152405150218694a964956421546452425185a621a6 box36647_2_gram86_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6804186a99854a96181a691546154615240515021 box36647_2_gram86_run16_eq (box36647_2_gram86_run24_eq)))

private def box36647_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram86_run24 0 0 5 6 (130949914761344) false).map Grid.toRows)
private def box36647_2_gram86_left : Option (Grid 11) := box36647_2_gram86_leftRows.map Grid.ofRows
private theorem box36647_2_gram86_left_eq : splitChild? row36647Orientation.signs box36647_2_gram86_run24 0 0 5 6 (130949914761344) false = box36647_2_gram86_left := by decide +kernel

private def box36647_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram86_run24 0 0 5 6 (130949914761344) true).map Grid.toRows)
private def box36647_2_gram86_right : Option (Grid 11) := box36647_2_gram86_rightRows.map Grid.ofRows
private theorem box36647_2_gram86_right_eq : splitChild? row36647Orientation.signs box36647_2_gram86_run24 0 0 5 6 (130949914761344) true = box36647_2_gram86_right := by decide +kernel

private def box36647_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram86_left.bind (run row36647Orientation.signs 8 0xa482a452821082a681a6a465a2654265a16586948654615464526152))).map Grid.toRows)
private def box36647_2_gram87_run0 : Option (Grid 11) := box36647_2_gram87_run0Rows.map Grid.ofRows
private theorem box36647_2_gram87_run0_eq : (box36647_2_gram86_left.bind (run row36647Orientation.signs 8 0xa482a452821082a681a6a465a2654265a16586948654615464526152)) = box36647_2_gram87_run0 := by decide +kernel

private def box36647_2_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram87_run0.bind (run row36647Orientation.signs 6 0xa482a452821082a681a6a465))).map Grid.toRows)
private def box36647_2_gram87_run8 : Option (Grid 11) := box36647_2_gram87_run8Rows.map Grid.ofRows
private theorem box36647_2_gram87_run8_eq : (box36647_2_gram87_run0.bind (run row36647Orientation.signs 6 0xa482a452821082a681a6a465)) = box36647_2_gram87_run8 := by decide +kernel

private theorem box36647_2_gram87_run : box36647_2_gram86_left.bind (run row36647Orientation.signs 14 0xa482a452821082a681a6a465a2654265a16586948654615464526152) = box36647_2_gram87_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa482a452821082a681a6a465a2654265a16586948654615464526152 box36647_2_gram87_run0_eq (box36647_2_gram87_run8_eq)

def box36647_2_gram87 : Tree 11 := .close 14 0xa482a452821082a681a6a465a2654265a16586948654615464526152
private theorem box36647_2_gram87_checked : box36647_2_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram86_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram87_run (by decide +kernel)

private def box36647_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram86_right.bind (run row36647Orientation.signs 8 0xa654a482a452821082a981a69276a2654265a165615476518210))).map Grid.toRows)
private def box36647_2_gram88_run0 : Option (Grid 11) := box36647_2_gram88_run0Rows.map Grid.ofRows
private theorem box36647_2_gram88_run0_eq : (box36647_2_gram86_right.bind (run row36647Orientation.signs 8 0xa654a482a452821082a981a69276a2654265a165615476518210)) = box36647_2_gram88_run0 := by decide +kernel

private def box36647_2_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram88_run0.bind (run row36647Orientation.signs 5 0xa654a482a452821082a9))).map Grid.toRows)
private def box36647_2_gram88_run8 : Option (Grid 11) := box36647_2_gram88_run8Rows.map Grid.ofRows
private theorem box36647_2_gram88_run8_eq : (box36647_2_gram88_run0.bind (run row36647Orientation.signs 5 0xa654a482a452821082a9)) = box36647_2_gram88_run8 := by decide +kernel

private theorem box36647_2_gram88_run : box36647_2_gram86_right.bind (run row36647Orientation.signs 13 0xa654a482a452821082a981a69276a2654265a165615476518210) = box36647_2_gram88_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa654a482a452821082a981a69276a2654265a165615476518210 box36647_2_gram88_run0_eq (box36647_2_gram88_run8_eq)

def box36647_2_gram88 : Tree 11 := .close 13 0xa654a482a452821082a981a69276a2654265a165615476518210
private theorem box36647_2_gram88_checked : box36647_2_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram86_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram88_run (by decide +kernel)

def box36647_2_gram86 : Tree 11 := .split 27 0x85a6804186a99854a96181a6915461546152405150218694a964956421546452425185a621a68694619491546452425121a642659564 5 6 (130949914761344) box36647_2_gram87 box36647_2_gram88
private theorem box36647_2_gram86_checked : box36647_2_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram84_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram86_run box36647_2_gram86_left_eq box36647_2_gram86_right_eq box36647_2_gram87_checked box36647_2_gram88_checked

def box36647_2_gram84 : Tree 11 := .split 2 0x42a6a265 4 5 (27658051774158) box36647_2_gram85 box36647_2_gram86
private theorem box36647_2_gram84_checked : box36647_2_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram80_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram84_run box36647_2_gram84_left_eq box36647_2_gram84_right_eq box36647_2_gram85_checked box36647_2_gram86_checked

def box36647_2_gram80 : Tree 11 := .split 6 0x619498649154a49686949564 5 6 (118038431887946) box36647_2_gram81 box36647_2_gram84
private theorem box36647_2_gram80_checked : box36647_2_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram79_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram80_run box36647_2_gram80_left_eq box36647_2_gram80_right_eq box36647_2_gram81_checked box36647_2_gram84_checked

private def box36647_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram79_right.bind (run row36647Orientation.signs 8 0x21a661949154615242a621a661949564))).map Grid.toRows)
private def box36647_2_gram89_run0 : Option (Grid 11) := box36647_2_gram89_run0Rows.map Grid.ofRows
private theorem box36647_2_gram89_run0_eq : (box36647_2_gram79_right.bind (run row36647Orientation.signs 8 0x21a661949154615242a621a661949564)) = box36647_2_gram89_run0 := by decide +kernel

private theorem box36647_2_gram89_run : box36647_2_gram79_right.bind (run row36647Orientation.signs 8 0x21a661949154615242a621a661949564) = box36647_2_gram89_run0 :=
  box36647_2_gram89_run0_eq

private def box36647_2_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram89_run0 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram89_left : Option (Grid 11) := box36647_2_gram89_leftRows.map Grid.ofRows
private theorem box36647_2_gram89_left_eq : splitChild? row36647Orientation.signs box36647_2_gram89_run0 0 0 5 6 (118038431887946) false = box36647_2_gram89_left := by decide +kernel

private def box36647_2_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram89_run0 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram89_right : Option (Grid 11) := box36647_2_gram89_rightRows.map Grid.ofRows
private theorem box36647_2_gram89_right_eq : splitChild? row36647Orientation.signs box36647_2_gram89_run0 0 0 5 6 (118038431887946) true = box36647_2_gram89_right := by decide +kernel

private def box36647_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram89_left.bind (run row36647Orientation.signs 3 0x654161546152))).map Grid.toRows)
private def box36647_2_gram90_run0 : Option (Grid 11) := box36647_2_gram90_run0Rows.map Grid.ofRows
private theorem box36647_2_gram90_run0_eq : (box36647_2_gram89_left.bind (run row36647Orientation.signs 3 0x654161546152)) = box36647_2_gram90_run0 := by decide +kernel

private theorem box36647_2_gram90_run : box36647_2_gram89_left.bind (run row36647Orientation.signs 3 0x654161546152) = box36647_2_gram90_run0 :=
  box36647_2_gram90_run0_eq

def box36647_2_gram90 : Tree 11 := .close 3 0x654161546152
private theorem box36647_2_gram90_checked : box36647_2_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram89_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram90_run (by decide +kernel)

private def box36647_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram89_right.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_2_gram91_run0 : Option (Grid 11) := box36647_2_gram91_run0Rows.map Grid.ofRows
private theorem box36647_2_gram91_run0_eq : (box36647_2_gram89_right.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_2_gram91_run0 := by decide +kernel

private theorem box36647_2_gram91_run : box36647_2_gram89_right.bind (run row36647Orientation.signs 3 0x654242514265) = box36647_2_gram91_run0 :=
  box36647_2_gram91_run0_eq

def box36647_2_gram91 : Tree 11 := .close 3 0x654242514265
private theorem box36647_2_gram91_checked : box36647_2_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram89_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram91_run (by decide +kernel)

def box36647_2_gram89 : Tree 11 := .split 8 0x21a661949154615242a621a661949564 5 6 (118038431887946) box36647_2_gram90 box36647_2_gram91
private theorem box36647_2_gram89_checked : box36647_2_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram79_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram89_run box36647_2_gram89_left_eq box36647_2_gram89_right_eq box36647_2_gram90_checked box36647_2_gram91_checked

def box36647_2_gram79 : Tree 11 := .split 0 0x0 4 6 (-169684363381541) box36647_2_gram80 box36647_2_gram89
private theorem box36647_2_gram79_checked : box36647_2_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram67_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram79_run box36647_2_gram79_left_eq box36647_2_gram79_right_eq box36647_2_gram80_checked box36647_2_gram89_checked

def box36647_2_gram67 : Tree 11 := .split 2 0xa4968694 4 5 (14746568900760) box36647_2_gram68 box36647_2_gram79
private theorem box36647_2_gram67_checked : box36647_2_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram66_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram67_run box36647_2_gram67_left_eq box36647_2_gram67_right_eq box36647_2_gram68_checked box36647_2_gram79_checked

private def box36647_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram66_right.bind (run row36647Orientation.signs 5 0xa45221a6426542a66194))).map Grid.toRows)
private def box36647_2_gram92_run0 : Option (Grid 11) := box36647_2_gram92_run0Rows.map Grid.ofRows
private theorem box36647_2_gram92_run0_eq : (box36647_2_gram66_right.bind (run row36647Orientation.signs 5 0xa45221a6426542a66194)) = box36647_2_gram92_run0 := by decide +kernel

private theorem box36647_2_gram92_run : box36647_2_gram66_right.bind (run row36647Orientation.signs 5 0xa45221a6426542a66194) = box36647_2_gram92_run0 :=
  box36647_2_gram92_run0_eq

private def box36647_2_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram92_run0 0 0 4 5 (14746568900760) false).map Grid.toRows)
private def box36647_2_gram92_left : Option (Grid 11) := box36647_2_gram92_leftRows.map Grid.ofRows
private theorem box36647_2_gram92_left_eq : splitChild? row36647Orientation.signs box36647_2_gram92_run0 0 0 4 5 (14746568900760) false = box36647_2_gram92_left := by decide +kernel

private def box36647_2_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram92_run0 0 0 4 5 (14746568900760) true).map Grid.toRows)
private def box36647_2_gram92_right : Option (Grid 11) := box36647_2_gram92_rightRows.map Grid.ofRows
private theorem box36647_2_gram92_right_eq : splitChild? row36647Orientation.signs box36647_2_gram92_run0 0 0 4 5 (14746568900760) true = box36647_2_gram92_right := by decide +kernel

private def box36647_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram92_left.bind (run row36647Orientation.signs 8 0x8194986491646152216561949154615221a6a4656194956491544251))).map Grid.toRows)
private def box36647_2_gram93_run0 : Option (Grid 11) := box36647_2_gram93_run0Rows.map Grid.ofRows
private theorem box36647_2_gram93_run0_eq : (box36647_2_gram92_left.bind (run row36647Orientation.signs 8 0x8194986491646152216561949154615221a6a4656194956491544251)) = box36647_2_gram93_run0 := by decide +kernel

private def box36647_2_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram93_run0.bind (run row36647Orientation.signs 6 0x819498649164615221656194))).map Grid.toRows)
private def box36647_2_gram93_run8 : Option (Grid 11) := box36647_2_gram93_run8Rows.map Grid.ofRows
private theorem box36647_2_gram93_run8_eq : (box36647_2_gram93_run0.bind (run row36647Orientation.signs 6 0x819498649164615221656194)) = box36647_2_gram93_run8 := by decide +kernel

private theorem box36647_2_gram93_run : box36647_2_gram92_left.bind (run row36647Orientation.signs 14 0x8194986491646152216561949154615221a6a4656194956491544251) = box36647_2_gram93_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x8194986491646152216561949154615221a6a4656194956491544251 box36647_2_gram93_run0_eq (box36647_2_gram93_run8_eq)

private def box36647_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram93_run8 0 0 4 6 (-118038431887948) false).map Grid.toRows)
private def box36647_2_gram93_left : Option (Grid 11) := box36647_2_gram93_leftRows.map Grid.ofRows
private theorem box36647_2_gram93_left_eq : splitChild? row36647Orientation.signs box36647_2_gram93_run8 0 0 4 6 (-118038431887948) false = box36647_2_gram93_left := by decide +kernel

private def box36647_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram93_run8 0 0 4 6 (-118038431887948) true).map Grid.toRows)
private def box36647_2_gram93_right : Option (Grid 11) := box36647_2_gram93_rightRows.map Grid.ofRows
private theorem box36647_2_gram93_right_eq : splitChild? row36647Orientation.signs box36647_2_gram93_run8 0 0 4 6 (-118038431887948) true = box36647_2_gram93_right := by decide +kernel

private def box36647_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram93_left.bind (run row36647Orientation.signs 7 0xa96486a181644051502121656194))).map Grid.toRows)
private def box36647_2_gram94_run0 : Option (Grid 11) := box36647_2_gram94_run0Rows.map Grid.ofRows
private theorem box36647_2_gram94_run0_eq : (box36647_2_gram93_left.bind (run row36647Orientation.signs 7 0xa96486a181644051502121656194)) = box36647_2_gram94_run0 := by decide +kernel

private theorem box36647_2_gram94_run : box36647_2_gram93_left.bind (run row36647Orientation.signs 7 0xa96486a181644051502121656194) = box36647_2_gram94_run0 :=
  box36647_2_gram94_run0_eq

private def box36647_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram94_run0 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram94_left : Option (Grid 11) := box36647_2_gram94_leftRows.map Grid.ofRows
private theorem box36647_2_gram94_left_eq : splitChild? row36647Orientation.signs box36647_2_gram94_run0 0 0 5 6 (118038431887946) false = box36647_2_gram94_left := by decide +kernel

private def box36647_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram94_run0 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram94_right : Option (Grid 11) := box36647_2_gram94_rightRows.map Grid.ofRows
private theorem box36647_2_gram94_right_eq : splitChild? row36647Orientation.signs box36647_2_gram94_run0 0 0 5 6 (118038431887946) true = box36647_2_gram94_right := by decide +kernel

private def box36647_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram94_left.bind (run row36647Orientation.signs 8 0xa120a098809690869864a0626052a961506190416041a265a165216591646152))).map Grid.toRows)
private def box36647_2_gram95_run0 : Option (Grid 11) := box36647_2_gram95_run0Rows.map Grid.ofRows
private theorem box36647_2_gram95_run0_eq : (box36647_2_gram94_left.bind (run row36647Orientation.signs 8 0xa120a098809690869864a0626052a961506190416041a265a165216591646152)) = box36647_2_gram95_run0 := by decide +kernel

private def box36647_2_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram95_run0.bind (run row36647Orientation.signs 8 0xa120a098809690869864a0626052a961))).map Grid.toRows)
private def box36647_2_gram95_run8 : Option (Grid 11) := box36647_2_gram95_run8Rows.map Grid.ofRows
private theorem box36647_2_gram95_run8_eq : (box36647_2_gram95_run0.bind (run row36647Orientation.signs 8 0xa120a098809690869864a0626052a961)) = box36647_2_gram95_run8 := by decide +kernel

private theorem box36647_2_gram95_run : box36647_2_gram94_left.bind (run row36647Orientation.signs 16 0xa120a098809690869864a0626052a961506190416041a265a165216591646152) = box36647_2_gram95_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0xa120a098809690869864a0626052a961506190416041a265a165216591646152 box36647_2_gram95_run0_eq (box36647_2_gram95_run8_eq)

def box36647_2_gram95 : Tree 11 := .close 16 0xa120a098809690869864a0626052a961506190416041a265a165216591646152
private theorem box36647_2_gram95_checked : box36647_2_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram94_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram95_run (by decide +kernel)

private def box36647_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram94_right.bind (run row36647Orientation.signs 8 0xa065a084506260528061506140616041a4654065615260525061))).map Grid.toRows)
private def box36647_2_gram96_run0 : Option (Grid 11) := box36647_2_gram96_run0Rows.map Grid.ofRows
private theorem box36647_2_gram96_run0_eq : (box36647_2_gram94_right.bind (run row36647Orientation.signs 8 0xa065a084506260528061506140616041a4654065615260525061)) = box36647_2_gram96_run0 := by decide +kernel

private def box36647_2_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram96_run0.bind (run row36647Orientation.signs 5 0xa065a084506260528061))).map Grid.toRows)
private def box36647_2_gram96_run8 : Option (Grid 11) := box36647_2_gram96_run8Rows.map Grid.ofRows
private theorem box36647_2_gram96_run8_eq : (box36647_2_gram96_run0.bind (run row36647Orientation.signs 5 0xa065a084506260528061)) = box36647_2_gram96_run8 := by decide +kernel

private theorem box36647_2_gram96_run : box36647_2_gram94_right.bind (run row36647Orientation.signs 13 0xa065a084506260528061506140616041a4654065615260525061) = box36647_2_gram96_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa065a084506260528061506140616041a4654065615260525061 box36647_2_gram96_run0_eq (box36647_2_gram96_run8_eq)

def box36647_2_gram96 : Tree 11 := .close 13 0xa065a084506260528061506140616041a4654065615260525061
private theorem box36647_2_gram96_checked : box36647_2_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram94_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram96_run (by decide +kernel)

def box36647_2_gram94 : Tree 11 := .split 7 0xa96486a181644051502121656194 5 6 (118038431887946) box36647_2_gram95 box36647_2_gram96
private theorem box36647_2_gram94_checked : box36647_2_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram93_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram94_run box36647_2_gram94_left_eq box36647_2_gram94_right_eq box36647_2_gram95_checked box36647_2_gram96_checked

private def box36647_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram93_right.bind (run row36647Orientation.signs 8 0x60525061604140515021216561946542))).map Grid.toRows)
private def box36647_2_gram97_run0 : Option (Grid 11) := box36647_2_gram97_run0Rows.map Grid.ofRows
private theorem box36647_2_gram97_run0_eq : (box36647_2_gram93_right.bind (run row36647Orientation.signs 8 0x60525061604140515021216561946542)) = box36647_2_gram97_run0 := by decide +kernel

private theorem box36647_2_gram97_run : box36647_2_gram93_right.bind (run row36647Orientation.signs 8 0x60525061604140515021216561946542) = box36647_2_gram97_run0 :=
  box36647_2_gram97_run0_eq

def box36647_2_gram97 : Tree 11 := .close 8 0x60525061604140515021216561946542
private theorem box36647_2_gram97_checked : box36647_2_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram93_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram97_run (by decide +kernel)

def box36647_2_gram93 : Tree 11 := .split 14 0x8194986491646152216561949154615221a6a4656194956491544251 4 6 (-118038431887948) box36647_2_gram94 box36647_2_gram97
private theorem box36647_2_gram93_checked : box36647_2_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram92_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram93_run box36647_2_gram93_left_eq box36647_2_gram93_right_eq box36647_2_gram94_checked box36647_2_gram97_checked

private def box36647_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram92_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_2_gram98_run0 : Option (Grid 11) := box36647_2_gram98_run0Rows.map Grid.ofRows
private theorem box36647_2_gram98_run0_eq : (box36647_2_gram92_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_2_gram98_run0 := by decide +kernel

private theorem box36647_2_gram98_run : box36647_2_gram92_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_2_gram98_run0 :=
  box36647_2_gram98_run0_eq

def box36647_2_gram98 : Tree 11 := .close 2 0x65424251
private theorem box36647_2_gram98_checked : box36647_2_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram92_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram98_run (by decide +kernel)

def box36647_2_gram92 : Tree 11 := .split 5 0xa45221a6426542a66194 4 5 (14746568900760) box36647_2_gram93 box36647_2_gram98
private theorem box36647_2_gram92_checked : box36647_2_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram66_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram92_run box36647_2_gram92_left_eq box36647_2_gram92_right_eq box36647_2_gram93_checked box36647_2_gram98_checked

def box36647_2_gram66 : Tree 11 := .split 2 0x91544251 4 6 (-143861397634744) box36647_2_gram67 box36647_2_gram92
theorem box36647_2_gram66_checked : box36647_2_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram65_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram66_run box36647_2_gram66_left_eq box36647_2_gram66_right_eq box36647_2_gram67_checked box36647_2_gram92_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
