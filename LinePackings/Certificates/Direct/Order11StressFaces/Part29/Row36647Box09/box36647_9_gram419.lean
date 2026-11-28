module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram418_left.bind (run row36647Orientation.signs 5 0x90419154a45140515041))).map Grid.toRows)
private def box36647_9_gram419_run0 : Option (Grid 11) := box36647_9_gram419_run0Rows.map Grid.ofRows
private theorem box36647_9_gram419_run0_eq : (box36647_9_gram418_left.bind (run row36647Orientation.signs 5 0x90419154a45140515041)) = box36647_9_gram419_run0 := by decide +kernel

private theorem box36647_9_gram419_run : box36647_9_gram418_left.bind (run row36647Orientation.signs 5 0x90419154a45140515041) = box36647_9_gram419_run0 :=
  box36647_9_gram419_run0_eq

private def box36647_9_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram419_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram419_left : Option (Grid 11) := box36647_9_gram419_leftRows.map Grid.ofRows
private theorem box36647_9_gram419_left_eq : splitChild? row36647Orientation.signs box36647_9_gram419_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram419_left := by decide +kernel

private def box36647_9_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram419_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram419_right : Option (Grid 11) := box36647_9_gram419_rightRows.map Grid.ofRows
private theorem box36647_9_gram419_right_eq : splitChild? row36647Orientation.signs box36647_9_gram419_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram419_right := by decide +kernel

private def box36647_9_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram419_left.bind (run row36647Orientation.signs 3 0x429686946194))).map Grid.toRows)
private def box36647_9_gram420_run0 : Option (Grid 11) := box36647_9_gram420_run0Rows.map Grid.ofRows
private theorem box36647_9_gram420_run0_eq : (box36647_9_gram419_left.bind (run row36647Orientation.signs 3 0x429686946194)) = box36647_9_gram420_run0 := by decide +kernel

private theorem box36647_9_gram420_run : box36647_9_gram419_left.bind (run row36647Orientation.signs 3 0x429686946194) = box36647_9_gram420_run0 :=
  box36647_9_gram420_run0_eq

private def box36647_9_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram420_run0 0 0 5 6 (185942216481569) false).map Grid.toRows)
private def box36647_9_gram420_left : Option (Grid 11) := box36647_9_gram420_leftRows.map Grid.ofRows
private theorem box36647_9_gram420_left_eq : splitChild? row36647Orientation.signs box36647_9_gram420_run0 0 0 5 6 (185942216481569) false = box36647_9_gram420_left := by decide +kernel

private def box36647_9_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram420_run0 0 0 5 6 (185942216481569) true).map Grid.toRows)
private def box36647_9_gram420_right : Option (Grid 11) := box36647_9_gram420_rightRows.map Grid.ofRows
private theorem box36647_9_gram420_right_eq : splitChild? row36647Orientation.signs box36647_9_gram420_run0 0 0 5 6 (185942216481569) true = box36647_9_gram420_right := by decide +kernel

private def box36647_9_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram420_left.bind (run row36647Orientation.signs 7 0x85a64276749676a5a75282a6a265))).map Grid.toRows)
private def box36647_9_gram421_run0 : Option (Grid 11) := box36647_9_gram421_run0Rows.map Grid.ofRows
private theorem box36647_9_gram421_run0_eq : (box36647_9_gram420_left.bind (run row36647Orientation.signs 7 0x85a64276749676a5a75282a6a265)) = box36647_9_gram421_run0 := by decide +kernel

private theorem box36647_9_gram421_run : box36647_9_gram420_left.bind (run row36647Orientation.signs 7 0x85a64276749676a5a75282a6a265) = box36647_9_gram421_run0 :=
  box36647_9_gram421_run0_eq

private def box36647_9_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram421_run0 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram421_left : Option (Grid 11) := box36647_9_gram421_leftRows.map Grid.ofRows
private theorem box36647_9_gram421_left_eq : splitChild? row36647Orientation.signs box36647_9_gram421_run0 0 0 4 5 (9903862959273) false = box36647_9_gram421_left := by decide +kernel

private def box36647_9_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram421_run0 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram421_right : Option (Grid 11) := box36647_9_gram421_rightRows.map Grid.ofRows
private theorem box36647_9_gram421_right_eq : splitChild? row36647Orientation.signs box36647_9_gram421_run0 0 0 4 5 (9903862959273) true = box36647_9_gram421_right := by decide +kernel

private def box36647_9_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram421_left.bind (run row36647Orientation.signs 8 0x9041405180959854905450626052405185a686a5a4659564915450626052a4515041))).map Grid.toRows)
private def box36647_9_gram422_run0 : Option (Grid 11) := box36647_9_gram422_run0Rows.map Grid.ofRows
private theorem box36647_9_gram422_run0_eq : (box36647_9_gram421_left.bind (run row36647Orientation.signs 8 0x9041405180959854905450626052405185a686a5a4659564915450626052a4515041)) = box36647_9_gram422_run0 := by decide +kernel

private def box36647_9_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram422_run0.bind (run row36647Orientation.signs 8 0x9041405180959854905450626052405185a6))).map Grid.toRows)
private def box36647_9_gram422_run8 : Option (Grid 11) := box36647_9_gram422_run8Rows.map Grid.ofRows
private theorem box36647_9_gram422_run8_eq : (box36647_9_gram422_run0.bind (run row36647Orientation.signs 8 0x9041405180959854905450626052405185a6)) = box36647_9_gram422_run8 := by decide +kernel

private def box36647_9_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram422_run8.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_9_gram422_run16 : Option (Grid 11) := box36647_9_gram422_run16Rows.map Grid.ofRows
private theorem box36647_9_gram422_run16_eq : (box36647_9_gram422_run8.bind (run row36647Orientation.signs 1 0x9041)) = box36647_9_gram422_run16 := by decide +kernel

private theorem box36647_9_gram422_run : box36647_9_gram421_left.bind (run row36647Orientation.signs 17 0x9041405180959854905450626052405185a686a5a4659564915450626052a4515041) = box36647_9_gram422_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x9041405180959854905450626052405185a686a5a4659564915450626052a4515041 box36647_9_gram422_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x9041405180959854905450626052405185a6 box36647_9_gram422_run8_eq (box36647_9_gram422_run16_eq))

private def box36647_9_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram422_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram422_left : Option (Grid 11) := box36647_9_gram422_leftRows.map Grid.ofRows
private theorem box36647_9_gram422_left_eq : splitChild? row36647Orientation.signs box36647_9_gram422_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram422_left := by decide +kernel

private def box36647_9_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram422_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram422_right : Option (Grid 11) := box36647_9_gram422_rightRows.map Grid.ofRows
private theorem box36647_9_gram422_right_eq : splitChild? row36647Orientation.signs box36647_9_gram422_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram422_right := by decide +kernel

private def box36647_9_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram422_left.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a981a642963176217680956194a96498549254915450626052506185a94375a46574654265716586946194a96495648154))).map Grid.toRows)
private def box36647_9_gram423_run0 : Option (Grid 11) := box36647_9_gram423_run0Rows.map Grid.ofRows
private theorem box36647_9_gram423_run0_eq : (box36647_9_gram422_left.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a981a642963176217680956194a96498549254915450626052506185a94375a46574654265716586946194a96495648154)) = box36647_9_gram423_run0 := by decide +kernel

private def box36647_9_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram423_run0.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a981a642963176217680956194a96498549254915450626052506185a94375a465))).map Grid.toRows)
private def box36647_9_gram423_run8 : Option (Grid 11) := box36647_9_gram423_run8Rows.map Grid.ofRows
private theorem box36647_9_gram423_run8_eq : (box36647_9_gram423_run0.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a981a642963176217680956194a96498549254915450626052506185a94375a465)) = box36647_9_gram423_run8 := by decide +kernel

private def box36647_9_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram423_run8.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a981a642963176217680956194a9649854))).map Grid.toRows)
private def box36647_9_gram423_run16 : Option (Grid 11) := box36647_9_gram423_run16Rows.map Grid.ofRows
private theorem box36647_9_gram423_run16_eq : (box36647_9_gram423_run8.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a981a642963176217680956194a9649854)) = box36647_9_gram423_run16 := by decide +kernel

private def box36647_9_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram423_run16.bind (run row36647Orientation.signs 7 0xa382a372a342a3213280821082a9))).map Grid.toRows)
private def box36647_9_gram423_run24 : Option (Grid 11) := box36647_9_gram423_run24Rows.map Grid.ofRows
private theorem box36647_9_gram423_run24_eq : (box36647_9_gram423_run16.bind (run row36647Orientation.signs 7 0xa382a372a342a3213280821082a9)) = box36647_9_gram423_run24 := by decide +kernel

private theorem box36647_9_gram423_run : box36647_9_gram422_left.bind (run row36647Orientation.signs 31 0xa382a372a342a3213280821082a981a642963176217680956194a96498549254915450626052506185a94375a46574654265716586946194a96495648154) = box36647_9_gram423_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa382a372a342a3213280821082a981a642963176217680956194a96498549254915450626052506185a94375a46574654265716586946194a96495648154 box36647_9_gram423_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa382a372a342a3213280821082a981a642963176217680956194a96498549254915450626052506185a94375a465 box36647_9_gram423_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa382a372a342a3213280821082a981a642963176217680956194a9649854 box36647_9_gram423_run16_eq (box36647_9_gram423_run24_eq)))

def box36647_9_gram423 : Tree 11 := .close 31 0xa382a372a342a3213280821082a981a642963176217680956194a96498549254915450626052506185a94375a46574654265716586946194a96495648154
private theorem box36647_9_gram423_checked : box36647_9_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram422_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram423_run (by decide +kernel)

private def box36647_9_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram422_right.bind (run row36647Orientation.signs 8 0x8642821082a942a881a686a581548542821085a981a6217686946194a964985491548154805485a982a9a4654265a9649564))).map Grid.toRows)
private def box36647_9_gram424_run0 : Option (Grid 11) := box36647_9_gram424_run0Rows.map Grid.ofRows
private theorem box36647_9_gram424_run0_eq : (box36647_9_gram422_right.bind (run row36647Orientation.signs 8 0x8642821082a942a881a686a581548542821085a981a6217686946194a964985491548154805485a982a9a4654265a9649564)) = box36647_9_gram424_run0 := by decide +kernel

private def box36647_9_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram424_run0.bind (run row36647Orientation.signs 8 0x8642821082a942a881a686a581548542821085a981a6217686946194a96498549154))).map Grid.toRows)
private def box36647_9_gram424_run8 : Option (Grid 11) := box36647_9_gram424_run8Rows.map Grid.ofRows
private theorem box36647_9_gram424_run8_eq : (box36647_9_gram424_run0.bind (run row36647Orientation.signs 8 0x8642821082a942a881a686a581548542821085a981a6217686946194a96498549154)) = box36647_9_gram424_run8 := by decide +kernel

private def box36647_9_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram424_run8.bind (run row36647Orientation.signs 8 0x8642821082a942a881a686a5815485428210))).map Grid.toRows)
private def box36647_9_gram424_run16 : Option (Grid 11) := box36647_9_gram424_run16Rows.map Grid.ofRows
private theorem box36647_9_gram424_run16_eq : (box36647_9_gram424_run8.bind (run row36647Orientation.signs 8 0x8642821082a942a881a686a5815485428210)) = box36647_9_gram424_run16 := by decide +kernel

private def box36647_9_gram424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram424_run16.bind (run row36647Orientation.signs 1 0x8642))).map Grid.toRows)
private def box36647_9_gram424_run24 : Option (Grid 11) := box36647_9_gram424_run24Rows.map Grid.ofRows
private theorem box36647_9_gram424_run24_eq : (box36647_9_gram424_run16.bind (run row36647Orientation.signs 1 0x8642)) = box36647_9_gram424_run24 := by decide +kernel

private theorem box36647_9_gram424_run : box36647_9_gram422_right.bind (run row36647Orientation.signs 25 0x8642821082a942a881a686a581548542821085a981a6217686946194a964985491548154805485a982a9a4654265a9649564) = box36647_9_gram424_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x8642821082a942a881a686a581548542821085a981a6217686946194a964985491548154805485a982a9a4654265a9649564 box36647_9_gram424_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x8642821082a942a881a686a581548542821085a981a6217686946194a96498549154 box36647_9_gram424_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x8642821082a942a881a686a5815485428210 box36647_9_gram424_run16_eq (box36647_9_gram424_run24_eq)))

def box36647_9_gram424 : Tree 11 := .close 25 0x8642821082a942a881a686a581548542821085a981a6217686946194a964985491548154805485a982a9a4654265a9649564
private theorem box36647_9_gram424_checked : box36647_9_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram422_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram424_run (by decide +kernel)

def box36647_9_gram422 : Tree 11 := .split 17 0x9041405180959854905450626052405185a686a5a4659564915450626052a4515041 4 6 (-185942216481570) box36647_9_gram423 box36647_9_gram424
private theorem box36647_9_gram422_checked : box36647_9_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram421_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram422_run box36647_9_gram422_left_eq box36647_9_gram422_right_eq box36647_9_gram423_checked box36647_9_gram424_checked

private def box36647_9_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram421_right.bind (run row36647Orientation.signs 8 0x9154405186a595645062605242515041))).map Grid.toRows)
private def box36647_9_gram425_run0 : Option (Grid 11) := box36647_9_gram425_run0Rows.map Grid.ofRows
private theorem box36647_9_gram425_run0_eq : (box36647_9_gram421_right.bind (run row36647Orientation.signs 8 0x9154405186a595645062605242515041)) = box36647_9_gram425_run0 := by decide +kernel

private theorem box36647_9_gram425_run : box36647_9_gram421_right.bind (run row36647Orientation.signs 8 0x9154405186a595645062605242515041) = box36647_9_gram425_run0 :=
  box36647_9_gram425_run0_eq

private def box36647_9_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram425_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram425_left : Option (Grid 11) := box36647_9_gram425_leftRows.map Grid.ofRows
private theorem box36647_9_gram425_left_eq : splitChild? row36647Orientation.signs box36647_9_gram425_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram425_left := by decide +kernel

private def box36647_9_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram425_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram425_right : Option (Grid 11) := box36647_9_gram425_rightRows.map Grid.ofRows
private theorem box36647_9_gram425_right_eq : splitChild? row36647Orientation.signs box36647_9_gram425_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram425_right := by decide +kernel

private def box36647_9_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram425_left.bind (run row36647Orientation.signs 8 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061905185a6429686a56194a9649254915450626052506185a64265869461949564))).map Grid.toRows)
private def box36647_9_gram426_run0 : Option (Grid 11) := box36647_9_gram426_run0Rows.map Grid.ofRows
private theorem box36647_9_gram426_run0_eq : (box36647_9_gram425_left.bind (run row36647Orientation.signs 8 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061905185a6429686a56194a9649254915450626052506185a64265869461949564)) = box36647_9_gram426_run0 := by decide +kernel

private def box36647_9_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram426_run0.bind (run row36647Orientation.signs 8 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061905185a6429686a56194a96492549154))).map Grid.toRows)
private def box36647_9_gram426_run8 : Option (Grid 11) := box36647_9_gram426_run8Rows.map Grid.ofRows
private theorem box36647_9_gram426_run8_eq : (box36647_9_gram426_run0.bind (run row36647Orientation.signs 8 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061905185a6429686a56194a96492549154)) = box36647_9_gram426_run8 := by decide +kernel

private def box36647_9_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram426_run8.bind (run row36647Orientation.signs 8 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061))).map Grid.toRows)
private def box36647_9_gram426_run16 : Option (Grid 11) := box36647_9_gram426_run16Rows.map Grid.ofRows
private theorem box36647_9_gram426_run16_eq : (box36647_9_gram426_run8.bind (run row36647Orientation.signs 8 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061)) = box36647_9_gram426_run16 := by decide +kernel

private def box36647_9_gram426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram426_run16.bind (run row36647Orientation.signs 8 0x80545042408140518120821085a982a981a921a94296))).map Grid.toRows)
private def box36647_9_gram426_run24 : Option (Grid 11) := box36647_9_gram426_run24Rows.map Grid.ofRows
private theorem box36647_9_gram426_run24_eq : (box36647_9_gram426_run16.bind (run row36647Orientation.signs 8 0x80545042408140518120821085a982a981a921a94296)) = box36647_9_gram426_run24 := by decide +kernel

private def box36647_9_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram426_run24.bind (run row36647Orientation.signs 3 0x805450424081))).map Grid.toRows)
private def box36647_9_gram426_run32 : Option (Grid 11) := box36647_9_gram426_run32Rows.map Grid.ofRows
private theorem box36647_9_gram426_run32_eq : (box36647_9_gram426_run24.bind (run row36647Orientation.signs 3 0x805450424081)) = box36647_9_gram426_run32 := by decide +kernel

private theorem box36647_9_gram426_run : box36647_9_gram425_left.bind (run row36647Orientation.signs 35 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061905185a6429686a56194a9649254915450626052506185a64265869461949564) = box36647_9_gram426_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061905185a6429686a56194a9649254915450626052506185a64265869461949564 box36647_9_gram426_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061905185a6429686a56194a96492549154 box36647_9_gram426_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061 box36647_9_gram426_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x80545042408140518120821085a982a981a921a94296 box36647_9_gram426_run24_eq (box36647_9_gram426_run32_eq))))

def box36647_9_gram426 : Tree 11 := .close 35 0x80545042408140518120821085a982a981a921a94296927680959854925450626052a9615061905185a6429686a56194a9649254915450626052506185a64265869461949564
private theorem box36647_9_gram426_checked : box36647_9_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram425_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram426_run (by decide +kernel)

private def box36647_9_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram425_right.bind (run row36647Orientation.signs 8 0x42968095925485a942962176a964985492549054a46561949564))).map Grid.toRows)
private def box36647_9_gram427_run0 : Option (Grid 11) := box36647_9_gram427_run0Rows.map Grid.ofRows
private theorem box36647_9_gram427_run0_eq : (box36647_9_gram425_right.bind (run row36647Orientation.signs 8 0x42968095925485a942962176a964985492549054a46561949564)) = box36647_9_gram427_run0 := by decide +kernel

private def box36647_9_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram427_run0.bind (run row36647Orientation.signs 5 0x42968095925485a94296))).map Grid.toRows)
private def box36647_9_gram427_run8 : Option (Grid 11) := box36647_9_gram427_run8Rows.map Grid.ofRows
private theorem box36647_9_gram427_run8_eq : (box36647_9_gram427_run0.bind (run row36647Orientation.signs 5 0x42968095925485a94296)) = box36647_9_gram427_run8 := by decide +kernel

private theorem box36647_9_gram427_run : box36647_9_gram425_right.bind (run row36647Orientation.signs 13 0x42968095925485a942962176a964985492549054a46561949564) = box36647_9_gram427_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42968095925485a942962176a964985492549054a46561949564 box36647_9_gram427_run0_eq (box36647_9_gram427_run8_eq)

private def box36647_9_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram427_run8 0 0 4 5 (16190947013640) false).map Grid.toRows)
private def box36647_9_gram427_left : Option (Grid 11) := box36647_9_gram427_leftRows.map Grid.ofRows
private theorem box36647_9_gram427_left_eq : splitChild? row36647Orientation.signs box36647_9_gram427_run8 0 0 4 5 (16190947013640) false = box36647_9_gram427_left := by decide +kernel

private def box36647_9_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram427_run8 0 0 4 5 (16190947013640) true).map Grid.toRows)
private def box36647_9_gram427_right : Option (Grid 11) := box36647_9_gram427_rightRows.map Grid.ofRows
private theorem box36647_9_gram427_right_eq : splitChild? row36647Orientation.signs box36647_9_gram427_run8 0 0 4 5 (16190947013640) true = box36647_9_gram427_right := by decide +kernel

private def box36647_9_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram427_left.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a94296819521656194985492549154815480545062605240515041))).map Grid.toRows)
private def box36647_9_gram428_run0 : Option (Grid 11) := box36647_9_gram428_run0Rows.map Grid.ofRows
private theorem box36647_9_gram428_run0_eq : (box36647_9_gram427_left.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a94296819521656194985492549154815480545062605240515041)) = box36647_9_gram428_run0 := by decide +kernel

private def box36647_9_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram428_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a942968195216561949854))).map Grid.toRows)
private def box36647_9_gram428_run8 : Option (Grid 11) := box36647_9_gram428_run8Rows.map Grid.ofRows
private theorem box36647_9_gram428_run8_eq : (box36647_9_gram428_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a942968195216561949854)) = box36647_9_gram428_run8 := by decide +kernel

private def box36647_9_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram428_run8.bind (run row36647Orientation.signs 5 0x80545042408140518541))).map Grid.toRows)
private def box36647_9_gram428_run16 : Option (Grid 11) := box36647_9_gram428_run16Rows.map Grid.ofRows
private theorem box36647_9_gram428_run16_eq : (box36647_9_gram428_run8.bind (run row36647Orientation.signs 5 0x80545042408140518541)) = box36647_9_gram428_run16 := by decide +kernel

private theorem box36647_9_gram428_run : box36647_9_gram427_left.bind (run row36647Orientation.signs 21 0x805450424081405185418120821082a94296819521656194985492549154815480545062605240515041) = box36647_9_gram428_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x805450424081405185418120821082a94296819521656194985492549154815480545062605240515041 box36647_9_gram428_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x805450424081405185418120821082a942968195216561949854 box36647_9_gram428_run8_eq (box36647_9_gram428_run16_eq))

def box36647_9_gram428 : Tree 11 := .close 21 0x805450424081405185418120821082a94296819521656194985492549154815480545062605240515041
private theorem box36647_9_gram428_checked : box36647_9_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram427_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram428_run (by decide +kernel)

private def box36647_9_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram427_right.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9429681956194a96495649854925491548154615480545062a452605242515041))).map Grid.toRows)
private def box36647_9_gram429_run0 : Option (Grid 11) := box36647_9_gram429_run0Rows.map Grid.ofRows
private theorem box36647_9_gram429_run0_eq : (box36647_9_gram427_right.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9429681956194a96495649854925491548154615480545062a452605242515041)) = box36647_9_gram429_run0 := by decide +kernel

private def box36647_9_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram429_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9429681956194a9649564985492549154))).map Grid.toRows)
private def box36647_9_gram429_run8 : Option (Grid 11) := box36647_9_gram429_run8Rows.map Grid.ofRows
private theorem box36647_9_gram429_run8_eq : (box36647_9_gram429_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9429681956194a9649564985492549154)) = box36647_9_gram429_run8 := by decide +kernel

private def box36647_9_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram429_run8.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9))).map Grid.toRows)
private def box36647_9_gram429_run16 : Option (Grid 11) := box36647_9_gram429_run16Rows.map Grid.ofRows
private theorem box36647_9_gram429_run16_eq : (box36647_9_gram429_run8.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9)) = box36647_9_gram429_run16 := by decide +kernel

private def box36647_9_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram429_run16.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854605250424081a961))).map Grid.toRows)
private def box36647_9_gram429_run24 : Option (Grid 11) := box36647_9_gram429_run24Rows.map Grid.ofRows
private theorem box36647_9_gram429_run24_eq : (box36647_9_gram429_run16.bind (run row36647Orientation.signs 8 0xa0989085a065a08450849854605250424081a961)) = box36647_9_gram429_run24 := by decide +kernel

private def box36647_9_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram429_run24.bind (run row36647Orientation.signs 2 0xa0989085))).map Grid.toRows)
private def box36647_9_gram429_run32 : Option (Grid 11) := box36647_9_gram429_run32Rows.map Grid.ofRows
private theorem box36647_9_gram429_run32_eq : (box36647_9_gram429_run24.bind (run row36647Orientation.signs 2 0xa0989085)) = box36647_9_gram429_run32 := by decide +kernel

private theorem box36647_9_gram429_run : box36647_9_gram427_right.bind (run row36647Orientation.signs 34 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9429681956194a96495649854925491548154615480545062a452605242515041) = box36647_9_gram429_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9429681956194a96495649854925491548154615480545062a452605242515041 box36647_9_gram429_run0_eq (run_from_eq row36647Orientation.signs 8 18 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9429681956194a9649564985492549154 box36647_9_gram429_run8_eq (run_from_eq row36647Orientation.signs 8 10 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9 box36647_9_gram429_run16_eq (run_from_eq row36647Orientation.signs 8 2 0xa0989085a065a08450849854605250424081a961 box36647_9_gram429_run24_eq (box36647_9_gram429_run32_eq))))

def box36647_9_gram429 : Tree 11 := .close 34 0xa0989085a065a08450849854605250424081a96150619051405180418120821085a982a9429681956194a96495649854925491548154615480545062a452605242515041
private theorem box36647_9_gram429_checked : box36647_9_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram427_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram429_run (by decide +kernel)

def box36647_9_gram427 : Tree 11 := .split 13 0x42968095925485a942962176a964985492549054a46561949564 4 5 (16190947013640) box36647_9_gram428 box36647_9_gram429
private theorem box36647_9_gram427_checked : box36647_9_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram425_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram427_run box36647_9_gram427_left_eq box36647_9_gram427_right_eq box36647_9_gram428_checked box36647_9_gram429_checked

def box36647_9_gram425 : Tree 11 := .split 8 0x9154405186a595645062605242515041 4 6 (-185942216481570) box36647_9_gram426 box36647_9_gram427
private theorem box36647_9_gram425_checked : box36647_9_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram421_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram425_run box36647_9_gram425_left_eq box36647_9_gram425_right_eq box36647_9_gram426_checked box36647_9_gram427_checked

def box36647_9_gram421 : Tree 11 := .split 7 0x85a64276749676a5a75282a6a265 4 5 (9903862959273) box36647_9_gram422 box36647_9_gram425
private theorem box36647_9_gram421_checked : box36647_9_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram420_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram421_run box36647_9_gram421_left_eq box36647_9_gram421_right_eq box36647_9_gram422_checked box36647_9_gram425_checked

private def box36647_9_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram420_right.bind (run row36647Orientation.signs 8 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a17561756372a0726072a062a75260525061704185a682a6749676a5a7657465a2657165))).map Grid.toRows)
private def box36647_9_gram430_run0 : Option (Grid 11) := box36647_9_gram430_run0Rows.map Grid.ofRows
private theorem box36647_9_gram430_run0_eq : (box36647_9_gram420_right.bind (run row36647Orientation.signs 8 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a17561756372a0726072a062a75260525061704185a682a6749676a5a7657465a2657165)) = box36647_9_gram430_run0 := by decide +kernel

private def box36647_9_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram430_run0.bind (run row36647Orientation.signs 8 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a17561756372a0726072a062a752605250617041))).map Grid.toRows)
private def box36647_9_gram430_run8 : Option (Grid 11) := box36647_9_gram430_run8Rows.map Grid.ofRows
private theorem box36647_9_gram430_run8_eq : (box36647_9_gram430_run0.bind (run row36647Orientation.signs 8 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a17561756372a0726072a062a752605250617041)) = box36647_9_gram430_run8 := by decide +kernel

private def box36647_9_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram430_run8.bind (run row36647Orientation.signs 8 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a1756175))).map Grid.toRows)
private def box36647_9_gram430_run16 : Option (Grid 11) := box36647_9_gram430_run16Rows.map Grid.ofRows
private theorem box36647_9_gram430_run16_eq : (box36647_9_gram430_run8.bind (run row36647Orientation.signs 8 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a1756175)) = box36647_9_gram430_run16 := by decide +kernel

private def box36647_9_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram430_run16.bind (run row36647Orientation.signs 8 0xa482823082a942768095a475a9649854506232a190a13270))).map Grid.toRows)
private def box36647_9_gram430_run24 : Option (Grid 11) := box36647_9_gram430_run24Rows.map Grid.ofRows
private theorem box36647_9_gram430_run24_eq : (box36647_9_gram430_run16.bind (run row36647Orientation.signs 8 0xa482823082a942768095a475a9649854506232a190a13270)) = box36647_9_gram430_run24 := by decide +kernel

private def box36647_9_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram430_run24.bind (run row36647Orientation.signs 4 0xa482823082a94276))).map Grid.toRows)
private def box36647_9_gram430_run32 : Option (Grid 11) := box36647_9_gram430_run32Rows.map Grid.ofRows
private theorem box36647_9_gram430_run32_eq : (box36647_9_gram430_run24.bind (run row36647Orientation.signs 4 0xa482823082a94276)) = box36647_9_gram430_run32 := by decide +kernel

private theorem box36647_9_gram430_run : box36647_9_gram420_right.bind (run row36647Orientation.signs 36 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a17561756372a0726072a062a75260525061704185a682a6749676a5a7657465a2657165) = box36647_9_gram430_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a17561756372a0726072a062a75260525061704185a682a6749676a5a7657465a2657165 box36647_9_gram430_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a17561756372a0726072a062a752605250617041 box36647_9_gram430_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a1756175 box36647_9_gram430_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa482823082a942768095a475a9649854506232a190a13270 box36647_9_gram430_run24_eq (box36647_9_gram430_run32_eq))))

def box36647_9_gram430 : Tree 11 := .close 36 0xa482823082a942768095a475a9649854506232a190a1327085a674969576317686a576a5a17561756372a0726072a062a75260525061704185a682a6749676a5a7657465a2657165
private theorem box36647_9_gram430_checked : box36647_9_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram420_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram430_run (by decide +kernel)

def box36647_9_gram420 : Tree 11 := .split 3 0x429686946194 5 6 (185942216481569) box36647_9_gram421 box36647_9_gram430
private theorem box36647_9_gram420_checked : box36647_9_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram419_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram420_run box36647_9_gram420_left_eq box36647_9_gram420_right_eq box36647_9_gram421_checked box36647_9_gram430_checked

private def box36647_9_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram419_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_9_gram431_run0 : Option (Grid 11) := box36647_9_gram431_run0Rows.map Grid.ofRows
private theorem box36647_9_gram431_run0_eq : (box36647_9_gram419_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_9_gram431_run0 := by decide +kernel

private theorem box36647_9_gram431_run : box36647_9_gram419_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_9_gram431_run0 :=
  box36647_9_gram431_run0_eq

private def box36647_9_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram431_run0 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram431_left : Option (Grid 11) := box36647_9_gram431_leftRows.map Grid.ofRows
private theorem box36647_9_gram431_left_eq : splitChild? row36647Orientation.signs box36647_9_gram431_run0 0 0 4 6 (-160793880264100) false = box36647_9_gram431_left := by decide +kernel

private def box36647_9_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram431_run0 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram431_right : Option (Grid 11) := box36647_9_gram431_rightRows.map Grid.ofRows
private theorem box36647_9_gram431_right_eq : splitChild? row36647Orientation.signs box36647_9_gram431_run0 0 0 4 6 (-160793880264100) true = box36647_9_gram431_right := by decide +kernel

private def box36647_9_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram431_left.bind (run row36647Orientation.signs 6 0x427674958694619498649564))).map Grid.toRows)
private def box36647_9_gram432_run0 : Option (Grid 11) := box36647_9_gram432_run0Rows.map Grid.ofRows
private theorem box36647_9_gram432_run0_eq : (box36647_9_gram431_left.bind (run row36647Orientation.signs 6 0x427674958694619498649564)) = box36647_9_gram432_run0 := by decide +kernel

private theorem box36647_9_gram432_run : box36647_9_gram431_left.bind (run row36647Orientation.signs 6 0x427674958694619498649564) = box36647_9_gram432_run0 :=
  box36647_9_gram432_run0_eq

private def box36647_9_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram432_run0 0 0 5 6 (185942216481569) false).map Grid.toRows)
private def box36647_9_gram432_left : Option (Grid 11) := box36647_9_gram432_leftRows.map Grid.ofRows
private theorem box36647_9_gram432_left_eq : splitChild? row36647Orientation.signs box36647_9_gram432_run0 0 0 5 6 (185942216481569) false = box36647_9_gram432_left := by decide +kernel

private def box36647_9_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram432_run0 0 0 5 6 (185942216481569) true).map Grid.toRows)
private def box36647_9_gram432_right : Option (Grid 11) := box36647_9_gram432_rightRows.map Grid.ofRows
private theorem box36647_9_gram432_right_eq : splitChild? row36647Orientation.signs box36647_9_gram432_run0 0 0 5 6 (185942216481569) true = box36647_9_gram432_right := by decide +kernel

private def box36647_9_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram432_left.bind (run row36647Orientation.signs 8 0x85a985a686a4a96482a621a5a465a265))).map Grid.toRows)
private def box36647_9_gram433_run0 : Option (Grid 11) := box36647_9_gram433_run0Rows.map Grid.ofRows
private theorem box36647_9_gram433_run0_eq : (box36647_9_gram432_left.bind (run row36647Orientation.signs 8 0x85a985a686a4a96482a621a5a465a265)) = box36647_9_gram433_run0 := by decide +kernel

private theorem box36647_9_gram433_run : box36647_9_gram432_left.bind (run row36647Orientation.signs 8 0x85a985a686a4a96482a621a5a465a265) = box36647_9_gram433_run0 :=
  box36647_9_gram433_run0_eq

private def box36647_9_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram433_run0 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram433_left : Option (Grid 11) := box36647_9_gram433_leftRows.map Grid.ofRows
private theorem box36647_9_gram433_left_eq : splitChild? row36647Orientation.signs box36647_9_gram433_run0 0 0 4 5 (9903862959273) false = box36647_9_gram433_left := by decide +kernel

private def box36647_9_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram433_run0 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram433_right : Option (Grid 11) := box36647_9_gram433_rightRows.map Grid.ofRows
private theorem box36647_9_gram433_right_eq : splitChild? row36647Orientation.signs box36647_9_gram433_run0 0 0 4 5 (9903862959273) true = box36647_9_gram433_right := by decide +kernel

private def box36647_9_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram433_left.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654915481547154215480546372506260527061405185a943a874958095a465426595649854715490545062605240515041))).map Grid.toRows)
private def box36647_9_gram434_run0 : Option (Grid 11) := box36647_9_gram434_run0Rows.map Grid.ofRows
private theorem box36647_9_gram434_run0_eq : (box36647_9_gram433_left.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654915481547154215480546372506260527061405185a943a874958095a465426595649854715490545062605240515041)) = box36647_9_gram434_run0 := by decide +kernel

private def box36647_9_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram434_run0.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654915481547154215480546372506260527061405185a943a874958095a4654265))).map Grid.toRows)
private def box36647_9_gram434_run8 : Option (Grid 11) := box36647_9_gram434_run8Rows.map Grid.ofRows
private theorem box36647_9_gram434_run8_eq : (box36647_9_gram434_run0.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654915481547154215480546372506260527061405185a943a874958095a4654265)) = box36647_9_gram434_run8 := by decide +kernel

private def box36647_9_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram434_run8.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a9649854865491548154715421548054637250626052))).map Grid.toRows)
private def box36647_9_gram434_run16 : Option (Grid 11) := box36647_9_gram434_run16Rows.map Grid.ofRows
private theorem box36647_9_gram434_run16_eq : (box36647_9_gram434_run8.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a9649854865491548154715421548054637250626052)) = box36647_9_gram434_run16 := by decide +kernel

private def box36647_9_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram434_run16.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654))).map Grid.toRows)
private def box36647_9_gram434_run24 : Option (Grid 11) := box36647_9_gram434_run24Rows.map Grid.ofRows
private theorem box36647_9_gram434_run24_eq : (box36647_9_gram434_run16.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654)) = box36647_9_gram434_run24 := by decide +kernel

private def box36647_9_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram434_run24.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a9))).map Grid.toRows)
private def box36647_9_gram434_run32 : Option (Grid 11) := box36647_9_gram434_run32Rows.map Grid.ofRows
private theorem box36647_9_gram434_run32_eq : (box36647_9_gram434_run24.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a9)) = box36647_9_gram434_run32 := by decide +kernel

private def box36647_9_gram434_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram434_run32.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a4824382))).map Grid.toRows)
private def box36647_9_gram434_run40 : Option (Grid 11) := box36647_9_gram434_run40Rows.map Grid.ofRows
private theorem box36647_9_gram434_run40_eq : (box36647_9_gram434_run32.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a4824382)) = box36647_9_gram434_run40 := by decide +kernel

private def box36647_9_gram434_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram434_run40.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8))).map Grid.toRows)
private def box36647_9_gram434_run48 : Option (Grid 11) := box36647_9_gram434_run48Rows.map Grid.ofRows
private theorem box36647_9_gram434_run48_eq : (box36647_9_gram434_run40.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8)) = box36647_9_gram434_run48 := by decide +kernel

private def box36647_9_gram434_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram434_run48.bind (run row36647Orientation.signs 1 0x8032))).map Grid.toRows)
private def box36647_9_gram434_run56 : Option (Grid 11) := box36647_9_gram434_run56Rows.map Grid.ofRows
private theorem box36647_9_gram434_run56_eq : (box36647_9_gram434_run48.bind (run row36647Orientation.signs 1 0x8032)) = box36647_9_gram434_run56 := by decide +kernel

private theorem box36647_9_gram434_run : box36647_9_gram433_left.bind (run row36647Orientation.signs 57 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654915481547154215480546372506260527061405185a943a874958095a465426595649854715490545062605240515041) = box36647_9_gram434_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654915481547154215480546372506260527061405185a943a874958095a465426595649854715490545062605240515041 box36647_9_gram434_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654915481547154215480546372506260527061405185a943a874958095a4654265 box36647_9_gram434_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a9649854865491548154715421548054637250626052 box36647_9_gram434_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654 box36647_9_gram434_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a9 box36647_9_gram434_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a4824382 box36647_9_gram434_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x8032324132803160821082a943a892a842a8 box36647_9_gram434_run48_eq (box36647_9_gram434_run56_eq)))))))

def box36647_9_gram434 : Tree 11 := .close 57 0x8032324132803160821082a943a892a842a8a984a3846384865481548054a482438263724051a321327031608210421085a982a992a6317661946384a96498548654915481547154215480546372506260527061405185a943a874958095a465426595649854715490545062605240515041
private theorem box36647_9_gram434_checked : box36647_9_gram434.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram433_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram434_run (by decide +kernel)

private def box36647_9_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram433_right.bind (run row36647Orientation.signs 8 0x80952165619498549154905185a9426595649854))).map Grid.toRows)
private def box36647_9_gram435_run0 : Option (Grid 11) := box36647_9_gram435_run0Rows.map Grid.ofRows
private theorem box36647_9_gram435_run0_eq : (box36647_9_gram433_right.bind (run row36647Orientation.signs 8 0x80952165619498549154905185a9426595649854)) = box36647_9_gram435_run0 := by decide +kernel

private def box36647_9_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram435_run0.bind (run row36647Orientation.signs 2 0x80952165))).map Grid.toRows)
private def box36647_9_gram435_run8 : Option (Grid 11) := box36647_9_gram435_run8Rows.map Grid.ofRows
private theorem box36647_9_gram435_run8_eq : (box36647_9_gram435_run0.bind (run row36647Orientation.signs 2 0x80952165)) = box36647_9_gram435_run8 := by decide +kernel

private theorem box36647_9_gram435_run : box36647_9_gram433_right.bind (run row36647Orientation.signs 10 0x80952165619498549154905185a9426595649854) = box36647_9_gram435_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x80952165619498549154905185a9426595649854 box36647_9_gram435_run0_eq (box36647_9_gram435_run8_eq)

private def box36647_9_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram435_run8 0 0 4 5 (16190947013640) false).map Grid.toRows)
private def box36647_9_gram435_left : Option (Grid 11) := box36647_9_gram435_leftRows.map Grid.ofRows
private theorem box36647_9_gram435_left_eq : splitChild? row36647Orientation.signs box36647_9_gram435_run8 0 0 4 5 (16190947013640) false = box36647_9_gram435_left := by decide +kernel

private def box36647_9_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram435_run8 0 0 4 5 (16190947013640) true).map Grid.toRows)
private def box36647_9_gram435_right : Option (Grid 11) := box36647_9_gram435_rightRows.map Grid.ofRows
private theorem box36647_9_gram435_right_eq : splitChild? row36647Orientation.signs box36647_9_gram435_run8 0 0 4 5 (16190947013640) true = box36647_9_gram435_right := by decide +kernel

private def box36647_9_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram435_left.bind (run row36647Orientation.signs 8 0x81408120821082a940a881a6615480546152a0614051a021502185a961949564985486549154215442515041))).map Grid.toRows)
private def box36647_9_gram436_run0 : Option (Grid 11) := box36647_9_gram436_run0Rows.map Grid.ofRows
private theorem box36647_9_gram436_run0_eq : (box36647_9_gram435_left.bind (run row36647Orientation.signs 8 0x81408120821082a940a881a6615480546152a0614051a021502185a961949564985486549154215442515041)) = box36647_9_gram436_run0 := by decide +kernel

private def box36647_9_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram436_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a881a6615480546152a0614051a021502185a9))).map Grid.toRows)
private def box36647_9_gram436_run8 : Option (Grid 11) := box36647_9_gram436_run8Rows.map Grid.ofRows
private theorem box36647_9_gram436_run8_eq : (box36647_9_gram436_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a881a6615480546152a0614051a021502185a9)) = box36647_9_gram436_run8 := by decide +kernel

private def box36647_9_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram436_run8.bind (run row36647Orientation.signs 6 0x81408120821082a940a881a6))).map Grid.toRows)
private def box36647_9_gram436_run16 : Option (Grid 11) := box36647_9_gram436_run16Rows.map Grid.ofRows
private theorem box36647_9_gram436_run16_eq : (box36647_9_gram436_run8.bind (run row36647Orientation.signs 6 0x81408120821082a940a881a6)) = box36647_9_gram436_run16 := by decide +kernel

private theorem box36647_9_gram436_run : box36647_9_gram435_left.bind (run row36647Orientation.signs 22 0x81408120821082a940a881a6615480546152a0614051a021502185a961949564985486549154215442515041) = box36647_9_gram436_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x81408120821082a940a881a6615480546152a0614051a021502185a961949564985486549154215442515041 box36647_9_gram436_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x81408120821082a940a881a6615480546152a0614051a021502185a9 box36647_9_gram436_run8_eq (box36647_9_gram436_run16_eq))

def box36647_9_gram436 : Tree 11 := .close 22 0x81408120821082a940a881a6615480546152a0614051a021502185a961949564985486549154215442515041
private theorem box36647_9_gram436_checked : box36647_9_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram435_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram436_run (by decide +kernel)

private def box36647_9_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram435_right.bind (run row36647Orientation.signs 8 0x40a8409590859854905480544051a021502185a9a96495642154a4524251))).map Grid.toRows)
private def box36647_9_gram437_run0 : Option (Grid 11) := box36647_9_gram437_run0Rows.map Grid.ofRows
private theorem box36647_9_gram437_run0_eq : (box36647_9_gram435_right.bind (run row36647Orientation.signs 8 0x40a8409590859854905480544051a021502185a9a96495642154a4524251)) = box36647_9_gram437_run0 := by decide +kernel

private def box36647_9_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram437_run0.bind (run row36647Orientation.signs 7 0x40a8409590859854905480544051))).map Grid.toRows)
private def box36647_9_gram437_run8 : Option (Grid 11) := box36647_9_gram437_run8Rows.map Grid.ofRows
private theorem box36647_9_gram437_run8_eq : (box36647_9_gram437_run0.bind (run row36647Orientation.signs 7 0x40a8409590859854905480544051)) = box36647_9_gram437_run8 := by decide +kernel

private theorem box36647_9_gram437_run : box36647_9_gram435_right.bind (run row36647Orientation.signs 15 0x40a8409590859854905480544051a021502185a9a96495642154a4524251) = box36647_9_gram437_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40a8409590859854905480544051a021502185a9a96495642154a4524251 box36647_9_gram437_run0_eq (box36647_9_gram437_run8_eq)

def box36647_9_gram437 : Tree 11 := .close 15 0x40a8409590859854905480544051a021502185a9a96495642154a4524251
private theorem box36647_9_gram437_checked : box36647_9_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram435_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram437_run (by decide +kernel)

def box36647_9_gram435 : Tree 11 := .split 10 0x80952165619498549154905185a9426595649854 4 5 (16190947013640) box36647_9_gram436 box36647_9_gram437
private theorem box36647_9_gram435_checked : box36647_9_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram433_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram435_run box36647_9_gram435_left_eq box36647_9_gram435_right_eq box36647_9_gram436_checked box36647_9_gram437_checked

def box36647_9_gram433 : Tree 11 := .split 8 0x85a985a686a4a96482a621a5a465a265 4 5 (9903862959273) box36647_9_gram434 box36647_9_gram435
private theorem box36647_9_gram433_checked : box36647_9_gram433.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram432_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram433_run box36647_9_gram433_left_eq box36647_9_gram433_right_eq box36647_9_gram434_checked box36647_9_gram435_checked

private def box36647_9_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram432_right.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a96498546072a7524051704185a6749676a5a765a4657465a26542657165956450626052))).map Grid.toRows)
private def box36647_9_gram438_run0 : Option (Grid 11) := box36647_9_gram438_run0Rows.map Grid.ofRows
private theorem box36647_9_gram438_run0_eq : (box36647_9_gram432_right.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a96498546072a7524051704185a6749676a5a765a4657465a26542657165956450626052)) = box36647_9_gram438_run0 := by decide +kernel

private def box36647_9_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram438_run0.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a96498546072a7524051704185a6749676a5a765))).map Grid.toRows)
private def box36647_9_gram438_run8 : Option (Grid 11) := box36647_9_gram438_run8Rows.map Grid.ofRows
private theorem box36647_9_gram438_run8_eq : (box36647_9_gram438_run0.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a96498546072a7524051704185a6749676a5a765)) = box36647_9_gram438_run8 := by decide +kernel

private def box36647_9_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram438_run8.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a9649854))).map Grid.toRows)
private def box36647_9_gram438_run16 : Option (Grid 11) := box36647_9_gram438_run16Rows.map Grid.ofRows
private theorem box36647_9_gram438_run16_eq : (box36647_9_gram438_run8.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a9649854)) = box36647_9_gram438_run16 := by decide +kernel

private def box36647_9_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram438_run16.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a3214276317680956175985463726072506290517041))).map Grid.toRows)
private def box36647_9_gram438_run24 : Option (Grid 11) := box36647_9_gram438_run24Rows.map Grid.ofRows
private theorem box36647_9_gram438_run24_eq : (box36647_9_gram438_run16.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a3214276317680956175985463726072506290517041)) = box36647_9_gram438_run24 := by decide +kernel

private def box36647_9_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram438_run24.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a32142763176))).map Grid.toRows)
private def box36647_9_gram438_run32 : Option (Grid 11) := box36647_9_gram438_run32Rows.map Grid.ofRows
private theorem box36647_9_gram438_run32_eq : (box36647_9_gram438_run24.bind (run row36647Orientation.signs 8 0x43a880545062a34243a8a32142763176)) = box36647_9_gram438_run32 := by decide +kernel

private theorem box36647_9_gram438_run : box36647_9_gram432_right.bind (run row36647Orientation.signs 40 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a96498546072a7524051704185a6749676a5a765a4657465a26542657165956450626052) = box36647_9_gram438_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a96498546072a7524051704185a6749676a5a765a4657465a26542657165956450626052 box36647_9_gram438_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a96498546072a7524051704185a6749676a5a765 box36647_9_gram438_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a9649854 box36647_9_gram438_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x43a880545062a34243a8a3214276317680956175985463726072506290517041 box36647_9_gram438_run24_eq (box36647_9_gram438_run32_eq))))

private def box36647_9_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram438_run32 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram438_left : Option (Grid 11) := box36647_9_gram438_leftRows.map Grid.ofRows
private theorem box36647_9_gram438_left_eq : splitChild? row36647Orientation.signs box36647_9_gram438_run32 0 0 4 5 (9903862959273) false = box36647_9_gram438_left := by decide +kernel

private def box36647_9_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram438_run32 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram438_right : Option (Grid 11) := box36647_9_gram438_rightRows.map Grid.ofRows
private theorem box36647_9_gram438_right_eq : splitChild? row36647Orientation.signs box36647_9_gram438_run32 0 0 4 5 (9903862959273) true = box36647_9_gram438_right := by decide +kernel

private def box36647_9_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram438_left.bind (run row36647Orientation.signs 8 0xa210a0988095a96498549054a083506260529051a32185a93176a46571656194956491545041))).map Grid.toRows)
private def box36647_9_gram439_run0 : Option (Grid 11) := box36647_9_gram439_run0Rows.map Grid.ofRows
private theorem box36647_9_gram439_run0_eq : (box36647_9_gram438_left.bind (run row36647Orientation.signs 8 0xa210a0988095a96498549054a083506260529051a32185a93176a46571656194956491545041)) = box36647_9_gram439_run0 := by decide +kernel

private def box36647_9_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram439_run0.bind (run row36647Orientation.signs 8 0xa210a0988095a96498549054a083506260529051a321))).map Grid.toRows)
private def box36647_9_gram439_run8 : Option (Grid 11) := box36647_9_gram439_run8Rows.map Grid.ofRows
private theorem box36647_9_gram439_run8_eq : (box36647_9_gram439_run0.bind (run row36647Orientation.signs 8 0xa210a0988095a96498549054a083506260529051a321)) = box36647_9_gram439_run8 := by decide +kernel

private def box36647_9_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram439_run8.bind (run row36647Orientation.signs 3 0xa210a0988095))).map Grid.toRows)
private def box36647_9_gram439_run16 : Option (Grid 11) := box36647_9_gram439_run16Rows.map Grid.ofRows
private theorem box36647_9_gram439_run16_eq : (box36647_9_gram439_run8.bind (run row36647Orientation.signs 3 0xa210a0988095)) = box36647_9_gram439_run16 := by decide +kernel

private theorem box36647_9_gram439_run : box36647_9_gram438_left.bind (run row36647Orientation.signs 19 0xa210a0988095a96498549054a083506260529051a32185a93176a46571656194956491545041) = box36647_9_gram439_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0xa210a0988095a96498549054a083506260529051a32185a93176a46571656194956491545041 box36647_9_gram439_run0_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a0988095a96498549054a083506260529051a321 box36647_9_gram439_run8_eq (box36647_9_gram439_run16_eq))

def box36647_9_gram439 : Tree 11 := .close 19 0xa210a0988095a96498549054a083506260529051a32185a93176a46571656194956491545041
private theorem box36647_9_gram439_checked : box36647_9_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram438_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram439_run (by decide +kernel)

private def box36647_9_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram438_right.bind (run row36647Orientation.signs 8 0x432121a043a84296317671656194925491546154a083a372a062a3424251))).map Grid.toRows)
private def box36647_9_gram440_run0 : Option (Grid 11) := box36647_9_gram440_run0Rows.map Grid.ofRows
private theorem box36647_9_gram440_run0_eq : (box36647_9_gram438_right.bind (run row36647Orientation.signs 8 0x432121a043a84296317671656194925491546154a083a372a062a3424251)) = box36647_9_gram440_run0 := by decide +kernel

private def box36647_9_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram440_run0.bind (run row36647Orientation.signs 7 0x432121a043a84296317671656194))).map Grid.toRows)
private def box36647_9_gram440_run8 : Option (Grid 11) := box36647_9_gram440_run8Rows.map Grid.ofRows
private theorem box36647_9_gram440_run8_eq : (box36647_9_gram440_run0.bind (run row36647Orientation.signs 7 0x432121a043a84296317671656194)) = box36647_9_gram440_run8 := by decide +kernel

private theorem box36647_9_gram440_run : box36647_9_gram438_right.bind (run row36647Orientation.signs 15 0x432121a043a84296317671656194925491546154a083a372a062a3424251) = box36647_9_gram440_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x432121a043a84296317671656194925491546154a083a372a062a3424251 box36647_9_gram440_run0_eq (box36647_9_gram440_run8_eq)

def box36647_9_gram440 : Tree 11 := .close 15 0x432121a043a84296317671656194925491546154a083a372a062a3424251
private theorem box36647_9_gram440_checked : box36647_9_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram438_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram440_run (by decide +kernel)

def box36647_9_gram438 : Tree 11 := .split 40 0x43a880545062a34243a8a3214276317680956175985463726072506290517041327085a9749676a521a5a175a96498546072a7524051704185a6749676a5a765a4657465a26542657165956450626052 4 5 (9903862959273) box36647_9_gram439 box36647_9_gram440
private theorem box36647_9_gram438_checked : box36647_9_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram432_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram438_run box36647_9_gram438_left_eq box36647_9_gram438_right_eq box36647_9_gram439_checked box36647_9_gram440_checked

def box36647_9_gram432 : Tree 11 := .split 6 0x427674958694619498649564 5 6 (185942216481569) box36647_9_gram433 box36647_9_gram438
private theorem box36647_9_gram432_checked : box36647_9_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram431_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram432_run box36647_9_gram432_left_eq box36647_9_gram432_right_eq box36647_9_gram433_checked box36647_9_gram438_checked

private def box36647_9_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram431_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_9_gram441_run0 : Option (Grid 11) := box36647_9_gram441_run0Rows.map Grid.ofRows
private theorem box36647_9_gram441_run0_eq : (box36647_9_gram431_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_9_gram441_run0 := by decide +kernel

private theorem box36647_9_gram441_run : box36647_9_gram431_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_9_gram441_run0 :=
  box36647_9_gram441_run0_eq

private def box36647_9_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram441_run0 0 0 5 6 (185942216481569) false).map Grid.toRows)
private def box36647_9_gram441_left : Option (Grid 11) := box36647_9_gram441_leftRows.map Grid.ofRows
private theorem box36647_9_gram441_left_eq : splitChild? row36647Orientation.signs box36647_9_gram441_run0 0 0 5 6 (185942216481569) false = box36647_9_gram441_left := by decide +kernel

private def box36647_9_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram441_run0 0 0 5 6 (185942216481569) true).map Grid.toRows)
private def box36647_9_gram441_right : Option (Grid 11) := box36647_9_gram441_rightRows.map Grid.ofRows
private theorem box36647_9_gram441_right_eq : splitChild? row36647Orientation.signs box36647_9_gram441_run0 0 0 5 6 (185942216481569) true = box36647_9_gram441_right := by decide +kernel

private def box36647_9_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram441_left.bind (run row36647Orientation.signs 8 0x85a9986485a676a586a4a964a75282a621a5a765a465a2654265))).map Grid.toRows)
private def box36647_9_gram442_run0 : Option (Grid 11) := box36647_9_gram442_run0Rows.map Grid.ofRows
private theorem box36647_9_gram442_run0_eq : (box36647_9_gram441_left.bind (run row36647Orientation.signs 8 0x85a9986485a676a586a4a964a75282a621a5a765a465a2654265)) = box36647_9_gram442_run0 := by decide +kernel

private def box36647_9_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram442_run0.bind (run row36647Orientation.signs 5 0x85a9986485a676a586a4))).map Grid.toRows)
private def box36647_9_gram442_run8 : Option (Grid 11) := box36647_9_gram442_run8Rows.map Grid.ofRows
private theorem box36647_9_gram442_run8_eq : (box36647_9_gram442_run0.bind (run row36647Orientation.signs 5 0x85a9986485a676a586a4)) = box36647_9_gram442_run8 := by decide +kernel

private theorem box36647_9_gram442_run : box36647_9_gram441_left.bind (run row36647Orientation.signs 13 0x85a9986485a676a586a4a964a75282a621a5a765a465a2654265) = box36647_9_gram442_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a9986485a676a586a4a964a75282a621a5a765a465a2654265 box36647_9_gram442_run0_eq (box36647_9_gram442_run8_eq)

private def box36647_9_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram442_run8 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram442_left : Option (Grid 11) := box36647_9_gram442_leftRows.map Grid.ofRows
private theorem box36647_9_gram442_left_eq : splitChild? row36647Orientation.signs box36647_9_gram442_run8 0 0 4 5 (9903862959273) false = box36647_9_gram442_left := by decide +kernel

private def box36647_9_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram442_run8 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram442_right : Option (Grid 11) := box36647_9_gram442_rightRows.map Grid.ofRows
private theorem box36647_9_gram442_right_eq : splitChild? row36647Orientation.signs box36647_9_gram442_run8 0 0 4 5 (9903862959273) true = box36647_9_gram442_right := by decide +kernel

private def box36647_9_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram442_left.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a964985486549254915481547154805463726152605240525042421085a97495a4654265806595642154506260524052745142515041))).map Grid.toRows)
private def box36647_9_gram443_run0 : Option (Grid 11) := box36647_9_gram443_run0Rows.map Grid.ofRows
private theorem box36647_9_gram443_run0_eq : (box36647_9_gram442_left.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a964985486549254915481547154805463726152605240525042421085a97495a4654265806595642154506260524052745142515041)) = box36647_9_gram443_run0 := by decide +kernel

private def box36647_9_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram443_run0.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a964985486549254915481547154805463726152605240525042421085a97495a46542658065))).map Grid.toRows)
private def box36647_9_gram443_run8 : Option (Grid 11) := box36647_9_gram443_run8Rows.map Grid.ofRows
private theorem box36647_9_gram443_run8_eq : (box36647_9_gram443_run0.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a964985486549254915481547154805463726152605240525042421085a97495a46542658065)) = box36647_9_gram443_run8 := by decide +kernel

private def box36647_9_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram443_run8.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a9649854865492549154815471548054637261526052))).map Grid.toRows)
private def box36647_9_gram443_run16 : Option (Grid 11) := box36647_9_gram443_run16Rows.map Grid.ofRows
private theorem box36647_9_gram443_run16_eq : (box36647_9_gram443_run8.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a9649854865492549154815471548054637261526052)) = box36647_9_gram443_run16 := by decide +kernel

private def box36647_9_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram443_run16.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a96498548654))).map Grid.toRows)
private def box36647_9_gram443_run24 : Option (Grid 11) := box36647_9_gram443_run24Rows.map Grid.ofRows
private theorem box36647_9_gram443_run24_eq : (box36647_9_gram443_run16.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a96498548654)) = box36647_9_gram443_run24 := by decide +kernel

private def box36647_9_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram443_run24.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a8))).map Grid.toRows)
private def box36647_9_gram443_run32 : Option (Grid 11) := box36647_9_gram443_run32Rows.map Grid.ofRows
private theorem box36647_9_gram443_run32_eq : (box36647_9_gram443_run24.bind (run row36647Orientation.signs 8 0xa483a4824382a372437232a1a321328031608210421082a940a8)) = box36647_9_gram443_run32 := by decide +kernel

private def box36647_9_gram443_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram443_run32.bind (run row36647Orientation.signs 5 0xa483a4824382a3724372))).map Grid.toRows)
private def box36647_9_gram443_run40 : Option (Grid 11) := box36647_9_gram443_run40Rows.map Grid.ofRows
private theorem box36647_9_gram443_run40_eq : (box36647_9_gram443_run32.bind (run row36647Orientation.signs 5 0xa483a4824382a3724372)) = box36647_9_gram443_run40 := by decide +kernel

private theorem box36647_9_gram443_run : box36647_9_gram442_left.bind (run row36647Orientation.signs 45 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a964985486549254915481547154805463726152605240525042421085a97495a4654265806595642154506260524052745142515041) = box36647_9_gram443_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a964985486549254915481547154805463726152605240525042421085a97495a4654265806595642154506260524052745142515041 box36647_9_gram443_run0_eq (run_from_eq row36647Orientation.signs 8 29 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a964985486549254915481547154805463726152605240525042421085a97495a46542658065 box36647_9_gram443_run8_eq (run_from_eq row36647Orientation.signs 8 21 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a9649854865492549154815471548054637261526052 box36647_9_gram443_run16_eq (run_from_eq row36647Orientation.signs 8 13 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a96498548654 box36647_9_gram443_run24_eq (run_from_eq row36647Orientation.signs 8 5 0xa483a4824382a372437232a1a321328031608210421082a940a8 box36647_9_gram443_run32_eq (box36647_9_gram443_run40_eq)))))

def box36647_9_gram443 : Tree 11 := .close 45 0xa483a4824382a372437232a1a321328031608210421082a940a831762165a06561946384a964985486549254915481547154805463726152605240525042421085a97495a4654265806595642154506260524052745142515041
private theorem box36647_9_gram443_checked : box36647_9_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram442_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram443_run (by decide +kernel)

private def box36647_9_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram442_right.bind (run row36647Orientation.signs 8 0xa0988095a084a964985490549562a961a02150214021926492549154215464526152405185a98095a465426521656194a9649564985491549054645250424251))).map Grid.toRows)
private def box36647_9_gram444_run0 : Option (Grid 11) := box36647_9_gram444_run0Rows.map Grid.ofRows
private theorem box36647_9_gram444_run0_eq : (box36647_9_gram442_right.bind (run row36647Orientation.signs 8 0xa0988095a084a964985490549562a961a02150214021926492549154215464526152405185a98095a465426521656194a9649564985491549054645250424251)) = box36647_9_gram444_run0 := by decide +kernel

private def box36647_9_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram444_run0.bind (run row36647Orientation.signs 8 0xa0988095a084a964985490549562a961a02150214021926492549154215464526152405185a98095a465426521656194))).map Grid.toRows)
private def box36647_9_gram444_run8 : Option (Grid 11) := box36647_9_gram444_run8Rows.map Grid.ofRows
private theorem box36647_9_gram444_run8_eq : (box36647_9_gram444_run0.bind (run row36647Orientation.signs 8 0xa0988095a084a964985490549562a961a02150214021926492549154215464526152405185a98095a465426521656194)) = box36647_9_gram444_run8 := by decide +kernel

private def box36647_9_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram444_run8.bind (run row36647Orientation.signs 8 0xa0988095a084a964985490549562a961a0215021402192649254915421546452))).map Grid.toRows)
private def box36647_9_gram444_run16 : Option (Grid 11) := box36647_9_gram444_run16Rows.map Grid.ofRows
private theorem box36647_9_gram444_run16_eq : (box36647_9_gram444_run8.bind (run row36647Orientation.signs 8 0xa0988095a084a964985490549562a961a0215021402192649254915421546452)) = box36647_9_gram444_run16 := by decide +kernel

private def box36647_9_gram444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram444_run16.bind (run row36647Orientation.signs 8 0xa0988095a084a964985490549562a961))).map Grid.toRows)
private def box36647_9_gram444_run24 : Option (Grid 11) := box36647_9_gram444_run24Rows.map Grid.ofRows
private theorem box36647_9_gram444_run24_eq : (box36647_9_gram444_run16.bind (run row36647Orientation.signs 8 0xa0988095a084a964985490549562a961)) = box36647_9_gram444_run24 := by decide +kernel

private theorem box36647_9_gram444_run : box36647_9_gram442_right.bind (run row36647Orientation.signs 32 0xa0988095a084a964985490549562a961a02150214021926492549154215464526152405185a98095a465426521656194a9649564985491549054645250424251) = box36647_9_gram444_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa0988095a084a964985490549562a961a02150214021926492549154215464526152405185a98095a465426521656194a9649564985491549054645250424251 box36647_9_gram444_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa0988095a084a964985490549562a961a02150214021926492549154215464526152405185a98095a465426521656194 box36647_9_gram444_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa0988095a084a964985490549562a961a0215021402192649254915421546452 box36647_9_gram444_run16_eq (box36647_9_gram444_run24_eq)))

def box36647_9_gram444 : Tree 11 := .close 32 0xa0988095a084a964985490549562a961a02150214021926492549154215464526152405185a98095a465426521656194a9649564985491549054645250424251
private theorem box36647_9_gram444_checked : box36647_9_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram442_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram444_run (by decide +kernel)

def box36647_9_gram442 : Tree 11 := .split 13 0x85a9986485a676a586a4a964a75282a621a5a765a465a2654265 4 5 (9903862959273) box36647_9_gram443 box36647_9_gram444
private theorem box36647_9_gram442_checked : box36647_9_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram441_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram442_run box36647_9_gram442_left_eq box36647_9_gram442_right_eq box36647_9_gram443_checked box36647_9_gram444_checked

private def box36647_9_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram441_right.bind (run row36647Orientation.signs 8 0x43a8a3214276317698646372615285a676a521a5a17586a46194a96471a2a75282a67496a765a465a265))).map Grid.toRows)
private def box36647_9_gram445_run0 : Option (Grid 11) := box36647_9_gram445_run0Rows.map Grid.ofRows
private theorem box36647_9_gram445_run0_eq : (box36647_9_gram441_right.bind (run row36647Orientation.signs 8 0x43a8a3214276317698646372615285a676a521a5a17586a46194a96471a2a75282a67496a765a465a265)) = box36647_9_gram445_run0 := by decide +kernel

private def box36647_9_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram445_run0.bind (run row36647Orientation.signs 8 0x43a8a3214276317698646372615285a676a521a5a17586a46194))).map Grid.toRows)
private def box36647_9_gram445_run8 : Option (Grid 11) := box36647_9_gram445_run8Rows.map Grid.ofRows
private theorem box36647_9_gram445_run8_eq : (box36647_9_gram445_run0.bind (run row36647Orientation.signs 8 0x43a8a3214276317698646372615285a676a521a5a17586a46194)) = box36647_9_gram445_run8 := by decide +kernel

private def box36647_9_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram445_run8.bind (run row36647Orientation.signs 5 0x43a8a321427631769864))).map Grid.toRows)
private def box36647_9_gram445_run16 : Option (Grid 11) := box36647_9_gram445_run16Rows.map Grid.ofRows
private theorem box36647_9_gram445_run16_eq : (box36647_9_gram445_run8.bind (run row36647Orientation.signs 5 0x43a8a321427631769864)) = box36647_9_gram445_run16 := by decide +kernel

private theorem box36647_9_gram445_run : box36647_9_gram441_right.bind (run row36647Orientation.signs 21 0x43a8a3214276317698646372615285a676a521a5a17586a46194a96471a2a75282a67496a765a465a265) = box36647_9_gram445_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x43a8a3214276317698646372615285a676a521a5a17586a46194a96471a2a75282a67496a765a465a265 box36647_9_gram445_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x43a8a3214276317698646372615285a676a521a5a17586a46194 box36647_9_gram445_run8_eq (box36647_9_gram445_run16_eq))

private def box36647_9_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram445_run16 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram445_left : Option (Grid 11) := box36647_9_gram445_leftRows.map Grid.ofRows
private theorem box36647_9_gram445_left_eq : splitChild? row36647Orientation.signs box36647_9_gram445_run16 0 0 4 5 (9903862959273) false = box36647_9_gram445_left := by decide +kernel

private def box36647_9_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram445_run16 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram445_right : Option (Grid 11) := box36647_9_gram445_rightRows.map Grid.ofRows
private theorem box36647_9_gram445_right_eq : splitChild? row36647Orientation.signs box36647_9_gram445_run16 0 0 4 5 (9903862959273) true = box36647_9_gram445_right := by decide +kernel

private def box36647_9_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram445_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a940a8809598548154905450624052a061421085a942656194956498549154605240515041))).map Grid.toRows)
private def box36647_9_gram446_run0 : Option (Grid 11) := box36647_9_gram446_run0Rows.map Grid.ofRows
private theorem box36647_9_gram446_run0_eq : (box36647_9_gram445_left.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a940a8809598548154905450624052a061421085a942656194956498549154605240515041)) = box36647_9_gram446_run0 := by decide +kernel

private def box36647_9_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram446_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a940a8809598548154905450624052a061421085a9))).map Grid.toRows)
private def box36647_9_gram446_run8 : Option (Grid 11) := box36647_9_gram446_run8Rows.map Grid.ofRows
private theorem box36647_9_gram446_run8_eq : (box36647_9_gram446_run0.bind (run row36647Orientation.signs 8 0x84a2a4828210421082a940a8809598548154905450624052a061421085a9)) = box36647_9_gram446_run8 := by decide +kernel

private def box36647_9_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram446_run8.bind (run row36647Orientation.signs 7 0x84a2a4828210421082a940a88095))).map Grid.toRows)
private def box36647_9_gram446_run16 : Option (Grid 11) := box36647_9_gram446_run16Rows.map Grid.ofRows
private theorem box36647_9_gram446_run16_eq : (box36647_9_gram446_run8.bind (run row36647Orientation.signs 7 0x84a2a4828210421082a940a88095)) = box36647_9_gram446_run16 := by decide +kernel

private theorem box36647_9_gram446_run : box36647_9_gram445_left.bind (run row36647Orientation.signs 23 0x84a2a4828210421082a940a8809598548154905450624052a061421085a942656194956498549154605240515041) = box36647_9_gram446_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x84a2a4828210421082a940a8809598548154905450624052a061421085a942656194956498549154605240515041 box36647_9_gram446_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x84a2a4828210421082a940a8809598548154905450624052a061421085a9 box36647_9_gram446_run8_eq (box36647_9_gram446_run16_eq))

def box36647_9_gram446 : Tree 11 := .close 23 0x84a2a4828210421082a940a8809598548154905450624052a061421085a942656194956498549154605240515041
private theorem box36647_9_gram446_checked : box36647_9_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram445_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram446_run (by decide +kernel)

private def box36647_9_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram445_right.bind (run row36647Orientation.signs 8 0xa210216561949154a0838043a342a061405143a842656194956491545062a0526052a34242515041))).map Grid.toRows)
private def box36647_9_gram447_run0 : Option (Grid 11) := box36647_9_gram447_run0Rows.map Grid.ofRows
private theorem box36647_9_gram447_run0_eq : (box36647_9_gram445_right.bind (run row36647Orientation.signs 8 0xa210216561949154a0838043a342a061405143a842656194956491545062a0526052a34242515041)) = box36647_9_gram447_run0 := by decide +kernel

private def box36647_9_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram447_run0.bind (run row36647Orientation.signs 8 0xa210216561949154a0838043a342a061405143a842656194))).map Grid.toRows)
private def box36647_9_gram447_run8 : Option (Grid 11) := box36647_9_gram447_run8Rows.map Grid.ofRows
private theorem box36647_9_gram447_run8_eq : (box36647_9_gram447_run0.bind (run row36647Orientation.signs 8 0xa210216561949154a0838043a342a061405143a842656194)) = box36647_9_gram447_run8 := by decide +kernel

private def box36647_9_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram447_run8.bind (run row36647Orientation.signs 4 0xa210216561949154))).map Grid.toRows)
private def box36647_9_gram447_run16 : Option (Grid 11) := box36647_9_gram447_run16Rows.map Grid.ofRows
private theorem box36647_9_gram447_run16_eq : (box36647_9_gram447_run8.bind (run row36647Orientation.signs 4 0xa210216561949154)) = box36647_9_gram447_run16 := by decide +kernel

private theorem box36647_9_gram447_run : box36647_9_gram445_right.bind (run row36647Orientation.signs 20 0xa210216561949154a0838043a342a061405143a842656194956491545062a0526052a34242515041) = box36647_9_gram447_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa210216561949154a0838043a342a061405143a842656194956491545062a0526052a34242515041 box36647_9_gram447_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa210216561949154a0838043a342a061405143a842656194 box36647_9_gram447_run8_eq (box36647_9_gram447_run16_eq))

def box36647_9_gram447 : Tree 11 := .close 20 0xa210216561949154a0838043a342a061405143a842656194956491545062a0526052a34242515041
private theorem box36647_9_gram447_checked : box36647_9_gram447.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram445_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram447_run (by decide +kernel)

def box36647_9_gram445 : Tree 11 := .split 21 0x43a8a3214276317698646372615285a676a521a5a17586a46194a96471a2a75282a67496a765a465a265 4 5 (9903862959273) box36647_9_gram446 box36647_9_gram447
private theorem box36647_9_gram445_checked : box36647_9_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram441_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram445_run box36647_9_gram445_left_eq box36647_9_gram445_right_eq box36647_9_gram446_checked box36647_9_gram447_checked

def box36647_9_gram441 : Tree 11 := .split 1 0x9564 5 6 (185942216481569) box36647_9_gram442 box36647_9_gram445
private theorem box36647_9_gram441_checked : box36647_9_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram431_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram441_run box36647_9_gram441_left_eq box36647_9_gram441_right_eq box36647_9_gram442_checked box36647_9_gram445_checked

def box36647_9_gram431 : Tree 11 := .split 1 0x4296 4 6 (-160793880264100) box36647_9_gram432 box36647_9_gram441
private theorem box36647_9_gram431_checked : box36647_9_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram419_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram431_run box36647_9_gram431_left_eq box36647_9_gram431_right_eq box36647_9_gram432_checked box36647_9_gram441_checked

def box36647_9_gram419 : Tree 11 := .split 5 0x90419154a45140515041 4 6 (-173368048372835) box36647_9_gram420 box36647_9_gram431
theorem box36647_9_gram419_checked : box36647_9_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram418_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram419_run box36647_9_gram419_left_eq box36647_9_gram419_right_eq box36647_9_gram420_checked box36647_9_gram431_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
