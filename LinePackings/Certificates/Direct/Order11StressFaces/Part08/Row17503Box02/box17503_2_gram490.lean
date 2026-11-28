module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram489_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_2_gram490_run0 : Option (Grid 11) := box17503_2_gram490_run0Rows.map Grid.ofRows
private theorem box17503_2_gram490_run0_eq : (box17503_2_gram489_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_2_gram490_run0 := by decide +kernel

private theorem box17503_2_gram490_run : box17503_2_gram489_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_2_gram490_run0 :=
  box17503_2_gram490_run0_eq

private def box17503_2_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram490_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram490_left : Option (Grid 11) := box17503_2_gram490_leftRows.map Grid.ofRows
private theorem box17503_2_gram490_left_eq : splitChild? row17503Orientation.signs box17503_2_gram490_run0 0 0 1 8 (170531361739392) false = box17503_2_gram490_left := by decide +kernel

private def box17503_2_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram490_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram490_right : Option (Grid 11) := box17503_2_gram490_rightRows.map Grid.ofRows
private theorem box17503_2_gram490_right_eq : splitChild? row17503Orientation.signs box17503_2_gram490_run0 0 0 1 8 (170531361739392) true = box17503_2_gram490_right := by decide +kernel

private def box17503_2_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram490_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram491_run0 : Option (Grid 11) := box17503_2_gram491_run0Rows.map Grid.ofRows
private theorem box17503_2_gram491_run0_eq : (box17503_2_gram490_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram491_run0 := by decide +kernel

private theorem box17503_2_gram491_run : box17503_2_gram490_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram491_run0 :=
  box17503_2_gram491_run0_eq

private def box17503_2_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram491_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram491_left : Option (Grid 11) := box17503_2_gram491_leftRows.map Grid.ofRows
private theorem box17503_2_gram491_left_eq : splitChild? row17503Orientation.signs box17503_2_gram491_run0 0 0 1 10 (105126949014548) false = box17503_2_gram491_left := by decide +kernel

private def box17503_2_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram491_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram491_right : Option (Grid 11) := box17503_2_gram491_rightRows.map Grid.ofRows
private theorem box17503_2_gram491_right_eq : splitChild? row17503Orientation.signs box17503_2_gram491_run0 0 0 1 10 (105126949014548) true = box17503_2_gram491_right := by decide +kernel

private def box17503_2_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram491_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_2_gram492_run0 : Option (Grid 11) := box17503_2_gram492_run0Rows.map Grid.ofRows
private theorem box17503_2_gram492_run0_eq : (box17503_2_gram491_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_2_gram492_run0 := by decide +kernel

private theorem box17503_2_gram492_run : box17503_2_gram491_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_2_gram492_run0 :=
  box17503_2_gram492_run0_eq

private def box17503_2_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram492_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram492_left : Option (Grid 11) := box17503_2_gram492_leftRows.map Grid.ofRows
private theorem box17503_2_gram492_left_eq : splitChild? row17503Orientation.signs box17503_2_gram492_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram492_left := by decide +kernel

private def box17503_2_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram492_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram492_right : Option (Grid 11) := box17503_2_gram492_rightRows.map Grid.ofRows
private theorem box17503_2_gram492_right_eq : splitChild? row17503Orientation.signs box17503_2_gram492_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram492_right := by decide +kernel

private def box17503_2_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram492_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_2_gram493_run0 : Option (Grid 11) := box17503_2_gram493_run0Rows.map Grid.ofRows
private theorem box17503_2_gram493_run0_eq : (box17503_2_gram492_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a882a5a28584a1)) = box17503_2_gram493_run0 := by decide +kernel

private def box17503_2_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram493_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_2_gram493_run8 : Option (Grid 11) := box17503_2_gram493_run8Rows.map Grid.ofRows
private theorem box17503_2_gram493_run8_eq : (box17503_2_gram493_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_2_gram493_run8 := by decide +kernel

private theorem box17503_2_gram493_run : box17503_2_gram492_left.bind (run row17503Orientation.signs 9 0x97a154a1a94153a891a851a882a5a28584a1) = box17503_2_gram493_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a154a1a94153a891a851a882a5a28584a1 box17503_2_gram493_run0_eq (box17503_2_gram493_run8_eq)

private def box17503_2_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram493_run8 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram493_left : Option (Grid 11) := box17503_2_gram493_leftRows.map Grid.ofRows
private theorem box17503_2_gram493_left_eq : splitChild? row17503Orientation.signs box17503_2_gram493_run8 0 0 1 8 (158043378044919) false = box17503_2_gram493_left := by decide +kernel

private def box17503_2_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram493_run8 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram493_right : Option (Grid 11) := box17503_2_gram493_rightRows.map Grid.ofRows
private theorem box17503_2_gram493_right_eq : splitChild? row17503Orientation.signs box17503_2_gram493_run8 0 0 1 8 (158043378044919) true = box17503_2_gram493_right := by decide +kernel

private def box17503_2_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram493_left.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a174814381a25121a053a851a850a8519887a3a083954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram494_run0 : Option (Grid 11) := box17503_2_gram494_run0Rows.map Grid.ofRows
private theorem box17503_2_gram494_run0_eq : (box17503_2_gram493_left.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a174814381a25121a053a851a850a8519887a3a083954384a1a38193814381a0818031)) = box17503_2_gram494_run0 := by decide +kernel

private def box17503_2_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram494_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a174814381a25121a053a851a850a8519887a3))).map Grid.toRows)
private def box17503_2_gram494_run8 : Option (Grid 11) := box17503_2_gram494_run8Rows.map Grid.ofRows
private theorem box17503_2_gram494_run8_eq : (box17503_2_gram494_run0.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a174814381a25121a053a851a850a8519887a3)) = box17503_2_gram494_run8 := by decide +kernel

private def box17503_2_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram494_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a17481))).map Grid.toRows)
private def box17503_2_gram494_run16 : Option (Grid 11) := box17503_2_gram494_run16Rows.map Grid.ofRows
private theorem box17503_2_gram494_run16_eq : (box17503_2_gram494_run8.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a17481)) = box17503_2_gram494_run16 := by decide +kernel

private def box17503_2_gram494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram494_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a4))).map Grid.toRows)
private def box17503_2_gram494_run24 : Option (Grid 11) := box17503_2_gram494_run24Rows.map Grid.ofRows
private theorem box17503_2_gram494_run24_eq : (box17503_2_gram494_run16.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a4)) = box17503_2_gram494_run24 := by decide +kernel

private def box17503_2_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram494_run24.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a2517251))).map Grid.toRows)
private def box17503_2_gram494_run32 : Option (Grid 11) := box17503_2_gram494_run32Rows.map Grid.ofRows
private theorem box17503_2_gram494_run32_eq : (box17503_2_gram494_run24.bind (run row17503Orientation.signs 8 0x217661947183645391a26592637287a192a1a2517251)) = box17503_2_gram494_run32 := by decide +kernel

private def box17503_2_gram494_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram494_run32.bind (run row17503Orientation.signs 3 0x217661947183))).map Grid.toRows)
private def box17503_2_gram494_run40 : Option (Grid 11) := box17503_2_gram494_run40Rows.map Grid.ofRows
private theorem box17503_2_gram494_run40_eq : (box17503_2_gram494_run32.bind (run row17503Orientation.signs 3 0x217661947183)) = box17503_2_gram494_run40 := by decide +kernel

private theorem box17503_2_gram494_run : box17503_2_gram493_left.bind (run row17503Orientation.signs 43 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a174814381a25121a053a851a850a8519887a3a083954384a1a38193814381a0818031) = box17503_2_gram494_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a174814381a25121a053a851a850a8519887a3a083954384a1a38193814381a0818031 box17503_2_gram494_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a174814381a25121a053a851a850a8519887a3 box17503_2_gram494_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a17481 box17503_2_gram494_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a4 box17503_2_gram494_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x217661947183645391a26592637287a192a1a2517251 box17503_2_gram494_run32_eq (box17503_2_gram494_run40_eq)))))

def box17503_2_gram494 : Tree 11 := .close 43 0x217661947183645391a26592637287a192a1a251725121306120321032a872969276a98571a49543605275a174a154a192a172a174814381a25121a053a851a850a8519887a3a083954384a1a38193814381a0818031
private theorem box17503_2_gram494_checked : box17503_2_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram493_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram494_run (by decide +kernel)

private def box17503_2_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram493_right.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a891a851a8519891847483954397a187a184a1a981a38193814381a08184318031))).map Grid.toRows)
private def box17503_2_gram495_run0 : Option (Grid 11) := box17503_2_gram495_run0Rows.map Grid.ofRows
private theorem box17503_2_gram495_run0_eq : (box17503_2_gram493_right.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a891a851a8519891847483954397a187a184a1a981a38193814381a08184318031)) = box17503_2_gram495_run0 := by decide +kernel

private def box17503_2_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram495_run0.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a891a851a8519891847483954397a187a1))).map Grid.toRows)
private def box17503_2_gram495_run8 : Option (Grid 11) := box17503_2_gram495_run8Rows.map Grid.ofRows
private theorem box17503_2_gram495_run8_eq : (box17503_2_gram495_run0.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a891a851a8519891847483954397a187a1)) = box17503_2_gram495_run8 := by decide +kernel

private def box17503_2_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram495_run8.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a8))).map Grid.toRows)
private def box17503_2_gram495_run16 : Option (Grid 11) := box17503_2_gram495_run16Rows.map Grid.ofRows
private theorem box17503_2_gram495_run16_eq : (box17503_2_gram495_run8.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a8)) = box17503_2_gram495_run16 := by decide +kernel

private def box17503_2_gram495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram495_run16.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a1))).map Grid.toRows)
private def box17503_2_gram495_run24 : Option (Grid 11) := box17503_2_gram495_run24Rows.map Grid.ofRows
private theorem box17503_2_gram495_run24_eq : (box17503_2_gram495_run16.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a1)) = box17503_2_gram495_run24 := by decide +kernel

private def box17503_2_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram495_run24.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a2517251))).map Grid.toRows)
private def box17503_2_gram495_run32 : Option (Grid 11) := box17503_2_gram495_run32Rows.map Grid.ofRows
private theorem box17503_2_gram495_run32_eq : (box17503_2_gram495_run24.bind (run row17503Orientation.signs 8 0x42934253924354a1425121a0a210321021a953a842969276a2517251)) = box17503_2_gram495_run32 := by decide +kernel

private def box17503_2_gram495_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram495_run32.bind (run row17503Orientation.signs 6 0x42934253924354a1425121a0))).map Grid.toRows)
private def box17503_2_gram495_run40 : Option (Grid 11) := box17503_2_gram495_run40Rows.map Grid.ofRows
private theorem box17503_2_gram495_run40_eq : (box17503_2_gram495_run32.bind (run row17503Orientation.signs 6 0x42934253924354a1425121a0)) = box17503_2_gram495_run40 := by decide +kernel

private theorem box17503_2_gram495_run : box17503_2_gram493_right.bind (run row17503Orientation.signs 46 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a891a851a8519891847483954397a187a184a1a981a38193814381a08184318031) = box17503_2_gram495_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a891a851a8519891847483954397a187a184a1a981a38193814381a08184318031 box17503_2_gram495_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a891a851a8519891847483954397a187a1 box17503_2_gram495_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a8 box17503_2_gram495_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a1 box17503_2_gram495_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x42934253924354a1425121a0a210321021a953a842969276a2517251 box17503_2_gram495_run32_eq (box17503_2_gram495_run40_eq)))))

def box17503_2_gram495 : Tree 11 := .close 46 0x42934253924354a1425121a0a210321021a953a842969276a251725121a0519864a771a4954375a174a154a192a193814381a941a341a041403153a891a851a8519891847483954397a187a184a1a981a38193814381a08184318031
private theorem box17503_2_gram495_checked : box17503_2_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram493_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram495_run (by decide +kernel)

def box17503_2_gram493 : Tree 11 := .split 9 0x97a154a1a94153a891a851a882a5a28584a1 1 8 (158043378044919) box17503_2_gram494 box17503_2_gram495
private theorem box17503_2_gram493_checked : box17503_2_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram492_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram493_run box17503_2_gram493_left_eq box17503_2_gram493_right_eq box17503_2_gram494_checked box17503_2_gram495_checked

private def box17503_2_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram492_right.bind (run row17503Orientation.signs 4 0x90319381a031a381))).map Grid.toRows)
private def box17503_2_gram496_run0 : Option (Grid 11) := box17503_2_gram496_run0Rows.map Grid.ofRows
private theorem box17503_2_gram496_run0_eq : (box17503_2_gram492_right.bind (run row17503Orientation.signs 4 0x90319381a031a381)) = box17503_2_gram496_run0 := by decide +kernel

private theorem box17503_2_gram496_run : box17503_2_gram492_right.bind (run row17503Orientation.signs 4 0x90319381a031a381) = box17503_2_gram496_run0 :=
  box17503_2_gram496_run0_eq

private def box17503_2_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram496_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram496_left : Option (Grid 11) := box17503_2_gram496_leftRows.map Grid.ofRows
private theorem box17503_2_gram496_left_eq : splitChild? row17503Orientation.signs box17503_2_gram496_run0 0 0 1 8 (158043378044919) false = box17503_2_gram496_left := by decide +kernel

private def box17503_2_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram496_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram496_right : Option (Grid 11) := box17503_2_gram496_rightRows.map Grid.ofRows
private theorem box17503_2_gram496_right_eq : splitChild? row17503Orientation.signs box17503_2_gram496_run0 0 0 1 8 (158043378044919) true = box17503_2_gram496_right := by decide +kernel

private def box17503_2_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram496_left.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_2_gram497_run0 : Option (Grid 11) := box17503_2_gram497_run0Rows.map Grid.ofRows
private theorem box17503_2_gram497_run0_eq : (box17503_2_gram496_left.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031)) = box17503_2_gram497_run0 := by decide +kernel

private def box17503_2_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram497_run0.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a251a980215051a850a8))).map Grid.toRows)
private def box17503_2_gram497_run8 : Option (Grid 11) := box17503_2_gram497_run8Rows.map Grid.ofRows
private theorem box17503_2_gram497_run8_eq : (box17503_2_gram497_run0.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a251a980215051a850a8)) = box17503_2_gram497_run8 := by decide +kernel

private def box17503_2_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram497_run8.bind (run row17503Orientation.signs 3 0x21a772969276))).map Grid.toRows)
private def box17503_2_gram497_run16 : Option (Grid 11) := box17503_2_gram497_run16Rows.map Grid.ofRows
private theorem box17503_2_gram497_run16_eq : (box17503_2_gram497_run8.bind (run row17503Orientation.signs 3 0x21a772969276)) = box17503_2_gram497_run16 := by decide +kernel

private theorem box17503_2_gram497_run : box17503_2_gram496_left.bind (run row17503Orientation.signs 19 0x21a77296927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031) = box17503_2_gram497_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031 box17503_2_gram497_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296927697a192a172a1a251a980215051a850a8 box17503_2_gram497_run8_eq (box17503_2_gram497_run16_eq))

def box17503_2_gram497 : Tree 11 := .close 19 0x21a77296927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031
private theorem box17503_2_gram497_checked : box17503_2_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram496_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram497_run (by decide +kernel)

private def box17503_2_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram496_right.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4954374a154a140a1748193814381a08153a891a851a887a3a08384a1a3818031))).map Grid.toRows)
private def box17503_2_gram498_run0 : Option (Grid 11) := box17503_2_gram498_run0Rows.map Grid.ofRows
private theorem box17503_2_gram498_run0_eq : (box17503_2_gram496_right.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4954374a154a140a1748193814381a08153a891a851a887a3a08384a1a3818031)) = box17503_2_gram498_run0 := by decide +kernel

private def box17503_2_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram498_run0.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4954374a154a140a1748193814381a081))).map Grid.toRows)
private def box17503_2_gram498_run8 : Option (Grid 11) := box17503_2_gram498_run8Rows.map Grid.ofRows
private theorem box17503_2_gram498_run8_eq : (box17503_2_gram498_run0.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4954374a154a140a1748193814381a081)) = box17503_2_gram498_run8 := by decide +kernel

private def box17503_2_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram498_run8.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4))).map Grid.toRows)
private def box17503_2_gram498_run16 : Option (Grid 11) := box17503_2_gram498_run16Rows.map Grid.ofRows
private theorem box17503_2_gram498_run16_eq : (box17503_2_gram498_run8.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4)) = box17503_2_gram498_run16 := by decide +kernel

private def box17503_2_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram498_run16.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a941))).map Grid.toRows)
private def box17503_2_gram498_run24 : Option (Grid 11) := box17503_2_gram498_run24Rows.map Grid.ofRows
private theorem box17503_2_gram498_run24_eq : (box17503_2_gram498_run16.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a941)) = box17503_2_gram498_run24 := by decide +kernel

private def box17503_2_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram498_run24.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a9859543))).map Grid.toRows)
private def box17503_2_gram498_run32 : Option (Grid 11) := box17503_2_gram498_run32Rows.map Grid.ofRows
private theorem box17503_2_gram498_run32_eq : (box17503_2_gram498_run24.bind (run row17503Orientation.signs 8 0xa2512180824021305120a210321021a932a842969276a9859543)) = box17503_2_gram498_run32 := by decide +kernel

private def box17503_2_gram498_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram498_run32.bind (run row17503Orientation.signs 5 0xa2512180824021305120))).map Grid.toRows)
private def box17503_2_gram498_run40 : Option (Grid 11) := box17503_2_gram498_run40Rows.map Grid.ofRows
private theorem box17503_2_gram498_run40_eq : (box17503_2_gram498_run32.bind (run row17503Orientation.signs 5 0xa2512180824021305120)) = box17503_2_gram498_run40 := by decide +kernel

private theorem box17503_2_gram498_run : box17503_2_gram496_right.bind (run row17503Orientation.signs 45 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4954374a154a140a1748193814381a08153a891a851a887a3a08384a1a3818031) = box17503_2_gram498_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4954374a154a140a1748193814381a08153a891a851a887a3a08384a1a3818031 box17503_2_gram498_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4954374a154a140a1748193814381a081 box17503_2_gram498_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4 box17503_2_gram498_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a941 box17503_2_gram498_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa2512180824021305120a210321021a932a842969276a9859543 box17503_2_gram498_run32_eq (box17503_2_gram498_run40_eq)))))

def box17503_2_gram498 : Tree 11 := .close 45 0xa2512180824021305120a210321021a932a842969276a985954397a154a192a172a142a1a2514251a94182a021a051a850a8519864a7a98571a4954374a154a140a1748193814381a08153a891a851a887a3a08384a1a3818031
private theorem box17503_2_gram498_checked : box17503_2_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram496_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram498_run (by decide +kernel)

def box17503_2_gram496 : Tree 11 := .split 4 0x90319381a031a381 1 8 (158043378044919) box17503_2_gram497 box17503_2_gram498
private theorem box17503_2_gram496_checked : box17503_2_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram492_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram496_run box17503_2_gram496_left_eq box17503_2_gram496_right_eq box17503_2_gram497_checked box17503_2_gram498_checked

def box17503_2_gram492 : Tree 11 := .split 1 0xa371 8 10 (-130949914761346) box17503_2_gram493 box17503_2_gram496
private theorem box17503_2_gram492_checked : box17503_2_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram491_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram492_run box17503_2_gram492_left_eq box17503_2_gram492_right_eq box17503_2_gram493_checked box17503_2_gram496_checked

private def box17503_2_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram491_right.bind (run row17503Orientation.signs 6 0x75a891a451a487a184a1a371))).map Grid.toRows)
private def box17503_2_gram499_run0 : Option (Grid 11) := box17503_2_gram499_run0Rows.map Grid.ofRows
private theorem box17503_2_gram499_run0_eq : (box17503_2_gram491_right.bind (run row17503Orientation.signs 6 0x75a891a451a487a184a1a371)) = box17503_2_gram499_run0 := by decide +kernel

private theorem box17503_2_gram499_run : box17503_2_gram491_right.bind (run row17503Orientation.signs 6 0x75a891a451a487a184a1a371) = box17503_2_gram499_run0 :=
  box17503_2_gram499_run0_eq

private def box17503_2_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram499_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram499_left : Option (Grid 11) := box17503_2_gram499_leftRows.map Grid.ofRows
private theorem box17503_2_gram499_left_eq : splitChild? row17503Orientation.signs box17503_2_gram499_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram499_left := by decide +kernel

private def box17503_2_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram499_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram499_right : Option (Grid 11) := box17503_2_gram499_rightRows.map Grid.ofRows
private theorem box17503_2_gram499_right_eq : splitChild? row17503Orientation.signs box17503_2_gram499_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram499_right := by decide +kernel

private def box17503_2_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram499_left.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543504375a154a190a193814381a941903153a891a851a8a28584a140a1a381a081))).map Grid.toRows)
private def box17503_2_gram500_run0 : Option (Grid 11) := box17503_2_gram500_run0Rows.map Grid.ofRows
private theorem box17503_2_gram500_run0_eq : (box17503_2_gram499_left.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543504375a154a190a193814381a941903153a891a851a8a28584a140a1a381a081)) = box17503_2_gram500_run0 := by decide +kernel

private def box17503_2_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram500_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543504375a154a190a193814381a9419031))).map Grid.toRows)
private def box17503_2_gram500_run8 : Option (Grid 11) := box17503_2_gram500_run8Rows.map Grid.ofRows
private theorem box17503_2_gram500_run8_eq : (box17503_2_gram500_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543504375a154a190a193814381a9419031)) = box17503_2_gram500_run8 := by decide +kernel

private def box17503_2_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram500_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543))).map Grid.toRows)
private def box17503_2_gram500_run16 : Option (Grid 11) := box17503_2_gram500_run16Rows.map Grid.ofRows
private theorem box17503_2_gram500_run16_eq : (box17503_2_gram500_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543)) = box17503_2_gram500_run16 := by decide +kernel

private def box17503_2_gram500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram500_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a49543))).map Grid.toRows)
private def box17503_2_gram500_run24 : Option (Grid 11) := box17503_2_gram500_run24Rows.map Grid.ofRows
private theorem box17503_2_gram500_run24_eq : (box17503_2_gram500_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a49543)) = box17503_2_gram500_run24 := by decide +kernel

private def box17503_2_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram500_run24.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a172515198))).map Grid.toRows)
private def box17503_2_gram500_run32 : Option (Grid 11) := box17503_2_gram500_run32Rows.map Grid.ofRows
private theorem box17503_2_gram500_run32_eq : (box17503_2_gram500_run24.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a172515198)) = box17503_2_gram500_run32 := by decide +kernel

private def box17503_2_gram500_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram500_run32.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a7))).map Grid.toRows)
private def box17503_2_gram500_run40 : Option (Grid 11) := box17503_2_gram500_run40Rows.map Grid.ofRows
private theorem box17503_2_gram500_run40_eq : (box17503_2_gram500_run32.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a7)) = box17503_2_gram500_run40 := by decide +kernel

private def box17503_2_gram500_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram500_run40.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a950984296))).map Grid.toRows)
private def box17503_2_gram500_run48 : Option (Grid 11) := box17503_2_gram500_run48Rows.map Grid.ofRows
private theorem box17503_2_gram500_run48_eq : (box17503_2_gram500_run40.bind (run row17503Orientation.signs 8 0x90525042953254a192a1a25121305120321021a950984296)) = box17503_2_gram500_run48 := by decide +kernel

private def box17503_2_gram500_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram500_run48.bind (run row17503Orientation.signs 4 0x90525042953254a1))).map Grid.toRows)
private def box17503_2_gram500_run56 : Option (Grid 11) := box17503_2_gram500_run56Rows.map Grid.ofRows
private theorem box17503_2_gram500_run56_eq : (box17503_2_gram500_run48.bind (run row17503Orientation.signs 4 0x90525042953254a1)) = box17503_2_gram500_run56 := by decide +kernel

private theorem box17503_2_gram500_run : box17503_2_gram499_left.bind (run row17503Orientation.signs 60 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543504375a154a190a193814381a941903153a891a851a8a28584a140a1a381a081) = box17503_2_gram500_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543504375a154a190a193814381a941903153a891a851a8a28584a140a1a381a081 box17503_2_gram500_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543504375a154a190a193814381a9419031 box17503_2_gram500_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543 box17503_2_gram500_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a49543 box17503_2_gram500_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a172515198 box17503_2_gram500_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a7 box17503_2_gram500_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x90525042953254a192a1a25121305120321021a950984296 box17503_2_gram500_run48_eq (box17503_2_gram500_run56_eq)))))))

def box17503_2_gram500 : Tree 11 := .close 60 0x90525042953254a192a1a25121305120321021a9509842969276905292a17251425195a8519864a79276954397a175a174a154a1725151987183954387a175a154a1519871a4954374a154a190817451403150a851989543504375a154a190a193814381a941903153a891a851a8a28584a140a1a381a081
private theorem box17503_2_gram500_checked : box17503_2_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram499_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram500_run (by decide +kernel)

private def box17503_2_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram499_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8))).map Grid.toRows)
private def box17503_2_gram501_run0 : Option (Grid 11) := box17503_2_gram501_run0Rows.map Grid.ofRows
private theorem box17503_2_gram501_run0_eq : (box17503_2_gram499_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8)) = box17503_2_gram501_run0 := by decide +kernel

private theorem box17503_2_gram501_run : box17503_2_gram499_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8) = box17503_2_gram501_run0 :=
  box17503_2_gram501_run0_eq

private def box17503_2_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram501_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram501_left : Option (Grid 11) := box17503_2_gram501_leftRows.map Grid.ofRows
private theorem box17503_2_gram501_left_eq : splitChild? row17503Orientation.signs box17503_2_gram501_run0 0 0 1 8 (158043378044919) false = box17503_2_gram501_left := by decide +kernel

private def box17503_2_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram501_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram501_right : Option (Grid 11) := box17503_2_gram501_rightRows.map Grid.ofRows
private theorem box17503_2_gram501_right_eq : splitChild? row17503Orientation.signs box17503_2_gram501_run0 0 0 1 8 (158043378044919) true = box17503_2_gram501_right := by decide +kernel

private def box17503_2_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram501_left.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a941215091a850a8a98571a4954375a174a154a17481a081a03151a85198954384a1a381938143818031))).map Grid.toRows)
private def box17503_2_gram502_run0 : Option (Grid 11) := box17503_2_gram502_run0Rows.map Grid.ofRows
private theorem box17503_2_gram502_run0_eq : (box17503_2_gram501_left.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a941215091a850a8a98571a4954375a174a154a17481a081a03151a85198954384a1a381938143818031)) = box17503_2_gram502_run0 := by decide +kernel

private def box17503_2_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram502_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a941215091a850a8a98571a4954375a174a154a17481a081a031))).map Grid.toRows)
private def box17503_2_gram502_run8 : Option (Grid 11) := box17503_2_gram502_run8Rows.map Grid.ofRows
private theorem box17503_2_gram502_run8_eq : (box17503_2_gram502_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a941215091a850a8a98571a4954375a174a154a17481a081a031)) = box17503_2_gram502_run8 := by decide +kernel

private def box17503_2_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram502_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a941215091a850a8a985))).map Grid.toRows)
private def box17503_2_gram502_run16 : Option (Grid 11) := box17503_2_gram502_run16Rows.map Grid.ofRows
private theorem box17503_2_gram502_run16_eq : (box17503_2_gram502_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a2517251a941215091a850a8a985)) = box17503_2_gram502_run16 := by decide +kernel

private def box17503_2_gram502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram502_run16.bind (run row17503Orientation.signs 3 0x927697a474a1))).map Grid.toRows)
private def box17503_2_gram502_run24 : Option (Grid 11) := box17503_2_gram502_run24Rows.map Grid.ofRows
private theorem box17503_2_gram502_run24_eq : (box17503_2_gram502_run16.bind (run row17503Orientation.signs 3 0x927697a474a1)) = box17503_2_gram502_run24 := by decide +kernel

private theorem box17503_2_gram502_run : box17503_2_gram501_left.bind (run row17503Orientation.signs 27 0x927697a474a192a1a2517251a941215091a850a8a98571a4954375a174a154a17481a081a03151a85198954384a1a381938143818031) = box17503_2_gram502_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x927697a474a192a1a2517251a941215091a850a8a98571a4954375a174a154a17481a081a03151a85198954384a1a381938143818031 box17503_2_gram502_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x927697a474a192a1a2517251a941215091a850a8a98571a4954375a174a154a17481a081a031 box17503_2_gram502_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a474a192a1a2517251a941215091a850a8a985 box17503_2_gram502_run16_eq (box17503_2_gram502_run24_eq)))

def box17503_2_gram502 : Tree 11 := .close 27 0x927697a474a192a1a2517251a941215091a850a8a98571a4954375a174a154a17481a081a03151a85198954384a1a381938143818031
private theorem box17503_2_gram502_checked : box17503_2_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram501_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram502_run (by decide +kernel)

private def box17503_2_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram501_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4954375a174a154a19381745191a851a851989184954384a1a381938143818431))).map Grid.toRows)
private def box17503_2_gram503_run0 : Option (Grid 11) := box17503_2_gram503_run0Rows.map Grid.ofRows
private theorem box17503_2_gram503_run0_eq : (box17503_2_gram501_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4954375a174a154a19381745191a851a851989184954384a1a381938143818431)) = box17503_2_gram503_run0 := by decide +kernel

private def box17503_2_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram503_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4954375a174a154a19381745191a851a8))).map Grid.toRows)
private def box17503_2_gram503_run8 : Option (Grid 11) := box17503_2_gram503_run8Rows.map Grid.ofRows
private theorem box17503_2_gram503_run8_eq : (box17503_2_gram503_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4954375a174a154a19381745191a851a8)) = box17503_2_gram503_run8 := by decide +kernel

private def box17503_2_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram503_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4))).map Grid.toRows)
private def box17503_2_gram503_run16 : Option (Grid 11) := box17503_2_gram503_run16Rows.map Grid.ofRows
private theorem box17503_2_gram503_run16_eq : (box17503_2_gram503_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4)) = box17503_2_gram503_run16 := by decide +kernel

private def box17503_2_gram503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram503_run16.bind (run row17503Orientation.signs 7 0x321032a921a9927697a491a474a1))).map Grid.toRows)
private def box17503_2_gram503_run24 : Option (Grid 11) := box17503_2_gram503_run24Rows.map Grid.ofRows
private theorem box17503_2_gram503_run24_eq : (box17503_2_gram503_run16.bind (run row17503Orientation.signs 7 0x321032a921a9927697a491a474a1)) = box17503_2_gram503_run24 := by decide +kernel

private theorem box17503_2_gram503_run : box17503_2_gram501_right.bind (run row17503Orientation.signs 31 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4954375a174a154a19381745191a851a851989184954384a1a381938143818431) = box17503_2_gram503_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4954375a174a154a19381745191a851a851989184954384a1a381938143818431 box17503_2_gram503_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4954375a174a154a19381745191a851a8 box17503_2_gram503_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4 box17503_2_gram503_run16_eq (box17503_2_gram503_run24_eq)))

def box17503_2_gram503 : Tree 11 := .close 31 0x321032a921a9927697a491a474a19381a2517251a94191a85198a98571a4954375a174a154a19381745191a851a851989184954384a1a381938143818431
private theorem box17503_2_gram503_checked : box17503_2_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram501_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram503_run (by decide +kernel)

def box17503_2_gram501 : Tree 11 := .split 4 0x54a153a891a851a8 1 8 (158043378044919) box17503_2_gram502 box17503_2_gram503
private theorem box17503_2_gram501_checked : box17503_2_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram499_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram501_run box17503_2_gram501_left_eq box17503_2_gram501_right_eq box17503_2_gram502_checked box17503_2_gram503_checked

def box17503_2_gram499 : Tree 11 := .split 6 0x75a891a451a487a184a1a371 8 10 (-130949914761346) box17503_2_gram500 box17503_2_gram501
private theorem box17503_2_gram499_checked : box17503_2_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram491_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram499_run box17503_2_gram499_left_eq box17503_2_gram499_right_eq box17503_2_gram500_checked box17503_2_gram501_checked

def box17503_2_gram491 : Tree 11 := .split 1 0x8031 1 10 (105126949014548) box17503_2_gram492 box17503_2_gram499
private theorem box17503_2_gram491_checked : box17503_2_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram490_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram491_run box17503_2_gram491_left_eq box17503_2_gram491_right_eq box17503_2_gram492_checked box17503_2_gram499_checked

private def box17503_2_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram490_right.bind (run row17503Orientation.signs 8 0x53a8438190314031a31075a891a851a884a193814381a08184318031))).map Grid.toRows)
private def box17503_2_gram504_run0 : Option (Grid 11) := box17503_2_gram504_run0Rows.map Grid.ofRows
private theorem box17503_2_gram504_run0_eq : (box17503_2_gram490_right.bind (run row17503Orientation.signs 8 0x53a8438190314031a31075a891a851a884a193814381a08184318031)) = box17503_2_gram504_run0 := by decide +kernel

private def box17503_2_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram504_run0.bind (run row17503Orientation.signs 6 0x53a8438190314031a31075a8))).map Grid.toRows)
private def box17503_2_gram504_run8 : Option (Grid 11) := box17503_2_gram504_run8Rows.map Grid.ofRows
private theorem box17503_2_gram504_run8_eq : (box17503_2_gram504_run0.bind (run row17503Orientation.signs 6 0x53a8438190314031a31075a8)) = box17503_2_gram504_run8 := by decide +kernel

private theorem box17503_2_gram504_run : box17503_2_gram490_right.bind (run row17503Orientation.signs 14 0x53a8438190314031a31075a891a851a884a193814381a08184318031) = box17503_2_gram504_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x53a8438190314031a31075a891a851a884a193814381a08184318031 box17503_2_gram504_run0_eq (box17503_2_gram504_run8_eq)

private def box17503_2_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram504_run8 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram504_left : Option (Grid 11) := box17503_2_gram504_leftRows.map Grid.ofRows
private theorem box17503_2_gram504_left_eq : splitChild? row17503Orientation.signs box17503_2_gram504_run8 0 0 1 10 (105126949014548) false = box17503_2_gram504_left := by decide +kernel

private def box17503_2_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram504_run8 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram504_right : Option (Grid 11) := box17503_2_gram504_rightRows.map Grid.ofRows
private theorem box17503_2_gram504_right_eq : splitChild? row17503Orientation.signs box17503_2_gram504_run8 0 0 1 10 (105126949014548) true = box17503_2_gram504_right := by decide +kernel

private def box17503_2_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram504_left.bind (run row17503Orientation.signs 8 0xa310a0414031504354a1438151a875a184a190a1a941))).map Grid.toRows)
private def box17503_2_gram505_run0 : Option (Grid 11) := box17503_2_gram505_run0Rows.map Grid.ofRows
private theorem box17503_2_gram505_run0_eq : (box17503_2_gram504_left.bind (run row17503Orientation.signs 8 0xa310a0414031504354a1438151a875a184a190a1a941)) = box17503_2_gram505_run0 := by decide +kernel

private def box17503_2_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram505_run0.bind (run row17503Orientation.signs 3 0xa310a0414031))).map Grid.toRows)
private def box17503_2_gram505_run8 : Option (Grid 11) := box17503_2_gram505_run8Rows.map Grid.ofRows
private theorem box17503_2_gram505_run8_eq : (box17503_2_gram505_run0.bind (run row17503Orientation.signs 3 0xa310a0414031)) = box17503_2_gram505_run8 := by decide +kernel

private theorem box17503_2_gram505_run : box17503_2_gram504_left.bind (run row17503Orientation.signs 11 0xa310a0414031504354a1438151a875a184a190a1a941) = box17503_2_gram505_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa310a0414031504354a1438151a875a184a190a1a941 box17503_2_gram505_run0_eq (box17503_2_gram505_run8_eq)

private def box17503_2_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram505_run8 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram505_left : Option (Grid 11) := box17503_2_gram505_leftRows.map Grid.ofRows
private theorem box17503_2_gram505_left_eq : splitChild? row17503Orientation.signs box17503_2_gram505_run8 0 0 8 10 (-130949914761346) false = box17503_2_gram505_left := by decide +kernel

private def box17503_2_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram505_run8 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram505_right : Option (Grid 11) := box17503_2_gram505_rightRows.map Grid.ofRows
private theorem box17503_2_gram505_right_eq : splitChild? row17503Orientation.signs box17503_2_gram505_run8 0 0 8 10 (-130949914761346) true = box17503_2_gram505_right := by decide +kernel

private def box17503_2_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram505_left.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a193814381a94121a0a21053a891a851a850a8a285748387a184a140a1a381a081))).map Grid.toRows)
private def box17503_2_gram506_run0 : Option (Grid 11) := box17503_2_gram506_run0Rows.map Grid.ofRows
private theorem box17503_2_gram506_run0_eq : (box17503_2_gram505_left.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a193814381a94121a0a21053a891a851a850a8a285748387a184a140a1a381a081)) = box17503_2_gram506_run0 := by decide +kernel

private def box17503_2_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram506_run0.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a193814381a94121a0a21053a891a851a8))).map Grid.toRows)
private def box17503_2_gram506_run8 : Option (Grid 11) := box17503_2_gram506_run8Rows.map Grid.ofRows
private theorem box17503_2_gram506_run8_eq : (box17503_2_gram506_run0.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a193814381a94121a0a21053a891a851a8)) = box17503_2_gram506_run8 := by decide +kernel

private def box17503_2_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram506_run8.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a1))).map Grid.toRows)
private def box17503_2_gram506_run16 : Option (Grid 11) := box17503_2_gram506_run16Rows.map Grid.ofRows
private theorem box17503_2_gram506_run16_eq : (box17503_2_gram506_run8.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a1)) = box17503_2_gram506_run16 := by decide +kernel

private def box17503_2_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram506_run16.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a0414031))).map Grid.toRows)
private def box17503_2_gram506_run24 : Option (Grid 11) := box17503_2_gram506_run24Rows.map Grid.ofRows
private theorem box17503_2_gram506_run24_eq : (box17503_2_gram506_run16.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a0414031)) = box17503_2_gram506_run24 := by decide +kernel

private def box17503_2_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram506_run24.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098))).map Grid.toRows)
private def box17503_2_gram506_run32 : Option (Grid 11) := box17503_2_gram506_run32Rows.map Grid.ofRows
private theorem box17503_2_gram506_run32_eq : (box17503_2_gram506_run24.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098)) = box17503_2_gram506_run32 := by decide +kernel

private def box17503_2_gram506_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram506_run32.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1))).map Grid.toRows)
private def box17503_2_gram506_run40 : Option (Grid 11) := box17503_2_gram506_run40Rows.map Grid.ofRows
private theorem box17503_2_gram506_run40_eq : (box17503_2_gram506_run32.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1)) = box17503_2_gram506_run40 := by decide +kernel

private def box17503_2_gram506_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram506_run40.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9))).map Grid.toRows)
private def box17503_2_gram506_run48 : Option (Grid 11) := box17503_2_gram506_run48Rows.map Grid.ofRows
private theorem box17503_2_gram506_run48_eq : (box17503_2_gram506_run40.bind (run row17503Orientation.signs 8 0x504254a142a150a140a1a051502121505120a21021a9)) = box17503_2_gram506_run48 := by decide +kernel

private def box17503_2_gram506_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram506_run48.bind (run row17503Orientation.signs 3 0x504254a142a1))).map Grid.toRows)
private def box17503_2_gram506_run56 : Option (Grid 11) := box17503_2_gram506_run56Rows.map Grid.ofRows
private theorem box17503_2_gram506_run56_eq : (box17503_2_gram506_run48.bind (run row17503Orientation.signs 3 0x504254a142a1)) = box17503_2_gram506_run56 := by decide +kernel

private theorem box17503_2_gram506_run : box17503_2_gram505_left.bind (run row17503Orientation.signs 59 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a193814381a94121a0a21053a891a851a850a8a285748387a184a140a1a381a081) = box17503_2_gram506_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a193814381a94121a0a21053a891a851a850a8a285748387a184a140a1a381a081 box17503_2_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a193814381a94121a0a21053a891a851a8 box17503_2_gram506_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a1 box17503_2_gram506_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a0414031 box17503_2_gram506_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098 box17503_2_gram506_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1 box17503_2_gram506_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x504254a142a150a140a1a051502121505120a21021a9 box17503_2_gram506_run48_eq (box17503_2_gram506_run56_eq)))))))

def box17503_2_gram506 : Tree 11 := .close 59 0x504254a142a150a140a1a051502121505120a21021a9509842969276907691a4605297a192a1657172514251a94121a091a851985098a98561949084905275a170a1a041403164a995a8519871a4954374a154a192a193814381a94121a0a21053a891a851a850a8a285748387a184a140a1a381a081
private theorem box17503_2_gram506_checked : box17503_2_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram505_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram506_run (by decide +kernel)

private def box17503_2_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram505_right.bind (run row17503Orientation.signs 8 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a853a85198954374a154a1a371519871a4954374a154a19381745153a891a851a8))).map Grid.toRows)
private def box17503_2_gram507_run0 : Option (Grid 11) := box17503_2_gram507_run0Rows.map Grid.ofRows
private theorem box17503_2_gram507_run0_eq : (box17503_2_gram505_right.bind (run row17503Orientation.signs 8 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a853a85198954374a154a1a371519871a4954374a154a19381745153a891a851a8)) = box17503_2_gram507_run0 := by decide +kernel

private def box17503_2_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram507_run0.bind (run row17503Orientation.signs 8 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a853a85198954374a154a1a371519871a4))).map Grid.toRows)
private def box17503_2_gram507_run8 : Option (Grid 11) := box17503_2_gram507_run8Rows.map Grid.ofRows
private theorem box17503_2_gram507_run8_eq : (box17503_2_gram507_run0.bind (run row17503Orientation.signs 8 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a853a85198954374a154a1a371519871a4)) = box17503_2_gram507_run8 := by decide +kernel

private def box17503_2_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram507_run8.bind (run row17503Orientation.signs 8 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a8))).map Grid.toRows)
private def box17503_2_gram507_run16 : Option (Grid 11) := box17503_2_gram507_run16Rows.map Grid.ofRows
private theorem box17503_2_gram507_run16_eq : (box17503_2_gram507_run8.bind (run row17503Orientation.signs 8 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a8)) = box17503_2_gram507_run16 := by decide +kernel

private def box17503_2_gram507_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram507_run16.bind (run row17503Orientation.signs 8 0x9352953292a19381a251a9412130a210321021a95198927697a4))).map Grid.toRows)
private def box17503_2_gram507_run24 : Option (Grid 11) := box17503_2_gram507_run24Rows.map Grid.ofRows
private theorem box17503_2_gram507_run24_eq : (box17503_2_gram507_run16.bind (run row17503Orientation.signs 8 0x9352953292a19381a251a9412130a210321021a95198927697a4)) = box17503_2_gram507_run24 := by decide +kernel

private def box17503_2_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram507_run24.bind (run row17503Orientation.signs 5 0x9352953292a19381a251))).map Grid.toRows)
private def box17503_2_gram507_run32 : Option (Grid 11) := box17503_2_gram507_run32Rows.map Grid.ofRows
private theorem box17503_2_gram507_run32_eq : (box17503_2_gram507_run24.bind (run row17503Orientation.signs 5 0x9352953292a19381a251)) = box17503_2_gram507_run32 := by decide +kernel

private theorem box17503_2_gram507_run : box17503_2_gram505_right.bind (run row17503Orientation.signs 37 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a853a85198954374a154a1a371519871a4954374a154a19381745153a891a851a8) = box17503_2_gram507_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a853a85198954374a154a1a371519871a4954374a154a19381745153a891a851a8 box17503_2_gram507_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a853a85198954374a154a1a371519871a4 box17503_2_gram507_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a8 box17503_2_gram507_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9352953292a19381a251a9412130a210321021a95198927697a4 box17503_2_gram507_run24_eq (box17503_2_gram507_run32_eq))))

def box17503_2_gram507 : Tree 11 := .close 37 0x9352953292a19381a251a9412130a210321021a95198927697a491a47251a94191a85198a98575a195a853a85198954374a154a1a371519871a4954374a154a19381745153a891a851a8
private theorem box17503_2_gram507_checked : box17503_2_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram505_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram507_run (by decide +kernel)

def box17503_2_gram505 : Tree 11 := .split 11 0xa310a0414031504354a1438151a875a184a190a1a941 8 10 (-130949914761346) box17503_2_gram506 box17503_2_gram507
private theorem box17503_2_gram505_checked : box17503_2_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram504_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram505_run box17503_2_gram505_left_eq box17503_2_gram505_right_eq box17503_2_gram506_checked box17503_2_gram507_checked

private def box17503_2_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram504_right.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a190a193814381a941a31053a891a851a891a451a4748387a184a140a1a381a081))).map Grid.toRows)
private def box17503_2_gram508_run0 : Option (Grid 11) := box17503_2_gram508_run0Rows.map Grid.ofRows
private theorem box17503_2_gram508_run0_eq : (box17503_2_gram504_right.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a190a193814381a941a31053a891a851a891a451a4748387a184a140a1a381a081)) = box17503_2_gram508_run0 := by decide +kernel

private def box17503_2_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram508_run0.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a190a193814381a941a31053a891a851a8))).map Grid.toRows)
private def box17503_2_gram508_run8 : Option (Grid 11) := box17503_2_gram508_run8Rows.map Grid.ofRows
private theorem box17503_2_gram508_run8_eq : (box17503_2_gram508_run0.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a190a193814381a941a31053a891a851a8)) = box17503_2_gram508_run8 := by decide +kernel

private def box17503_2_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram508_run8.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a1))).map Grid.toRows)
private def box17503_2_gram508_run16 : Option (Grid 11) := box17503_2_gram508_run16Rows.map Grid.ofRows
private theorem box17503_2_gram508_run16_eq : (box17503_2_gram508_run8.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a1)) = box17503_2_gram508_run16 := by decide +kernel

private def box17503_2_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram508_run16.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a14031))).map Grid.toRows)
private def box17503_2_gram508_run24 : Option (Grid 11) := box17503_2_gram508_run24Rows.map Grid.ofRows
private theorem box17503_2_gram508_run24_eq : (box17503_2_gram508_run16.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a14031)) = box17503_2_gram508_run24 := by decide +kernel

private def box17503_2_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram508_run24.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198))).map Grid.toRows)
private def box17503_2_gram508_run32 : Option (Grid 11) := box17503_2_gram508_run32Rows.map Grid.ofRows
private theorem box17503_2_gram508_run32_eq : (box17503_2_gram508_run24.bind (run row17503Orientation.signs 8 0xa210a096217661946052a6716571725164802150612050989076605275a165715198)) = box17503_2_gram508_run32 := by decide +kernel

private def box17503_2_gram508_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram508_run32.bind (run row17503Orientation.signs 8 0xa210a096217661946052a671657172516480))).map Grid.toRows)
private def box17503_2_gram508_run40 : Option (Grid 11) := box17503_2_gram508_run40Rows.map Grid.ofRows
private theorem box17503_2_gram508_run40_eq : (box17503_2_gram508_run32.bind (run row17503Orientation.signs 8 0xa210a096217661946052a671657172516480)) = box17503_2_gram508_run40 := by decide +kernel

private def box17503_2_gram508_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram508_run40.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_2_gram508_run48 : Option (Grid 11) := box17503_2_gram508_run48Rows.map Grid.ofRows
private theorem box17503_2_gram508_run48_eq : (box17503_2_gram508_run40.bind (run row17503Orientation.signs 1 0xa210)) = box17503_2_gram508_run48 := by decide +kernel

private theorem box17503_2_gram508_run : box17503_2_gram504_right.bind (run row17503Orientation.signs 49 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a190a193814381a941a31053a891a851a891a451a4748387a184a140a1a381a081) = box17503_2_gram508_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a190a193814381a941a31053a891a851a891a451a4748387a184a140a1a381a081 box17503_2_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a190a193814381a941a31053a891a851a8 box17503_2_gram508_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a1 box17503_2_gram508_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a14031 box17503_2_gram508_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa210a096217661946052a6716571725164802150612050989076605275a165715198 box17503_2_gram508_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa210a096217661946052a671657172516480 box17503_2_gram508_run40_eq (box17503_2_gram508_run48_eq))))))

def box17503_2_gram508 : Tree 11 := .close 49 0xa210a096217661946052a6716571725164802150612050989076605275a165715198a6976194504397a175a154a170a1403164a995a853a8519871a4954374a154a190a193814381a941a31053a891a851a891a451a4748387a184a140a1a381a081
private theorem box17503_2_gram508_checked : box17503_2_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram504_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram508_run (by decide +kernel)

def box17503_2_gram504 : Tree 11 := .split 14 0x53a8438190314031a31075a891a851a884a193814381a08184318031 1 10 (105126949014548) box17503_2_gram505 box17503_2_gram508
private theorem box17503_2_gram504_checked : box17503_2_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram490_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram504_run box17503_2_gram504_left_eq box17503_2_gram504_right_eq box17503_2_gram505_checked box17503_2_gram508_checked

def box17503_2_gram490 : Tree 11 := .split 3 0x91a882a5a285 1 8 (170531361739392) box17503_2_gram491 box17503_2_gram504
theorem box17503_2_gram490_checked : box17503_2_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram489_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram490_run box17503_2_gram490_left_eq box17503_2_gram490_right_eq box17503_2_gram491_checked box17503_2_gram504_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
