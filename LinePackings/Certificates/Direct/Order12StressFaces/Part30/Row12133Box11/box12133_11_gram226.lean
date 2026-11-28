module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram184_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_11_gram226_run0 : Option (Grid 12) := box12133_11_gram226_run0Rows.map Grid.ofRows
private theorem box12133_11_gram226_run0_eq : (box12133_11_gram184_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_11_gram226_run0 := by decide +kernel

private theorem box12133_11_gram226_run : box12133_11_gram184_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_11_gram226_run0 :=
  box12133_11_gram226_run0_eq

private def box12133_11_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram226_run0 0 0 4 8 (67061368043269) false).map Grid.toRows)
private def box12133_11_gram226_left : Option (Grid 12) := box12133_11_gram226_leftRows.map Grid.ofRows
private theorem box12133_11_gram226_left_eq : splitChild? row12133Orientation.signs box12133_11_gram226_run0 0 0 4 8 (67061368043269) false = box12133_11_gram226_left := by decide +kernel

private def box12133_11_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram226_run0 0 0 4 8 (67061368043269) true).map Grid.toRows)
private def box12133_11_gram226_right : Option (Grid 12) := box12133_11_gram226_rightRows.map Grid.ofRows
private theorem box12133_11_gram226_right_eq : splitChild? row12133Orientation.signs box12133_11_gram226_run0 0 0 4 8 (67061368043269) true = box12133_11_gram226_right := by decide +kernel

private def box12133_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram226_left.bind (run row12133Orientation.signs 15 0x54b85183b5805398b0318031b198b184814393814381b498918481434381))).map Grid.toRows)
private def box12133_11_gram227_run0 : Option (Grid 12) := box12133_11_gram227_run0Rows.map Grid.ofRows
private theorem box12133_11_gram227_run0_eq : (box12133_11_gram226_left.bind (run row12133Orientation.signs 15 0x54b85183b5805398b0318031b198b184814393814381b498918481434381)) = box12133_11_gram227_run0 := by decide +kernel

private theorem box12133_11_gram227_run : box12133_11_gram226_left.bind (run row12133Orientation.signs 15 0x54b85183b5805398b0318031b198b184814393814381b498918481434381) = box12133_11_gram227_run0 :=
  box12133_11_gram227_run0_eq

private def box12133_11_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram227_run0 0 0 1 10 (94017899261326) false).map Grid.toRows)
private def box12133_11_gram227_left : Option (Grid 12) := box12133_11_gram227_leftRows.map Grid.ofRows
private theorem box12133_11_gram227_left_eq : splitChild? row12133Orientation.signs box12133_11_gram227_run0 0 0 1 10 (94017899261326) false = box12133_11_gram227_left := by decide +kernel

private def box12133_11_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram227_run0 0 0 1 10 (94017899261326) true).map Grid.toRows)
private def box12133_11_gram227_right : Option (Grid 12) := box12133_11_gram227_rightRows.map Grid.ofRows
private theorem box12133_11_gram227_right_eq : splitChild? row12133Orientation.signs box12133_11_gram227_run0 0 0 1 10 (94017899261326) true = box12133_11_gram227_right := by decide +kernel

private theorem box12133_11_gram228_run : box12133_11_gram227_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram227_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram227_left

private def box12133_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram227_left 0 0 4 8 (49833067712111) false).map Grid.toRows)
private def box12133_11_gram228_left : Option (Grid 12) := box12133_11_gram228_leftRows.map Grid.ofRows
private theorem box12133_11_gram228_left_eq : splitChild? row12133Orientation.signs box12133_11_gram227_left 0 0 4 8 (49833067712111) false = box12133_11_gram228_left := by decide +kernel

private def box12133_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram227_left 0 0 4 8 (49833067712111) true).map Grid.toRows)
private def box12133_11_gram228_right : Option (Grid 12) := box12133_11_gram228_rightRows.map Grid.ofRows
private theorem box12133_11_gram228_right_eq : splitChild? row12133Orientation.signs box12133_11_gram227_left 0 0 4 8 (49833067712111) true = box12133_11_gram228_right := by decide +kernel

private def box12133_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram228_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_11_gram229_run0 : Option (Grid 12) := box12133_11_gram229_run0Rows.map Grid.ofRows
private theorem box12133_11_gram229_run0_eq : (box12133_11_gram228_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_11_gram229_run0 := by decide +kernel

private theorem box12133_11_gram229_run : box12133_11_gram228_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_11_gram229_run0 :=
  box12133_11_gram229_run0_eq

def box12133_11_gram229 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_11_gram229_checked : box12133_11_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram228_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram229_run (by decide +kernel)

private def box12133_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram228_right.bind (run row12133Orientation.signs 10 0x51a4518454b854a1b58151a951a4a94154b8b498))).map Grid.toRows)
private def box12133_11_gram230_run0 : Option (Grid 12) := box12133_11_gram230_run0Rows.map Grid.ofRows
private theorem box12133_11_gram230_run0_eq : (box12133_11_gram228_right.bind (run row12133Orientation.signs 10 0x51a4518454b854a1b58151a951a4a94154b8b498)) = box12133_11_gram230_run0 := by decide +kernel

private theorem box12133_11_gram230_run : box12133_11_gram228_right.bind (run row12133Orientation.signs 10 0x51a4518454b854a1b58151a951a4a94154b8b498) = box12133_11_gram230_run0 :=
  box12133_11_gram230_run0_eq

def box12133_11_gram230 : Tree 12 := .close 10 0x51a4518454b854a1b58151a951a4a94154b8b498
private theorem box12133_11_gram230_checked : box12133_11_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram228_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram230_run (by decide +kernel)

def box12133_11_gram228 : Tree 12 := .split 0 0x0 4 8 (49833067712111) box12133_11_gram229 box12133_11_gram230
private theorem box12133_11_gram228_checked : box12133_11_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram227_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram228_run box12133_11_gram228_left_eq box12133_11_gram228_right_eq box12133_11_gram229_checked box12133_11_gram230_checked

private def box12133_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram227_right.bind (run row12133Orientation.signs 4 0x54a151a4ba94a941))).map Grid.toRows)
private def box12133_11_gram231_run0 : Option (Grid 12) := box12133_11_gram231_run0Rows.map Grid.ofRows
private theorem box12133_11_gram231_run0_eq : (box12133_11_gram227_right.bind (run row12133Orientation.signs 4 0x54a151a4ba94a941)) = box12133_11_gram231_run0 := by decide +kernel

private theorem box12133_11_gram231_run : box12133_11_gram227_right.bind (run row12133Orientation.signs 4 0x54a151a4ba94a941) = box12133_11_gram231_run0 :=
  box12133_11_gram231_run0_eq

private def box12133_11_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram231_run0 0 0 4 8 (49833067712111) false).map Grid.toRows)
private def box12133_11_gram231_left : Option (Grid 12) := box12133_11_gram231_leftRows.map Grid.ofRows
private theorem box12133_11_gram231_left_eq : splitChild? row12133Orientation.signs box12133_11_gram231_run0 0 0 4 8 (49833067712111) false = box12133_11_gram231_left := by decide +kernel

private def box12133_11_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram231_run0 0 0 4 8 (49833067712111) true).map Grid.toRows)
private def box12133_11_gram231_right : Option (Grid 12) := box12133_11_gram231_rightRows.map Grid.ofRows
private theorem box12133_11_gram231_right_eq : splitChild? row12133Orientation.signs box12133_11_gram231_run0 0 0 4 8 (49833067712111) true = box12133_11_gram231_right := by decide +kernel

private def box12133_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram231_left.bind (run row12133Orientation.signs 7 0x91a4a95151b8b198918481434381))).map Grid.toRows)
private def box12133_11_gram232_run0 : Option (Grid 12) := box12133_11_gram232_run0Rows.map Grid.ofRows
private theorem box12133_11_gram232_run0_eq : (box12133_11_gram231_left.bind (run row12133Orientation.signs 7 0x91a4a95151b8b198918481434381)) = box12133_11_gram232_run0 := by decide +kernel

private theorem box12133_11_gram232_run : box12133_11_gram231_left.bind (run row12133Orientation.signs 7 0x91a4a95151b8b198918481434381) = box12133_11_gram232_run0 :=
  box12133_11_gram232_run0_eq

def box12133_11_gram232 : Tree 12 := .close 7 0x91a4a95151b8b198918481434381
private theorem box12133_11_gram232_checked : box12133_11_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram231_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram232_run (by decide +kernel)

private def box12133_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram231_right.bind (run row12133Orientation.signs 23 0xa54151ba51a954b851b8b1a5ba85b1a451a45183b5a1ba41a84154b8b4985398b198ba859384b18481434381a841))).map Grid.toRows)
private def box12133_11_gram233_run0 : Option (Grid 12) := box12133_11_gram233_run0Rows.map Grid.ofRows
private theorem box12133_11_gram233_run0_eq : (box12133_11_gram231_right.bind (run row12133Orientation.signs 23 0xa54151ba51a954b851b8b1a5ba85b1a451a45183b5a1ba41a84154b8b4985398b198ba859384b18481434381a841)) = box12133_11_gram233_run0 := by decide +kernel

private theorem box12133_11_gram233_run : box12133_11_gram231_right.bind (run row12133Orientation.signs 23 0xa54151ba51a954b851b8b1a5ba85b1a451a45183b5a1ba41a84154b8b4985398b198ba859384b18481434381a841) = box12133_11_gram233_run0 :=
  box12133_11_gram233_run0_eq

def box12133_11_gram233 : Tree 12 := .close 23 0xa54151ba51a954b851b8b1a5ba85b1a451a45183b5a1ba41a84154b8b4985398b198ba859384b18481434381a841
private theorem box12133_11_gram233_checked : box12133_11_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram231_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram233_run (by decide +kernel)

def box12133_11_gram231 : Tree 12 := .split 4 0x54a151a4ba94a941 4 8 (49833067712111) box12133_11_gram232 box12133_11_gram233
private theorem box12133_11_gram231_checked : box12133_11_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram227_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram231_run box12133_11_gram231_left_eq box12133_11_gram231_right_eq box12133_11_gram232_checked box12133_11_gram233_checked

def box12133_11_gram227 : Tree 12 := .split 15 0x54b85183b5805398b0318031b198b184814393814381b498918481434381 1 10 (94017899261326) box12133_11_gram228 box12133_11_gram231
private theorem box12133_11_gram227_checked : box12133_11_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram226_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram227_run box12133_11_gram227_left_eq box12133_11_gram227_right_eq box12133_11_gram228_checked box12133_11_gram231_checked

private def box12133_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram226_right.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_11_gram234_run0 : Option (Grid 12) := box12133_11_gram234_run0Rows.map Grid.ofRows
private theorem box12133_11_gram234_run0_eq : (box12133_11_gram226_right.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_11_gram234_run0 := by decide +kernel

private theorem box12133_11_gram234_run : box12133_11_gram226_right.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_11_gram234_run0 :=
  box12133_11_gram234_run0_eq

private def box12133_11_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram234_run0 0 0 1 10 (94017899261326) false).map Grid.toRows)
private def box12133_11_gram234_left : Option (Grid 12) := box12133_11_gram234_leftRows.map Grid.ofRows
private theorem box12133_11_gram234_left_eq : splitChild? row12133Orientation.signs box12133_11_gram234_run0 0 0 1 10 (94017899261326) false = box12133_11_gram234_left := by decide +kernel

private def box12133_11_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram234_run0 0 0 1 10 (94017899261326) true).map Grid.toRows)
private def box12133_11_gram234_right : Option (Grid 12) := box12133_11_gram234_rightRows.map Grid.ofRows
private theorem box12133_11_gram234_right_eq : splitChild? row12133Orientation.signs box12133_11_gram234_run0 0 0 1 10 (94017899261326) true = box12133_11_gram234_right := by decide +kernel

private theorem box12133_11_gram235_run : box12133_11_gram234_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram234_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram234_left

private def box12133_11_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram234_left 0 0 1 8 (185896485884338) false).map Grid.toRows)
private def box12133_11_gram235_left : Option (Grid 12) := box12133_11_gram235_leftRows.map Grid.ofRows
private theorem box12133_11_gram235_left_eq : splitChild? row12133Orientation.signs box12133_11_gram234_left 0 0 1 8 (185896485884338) false = box12133_11_gram235_left := by decide +kernel

private def box12133_11_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram234_left 0 0 1 8 (185896485884338) true).map Grid.toRows)
private def box12133_11_gram235_right : Option (Grid 12) := box12133_11_gram235_rightRows.map Grid.ofRows
private theorem box12133_11_gram235_right_eq : splitChild? row12133Orientation.signs box12133_11_gram234_left 0 0 1 8 (185896485884338) true = box12133_11_gram235_right := by decide +kernel

private def box12133_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram235_left.bind (run row12133Orientation.signs 7 0xb580b0844031ba844381a8418031))).map Grid.toRows)
private def box12133_11_gram236_run0 : Option (Grid 12) := box12133_11_gram236_run0Rows.map Grid.ofRows
private theorem box12133_11_gram236_run0_eq : (box12133_11_gram235_left.bind (run row12133Orientation.signs 7 0xb580b0844031ba844381a8418031)) = box12133_11_gram236_run0 := by decide +kernel

private theorem box12133_11_gram236_run : box12133_11_gram235_left.bind (run row12133Orientation.signs 7 0xb580b0844031ba844381a8418031) = box12133_11_gram236_run0 :=
  box12133_11_gram236_run0_eq

private def box12133_11_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram236_run0 0 0 4 8 (84289668374427) false).map Grid.toRows)
private def box12133_11_gram236_left : Option (Grid 12) := box12133_11_gram236_leftRows.map Grid.ofRows
private theorem box12133_11_gram236_left_eq : splitChild? row12133Orientation.signs box12133_11_gram236_run0 0 0 4 8 (84289668374427) false = box12133_11_gram236_left := by decide +kernel

private def box12133_11_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram236_run0 0 0 4 8 (84289668374427) true).map Grid.toRows)
private def box12133_11_gram236_right : Option (Grid 12) := box12133_11_gram236_rightRows.map Grid.ofRows
private theorem box12133_11_gram236_right_eq : splitChild? row12133Orientation.signs box12133_11_gram236_run0 0 0 4 8 (84289668374427) true = box12133_11_gram236_right := by decide +kernel

private def box12133_11_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram236_left.bind (run row12133Orientation.signs 22 0xb1a5ba85a8b451a45183b5a1ba4154b85398ba85b5a4b1a451a49384b184ba4154b8b498b198ba859184a841))).map Grid.toRows)
private def box12133_11_gram237_run0 : Option (Grid 12) := box12133_11_gram237_run0Rows.map Grid.ofRows
private theorem box12133_11_gram237_run0_eq : (box12133_11_gram236_left.bind (run row12133Orientation.signs 22 0xb1a5ba85a8b451a45183b5a1ba4154b85398ba85b5a4b1a451a49384b184ba4154b8b498b198ba859184a841)) = box12133_11_gram237_run0 := by decide +kernel

private theorem box12133_11_gram237_run : box12133_11_gram236_left.bind (run row12133Orientation.signs 22 0xb1a5ba85a8b451a45183b5a1ba4154b85398ba85b5a4b1a451a49384b184ba4154b8b498b198ba859184a841) = box12133_11_gram237_run0 :=
  box12133_11_gram237_run0_eq

def box12133_11_gram237 : Tree 12 := .close 22 0xb1a5ba85a8b451a45183b5a1ba4154b85398ba85b5a4b1a451a49384b184ba4154b8b498b198ba859184a841
private theorem box12133_11_gram237_checked : box12133_11_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram236_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram237_run (by decide +kernel)

private def box12133_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram236_right.bind (run row12133Orientation.signs 26 0xa072a2b172b1b2a1b731215051baa1b4b1a4ba415098ba85a8b4b1a49084ba419031b580b498b1985198ba859184b0844081a841))).map Grid.toRows)
private def box12133_11_gram238_run0 : Option (Grid 12) := box12133_11_gram238_run0Rows.map Grid.ofRows
private theorem box12133_11_gram238_run0_eq : (box12133_11_gram236_right.bind (run row12133Orientation.signs 26 0xa072a2b172b1b2a1b731215051baa1b4b1a4ba415098ba85a8b4b1a49084ba419031b580b498b1985198ba859184b0844081a841)) = box12133_11_gram238_run0 := by decide +kernel

private theorem box12133_11_gram238_run : box12133_11_gram236_right.bind (run row12133Orientation.signs 26 0xa072a2b172b1b2a1b731215051baa1b4b1a4ba415098ba85a8b4b1a49084ba419031b580b498b1985198ba859184b0844081a841) = box12133_11_gram238_run0 :=
  box12133_11_gram238_run0_eq

def box12133_11_gram238 : Tree 12 := .close 26 0xa072a2b172b1b2a1b731215051baa1b4b1a4ba415098ba85a8b4b1a49084ba419031b580b498b1985198ba859184b0844081a841
private theorem box12133_11_gram238_checked : box12133_11_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram236_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram238_run (by decide +kernel)

def box12133_11_gram236 : Tree 12 := .split 7 0xb580b0844031ba844381a8418031 4 8 (84289668374427) box12133_11_gram237 box12133_11_gram238
private theorem box12133_11_gram236_checked : box12133_11_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram235_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram236_run box12133_11_gram236_left_eq box12133_11_gram236_right_eq box12133_11_gram237_checked box12133_11_gram238_checked

private def box12133_11_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram235_right.bind (run row12133Orientation.signs 32 0x915454a15198918591a451a4a95154b851a4b5a154b8ba85b5a151a454b8ba85b580b04343b1ba414031ba94b38443b1a941b1985198b38491844381a8418031))).map Grid.toRows)
private def box12133_11_gram239_run0 : Option (Grid 12) := box12133_11_gram239_run0Rows.map Grid.ofRows
private theorem box12133_11_gram239_run0_eq : (box12133_11_gram235_right.bind (run row12133Orientation.signs 32 0x915454a15198918591a451a4a95154b851a4b5a154b8ba85b5a151a454b8ba85b580b04343b1ba414031ba94b38443b1a941b1985198b38491844381a8418031)) = box12133_11_gram239_run0 := by decide +kernel

private theorem box12133_11_gram239_run : box12133_11_gram235_right.bind (run row12133Orientation.signs 32 0x915454a15198918591a451a4a95154b851a4b5a154b8ba85b5a151a454b8ba85b580b04343b1ba414031ba94b38443b1a941b1985198b38491844381a8418031) = box12133_11_gram239_run0 :=
  box12133_11_gram239_run0_eq

def box12133_11_gram239 : Tree 12 := .close 32 0x915454a15198918591a451a4a95154b851a4b5a154b8ba85b5a151a454b8ba85b580b04343b1ba414031ba94b38443b1a941b1985198b38491844381a8418031
private theorem box12133_11_gram239_checked : box12133_11_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram235_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram239_run (by decide +kernel)

def box12133_11_gram235 : Tree 12 := .split 0 0x0 1 8 (185896485884338) box12133_11_gram236 box12133_11_gram239
private theorem box12133_11_gram235_checked : box12133_11_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram234_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram235_run box12133_11_gram235_left_eq box12133_11_gram235_right_eq box12133_11_gram236_checked box12133_11_gram239_checked

private def box12133_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram234_right.bind (run row12133Orientation.signs 2 0xba94a941))).map Grid.toRows)
private def box12133_11_gram240_run0 : Option (Grid 12) := box12133_11_gram240_run0Rows.map Grid.ofRows
private theorem box12133_11_gram240_run0_eq : (box12133_11_gram234_right.bind (run row12133Orientation.signs 2 0xba94a941)) = box12133_11_gram240_run0 := by decide +kernel

private theorem box12133_11_gram240_run : box12133_11_gram234_right.bind (run row12133Orientation.signs 2 0xba94a941) = box12133_11_gram240_run0 :=
  box12133_11_gram240_run0_eq

private def box12133_11_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram240_run0 0 0 1 8 (185896485884338) false).map Grid.toRows)
private def box12133_11_gram240_left : Option (Grid 12) := box12133_11_gram240_leftRows.map Grid.ofRows
private theorem box12133_11_gram240_left_eq : splitChild? row12133Orientation.signs box12133_11_gram240_run0 0 0 1 8 (185896485884338) false = box12133_11_gram240_left := by decide +kernel

private def box12133_11_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram240_run0 0 0 1 8 (185896485884338) true).map Grid.toRows)
private def box12133_11_gram240_right : Option (Grid 12) := box12133_11_gram240_rightRows.map Grid.ofRows
private theorem box12133_11_gram240_right_eq : splitChild? row12133Orientation.signs box12133_11_gram240_run0 0 0 1 8 (185896485884338) true = box12133_11_gram240_right := by decide +kernel

private def box12133_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram240_left.bind (run row12133Orientation.signs 16 0xb580b031b1a4ba85b580b031b1a4ba85b580b198b384b08443814081a8418031))).map Grid.toRows)
private def box12133_11_gram241_run0 : Option (Grid 12) := box12133_11_gram241_run0Rows.map Grid.ofRows
private theorem box12133_11_gram241_run0_eq : (box12133_11_gram240_left.bind (run row12133Orientation.signs 16 0xb580b031b1a4ba85b580b031b1a4ba85b580b198b384b08443814081a8418031)) = box12133_11_gram241_run0 := by decide +kernel

private theorem box12133_11_gram241_run : box12133_11_gram240_left.bind (run row12133Orientation.signs 16 0xb580b031b1a4ba85b580b031b1a4ba85b580b198b384b08443814081a8418031) = box12133_11_gram241_run0 :=
  box12133_11_gram241_run0_eq

private def box12133_11_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram241_run0 0 0 4 8 (84289668374427) false).map Grid.toRows)
private def box12133_11_gram241_left : Option (Grid 12) := box12133_11_gram241_leftRows.map Grid.ofRows
private theorem box12133_11_gram241_left_eq : splitChild? row12133Orientation.signs box12133_11_gram241_run0 0 0 4 8 (84289668374427) false = box12133_11_gram241_left := by decide +kernel

private def box12133_11_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram241_run0 0 0 4 8 (84289668374427) true).map Grid.toRows)
private def box12133_11_gram241_right : Option (Grid 12) := box12133_11_gram241_rightRows.map Grid.ofRows
private theorem box12133_11_gram241_right_eq : splitChild? row12133Orientation.signs box12133_11_gram241_run0 0 0 4 8 (84289668374427) true = box12133_11_gram241_right := by decide +kernel

private def box12133_11_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram241_left.bind (run row12133Orientation.signs 5 0xb1a4b184b498ba85a841))).map Grid.toRows)
private def box12133_11_gram242_run0 : Option (Grid 12) := box12133_11_gram242_run0Rows.map Grid.ofRows
private theorem box12133_11_gram242_run0_eq : (box12133_11_gram241_left.bind (run row12133Orientation.signs 5 0xb1a4b184b498ba85a841)) = box12133_11_gram242_run0 := by decide +kernel

private theorem box12133_11_gram242_run : box12133_11_gram241_left.bind (run row12133Orientation.signs 5 0xb1a4b184b498ba85a841) = box12133_11_gram242_run0 :=
  box12133_11_gram242_run0_eq

def box12133_11_gram242 : Tree 12 := .close 5 0xb1a4b184b498ba85a841
private theorem box12133_11_gram242_checked : box12133_11_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram241_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram242_run (by decide +kernel)

private def box12133_11_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram241_right.bind (run row12133Orientation.signs 4 0xb1a4b498ba85a841))).map Grid.toRows)
private def box12133_11_gram243_run0 : Option (Grid 12) := box12133_11_gram243_run0Rows.map Grid.ofRows
private theorem box12133_11_gram243_run0_eq : (box12133_11_gram241_right.bind (run row12133Orientation.signs 4 0xb1a4b498ba85a841)) = box12133_11_gram243_run0 := by decide +kernel

private theorem box12133_11_gram243_run : box12133_11_gram241_right.bind (run row12133Orientation.signs 4 0xb1a4b498ba85a841) = box12133_11_gram243_run0 :=
  box12133_11_gram243_run0_eq

def box12133_11_gram243 : Tree 12 := .close 4 0xb1a4b498ba85a841
private theorem box12133_11_gram243_checked : box12133_11_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram241_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram243_run (by decide +kernel)

def box12133_11_gram241 : Tree 12 := .split 16 0xb580b031b1a4ba85b580b031b1a4ba85b580b198b384b08443814081a8418031 4 8 (84289668374427) box12133_11_gram242 box12133_11_gram243
private theorem box12133_11_gram241_checked : box12133_11_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram240_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram241_run box12133_11_gram241_left_eq box12133_11_gram241_right_eq box12133_11_gram242_checked box12133_11_gram243_checked

private def box12133_11_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram240_right.bind (run row12133Orientation.signs 17 0xa951a941519891a4a95151a454b8b580b04343b14031b38443b1b198519891848031))).map Grid.toRows)
private def box12133_11_gram244_run0 : Option (Grid 12) := box12133_11_gram244_run0Rows.map Grid.ofRows
private theorem box12133_11_gram244_run0_eq : (box12133_11_gram240_right.bind (run row12133Orientation.signs 17 0xa951a941519891a4a95151a454b8b580b04343b14031b38443b1b198519891848031)) = box12133_11_gram244_run0 := by decide +kernel

private theorem box12133_11_gram244_run : box12133_11_gram240_right.bind (run row12133Orientation.signs 17 0xa951a941519891a4a95151a454b8b580b04343b14031b38443b1b198519891848031) = box12133_11_gram244_run0 :=
  box12133_11_gram244_run0_eq

def box12133_11_gram244 : Tree 12 := .close 17 0xa951a941519891a4a95151a454b8b580b04343b14031b38443b1b198519891848031
private theorem box12133_11_gram244_checked : box12133_11_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram240_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram244_run (by decide +kernel)

def box12133_11_gram240 : Tree 12 := .split 2 0xba94a941 1 8 (185896485884338) box12133_11_gram241 box12133_11_gram244
private theorem box12133_11_gram240_checked : box12133_11_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram234_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram240_run box12133_11_gram240_left_eq box12133_11_gram240_right_eq box12133_11_gram241_checked box12133_11_gram244_checked

def box12133_11_gram234 : Tree 12 := .split 2 0xb4989184 1 10 (94017899261326) box12133_11_gram235 box12133_11_gram240
private theorem box12133_11_gram234_checked : box12133_11_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram226_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram234_run box12133_11_gram234_left_eq box12133_11_gram234_right_eq box12133_11_gram235_checked box12133_11_gram240_checked

def box12133_11_gram226 : Tree 12 := .split 1 0x8431 4 8 (67061368043269) box12133_11_gram227 box12133_11_gram234
theorem box12133_11_gram226_checked : box12133_11_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram184_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram226_run box12133_11_gram226_left_eq box12133_11_gram226_right_eq box12133_11_gram227_checked box12133_11_gram234_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
