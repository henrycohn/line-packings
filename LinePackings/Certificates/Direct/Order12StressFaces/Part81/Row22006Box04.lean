module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22006_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box22006_4_start : Option (Grid 12) := box22006_4_startRows.map Grid.ofRows
private theorem box22006_4_start_eq : (some (angleStart row22006Pattern row22006Cuts (206004498580110, 206373934487043))) = box22006_4_start := by decide +kernel

private def box22006_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_start.bind (run row22006Orientation.signs 20 0x70642153805150212130742032107064215321303210a39773856185a642b6817490946021303210))).map Grid.toRows)
private def box22006_4_gram0_run0 : Option (Grid 12) := box22006_4_gram0_run0Rows.map Grid.ofRows
private theorem box22006_4_gram0_run0_eq : (box22006_4_start.bind (run row22006Orientation.signs 20 0x70642153805150212130742032107064215321303210a39773856185a642b6817490946021303210)) = box22006_4_gram0_run0 := by decide +kernel

private theorem box22006_4_gram0_run : box22006_4_start.bind (run row22006Orientation.signs 20 0x70642153805150212130742032107064215321303210a39773856185a642b6817490946021303210) = box22006_4_gram0_run0 :=
  box22006_4_gram0_run0_eq

private def box22006_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram0_run0 0 0 7 11 (-113219021286511) false).map Grid.toRows)
private def box22006_4_gram0_left : Option (Grid 12) := box22006_4_gram0_leftRows.map Grid.ofRows
private theorem box22006_4_gram0_left_eq : splitChild? row22006Orientation.signs box22006_4_gram0_run0 0 0 7 11 (-113219021286511) false = box22006_4_gram0_left := by decide +kernel

private def box22006_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram0_run0 0 0 7 11 (-113219021286511) true).map Grid.toRows)
private def box22006_4_gram0_right : Option (Grid 12) := box22006_4_gram0_rightRows.map Grid.ofRows
private theorem box22006_4_gram0_right_eq : splitChild? row22006Orientation.signs box22006_4_gram0_run0 0 0 7 11 (-113219021286511) true = box22006_4_gram0_right := by decide +kernel

private def box22006_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram0_left.bind (run row22006Orientation.signs 32 0x432121303210427621a443a27462a342a132324142312130321074a9a397427621a443a2a342a132946021307420321073b8a3974276706421536072b762a34270327420321073b8a3874276a875b27570642153b762a5327532703221307420321074ba73b8b397a387b27570642153213074203210))).map Grid.toRows)
private def box22006_4_gram1_run0 : Option (Grid 12) := box22006_4_gram1_run0Rows.map Grid.ofRows
private theorem box22006_4_gram1_run0_eq : (box22006_4_gram0_left.bind (run row22006Orientation.signs 32 0x432121303210427621a443a27462a342a132324142312130321074a9a397427621a443a2a342a132946021307420321073b8a3974276706421536072b762a34270327420321073b8a3874276a875b27570642153b762a5327532703221307420321074ba73b8b397a387b27570642153213074203210)) = box22006_4_gram1_run0 := by decide +kernel

private def box22006_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram1_run0.bind (run row22006Orientation.signs 27 0x432121303210427621a443a27462a342a132324142312130321074a9a397427621a443a2a342a132946021307420321073b8a3974276))).map Grid.toRows)
private def box22006_4_gram1_run32 : Option (Grid 12) := box22006_4_gram1_run32Rows.map Grid.ofRows
private theorem box22006_4_gram1_run32_eq : (box22006_4_gram1_run0.bind (run row22006Orientation.signs 27 0x432121303210427621a443a27462a342a132324142312130321074a9a397427621a443a2a342a132946021307420321073b8a3974276)) = box22006_4_gram1_run32 := by decide +kernel

private theorem box22006_4_gram1_run : box22006_4_gram0_left.bind (run row22006Orientation.signs 59 0x432121303210427621a443a27462a342a132324142312130321074a9a397427621a443a2a342a132946021307420321073b8a3974276706421536072b762a34270327420321073b8a3874276a875b27570642153b762a5327532703221307420321074ba73b8b397a387b27570642153213074203210) = box22006_4_gram1_run32 :=
  run_from_eq row22006Orientation.signs 32 27 0x432121303210427621a443a27462a342a132324142312130321074a9a397427621a443a2a342a132946021307420321073b8a3974276706421536072b762a34270327420321073b8a3874276a875b27570642153b762a5327532703221307420321074ba73b8b397a387b27570642153213074203210 box22006_4_gram1_run0_eq (box22006_4_gram1_run32_eq)

def box22006_4_gram1 : Tree 12 := .close 59 0x432121303210427621a443a27462a342a132324142312130321074a9a397427621a443a2a342a132946021307420321073b8a3974276706421536072b762a34270327420321073b8a3874276a875b27570642153b762a5327532703221307420321074ba73b8b397a387b27570642153213074203210
private theorem box22006_4_gram1_checked : box22006_4_gram1.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box22006_4_gram1_run (by decide +kernel)

private def box22006_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram0_right.bind (run row22006Orientation.signs 21 0x637250212130321021532130321084a72130742032107064215374203210a8b770642153213074203210))).map Grid.toRows)
private def box22006_4_gram2_run0 : Option (Grid 12) := box22006_4_gram2_run0Rows.map Grid.ofRows
private theorem box22006_4_gram2_run0_eq : (box22006_4_gram0_right.bind (run row22006Orientation.signs 21 0x637250212130321021532130321084a72130742032107064215374203210a8b770642153213074203210)) = box22006_4_gram2_run0 := by decide +kernel

private theorem box22006_4_gram2_run : box22006_4_gram0_right.bind (run row22006Orientation.signs 21 0x637250212130321021532130321084a72130742032107064215374203210a8b770642153213074203210) = box22006_4_gram2_run0 :=
  box22006_4_gram2_run0_eq

private def box22006_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram2_run0 0 0 6 11 (99960511574775) false).map Grid.toRows)
private def box22006_4_gram2_left : Option (Grid 12) := box22006_4_gram2_leftRows.map Grid.ofRows
private theorem box22006_4_gram2_left_eq : splitChild? row22006Orientation.signs box22006_4_gram2_run0 0 0 6 11 (99960511574775) false = box22006_4_gram2_left := by decide +kernel

private def box22006_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram2_run0 0 0 6 11 (99960511574775) true).map Grid.toRows)
private def box22006_4_gram2_right : Option (Grid 12) := box22006_4_gram2_rightRows.map Grid.ofRows
private theorem box22006_4_gram2_right_eq : splitChild? row22006Orientation.signs box22006_4_gram2_run0 0 0 6 11 (99960511574775) true = box22006_4_gram2_right := by decide +kernel

private theorem box22006_4_gram3_run : box22006_4_gram2_left.bind (run row22006Orientation.signs 0 0x0) = box22006_4_gram2_left :=
  run_from_zero row22006Orientation.signs 0 box22006_4_gram2_left

private def box22006_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram2_left 0 0 7 11 (-66641564686245) false).map Grid.toRows)
private def box22006_4_gram3_left : Option (Grid 12) := box22006_4_gram3_leftRows.map Grid.ofRows
private theorem box22006_4_gram3_left_eq : splitChild? row22006Orientation.signs box22006_4_gram2_left 0 0 7 11 (-66641564686245) false = box22006_4_gram3_left := by decide +kernel

private def box22006_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram2_left 0 0 7 11 (-66641564686245) true).map Grid.toRows)
private def box22006_4_gram3_right : Option (Grid 12) := box22006_4_gram3_rightRows.map Grid.ofRows
private theorem box22006_4_gram3_right_eq : splitChild? row22006Orientation.signs box22006_4_gram2_left 0 0 7 11 (-66641564686245) true = box22006_4_gram3_right := by decide +kernel

private theorem box22006_4_gram4_run : box22006_4_gram3_left.bind (run row22006Orientation.signs 0 0x0) = box22006_4_gram3_left :=
  run_from_zero row22006Orientation.signs 0 box22006_4_gram3_left

private def box22006_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram3_left 0 0 6 11 (60012309830376) false).map Grid.toRows)
private def box22006_4_gram4_left : Option (Grid 12) := box22006_4_gram4_leftRows.map Grid.ofRows
private theorem box22006_4_gram4_left_eq : splitChild? row22006Orientation.signs box22006_4_gram3_left 0 0 6 11 (60012309830376) false = box22006_4_gram4_left := by decide +kernel

private def box22006_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram3_left 0 0 6 11 (60012309830376) true).map Grid.toRows)
private def box22006_4_gram4_right : Option (Grid 12) := box22006_4_gram4_rightRows.map Grid.ofRows
private theorem box22006_4_gram4_right_eq : splitChild? row22006Orientation.signs box22006_4_gram3_left 0 0 6 11 (60012309830376) true = box22006_4_gram4_right := by decide +kernel

private def box22006_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram4_left.bind (run row22006Orientation.signs 1 0xb096))).map Grid.toRows)
private def box22006_4_gram5_run0 : Option (Grid 12) := box22006_4_gram5_run0Rows.map Grid.ofRows
private theorem box22006_4_gram5_run0_eq : (box22006_4_gram4_left.bind (run row22006Orientation.signs 1 0xb096)) = box22006_4_gram5_run0 := by decide +kernel

private theorem box22006_4_gram5_run : box22006_4_gram4_left.bind (run row22006Orientation.signs 1 0xb096) = box22006_4_gram5_run0 :=
  box22006_4_gram5_run0_eq

private def box22006_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram5_run0 0 0 7 11 (-89930292986378) false).map Grid.toRows)
private def box22006_4_gram5_left : Option (Grid 12) := box22006_4_gram5_leftRows.map Grid.ofRows
private theorem box22006_4_gram5_left_eq : splitChild? row22006Orientation.signs box22006_4_gram5_run0 0 0 7 11 (-89930292986378) false = box22006_4_gram5_left := by decide +kernel

private def box22006_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram5_run0 0 0 7 11 (-89930292986378) true).map Grid.toRows)
private def box22006_4_gram5_right : Option (Grid 12) := box22006_4_gram5_rightRows.map Grid.ofRows
private theorem box22006_4_gram5_right_eq : splitChild? row22006Orientation.signs box22006_4_gram5_run0 0 0 7 11 (-89930292986378) true = box22006_4_gram5_right := by decide +kernel

private def box22006_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram5_left.bind (run row22006Orientation.signs 14 0x864086a784a784b6a67474bab460b086b083b042a8b7b4a7b397b276))).map Grid.toRows)
private def box22006_4_gram6_run0 : Option (Grid 12) := box22006_4_gram6_run0Rows.map Grid.ofRows
private theorem box22006_4_gram6_run0_eq : (box22006_4_gram5_left.bind (run row22006Orientation.signs 14 0x864086a784a784b6a67474bab460b086b083b042a8b7b4a7b397b276)) = box22006_4_gram6_run0 := by decide +kernel

private theorem box22006_4_gram6_run : box22006_4_gram5_left.bind (run row22006Orientation.signs 14 0x864086a784a784b6a67474bab460b086b083b042a8b7b4a7b397b276) = box22006_4_gram6_run0 :=
  box22006_4_gram6_run0_eq

def box22006_4_gram6 : Tree 12 := .close 14 0x864086a784a784b6a67474bab460b086b083b042a8b7b4a7b397b276
private theorem box22006_4_gram6_checked : box22006_4_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box22006_4_gram6_run (by decide +kernel)

private def box22006_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram5_right.bind (run row22006Orientation.signs 16 0x82418421824084a74276806484ba74bab46084a7b086b052a8b782b7b4a7b276))).map Grid.toRows)
private def box22006_4_gram7_run0 : Option (Grid 12) := box22006_4_gram7_run0Rows.map Grid.ofRows
private theorem box22006_4_gram7_run0_eq : (box22006_4_gram5_right.bind (run row22006Orientation.signs 16 0x82418421824084a74276806484ba74bab46084a7b086b052a8b782b7b4a7b276)) = box22006_4_gram7_run0 := by decide +kernel

private theorem box22006_4_gram7_run : box22006_4_gram5_right.bind (run row22006Orientation.signs 16 0x82418421824084a74276806484ba74bab46084a7b086b052a8b782b7b4a7b276) = box22006_4_gram7_run0 :=
  box22006_4_gram7_run0_eq

def box22006_4_gram7 : Tree 12 := .close 16 0x82418421824084a74276806484ba74bab46084a7b086b052a8b782b7b4a7b276
private theorem box22006_4_gram7_checked : box22006_4_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box22006_4_gram7_run (by decide +kernel)

def box22006_4_gram5 : Tree 12 := .split 1 0xb096 7 11 (-89930292986378) box22006_4_gram6 box22006_4_gram7
private theorem box22006_4_gram5_checked : box22006_4_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_4_gram5_run box22006_4_gram5_left_eq box22006_4_gram5_right_eq box22006_4_gram6_checked box22006_4_gram7_checked

private def box22006_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram4_right.bind (run row22006Orientation.signs 1 0x84b6))).map Grid.toRows)
private def box22006_4_gram8_run0 : Option (Grid 12) := box22006_4_gram8_run0Rows.map Grid.ofRows
private theorem box22006_4_gram8_run0_eq : (box22006_4_gram4_right.bind (run row22006Orientation.signs 1 0x84b6)) = box22006_4_gram8_run0 := by decide +kernel

private theorem box22006_4_gram8_run : box22006_4_gram4_right.bind (run row22006Orientation.signs 1 0x84b6) = box22006_4_gram8_run0 :=
  box22006_4_gram8_run0_eq

private def box22006_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram8_run0 0 0 7 11 (-89930292986378) false).map Grid.toRows)
private def box22006_4_gram8_left : Option (Grid 12) := box22006_4_gram8_leftRows.map Grid.ofRows
private theorem box22006_4_gram8_left_eq : splitChild? row22006Orientation.signs box22006_4_gram8_run0 0 0 7 11 (-89930292986378) false = box22006_4_gram8_left := by decide +kernel

private def box22006_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram8_run0 0 0 7 11 (-89930292986378) true).map Grid.toRows)
private def box22006_4_gram8_right : Option (Grid 12) := box22006_4_gram8_rightRows.map Grid.ofRows
private theorem box22006_4_gram8_right_eq : splitChild? row22006Orientation.signs box22006_4_gram8_run0 0 0 7 11 (-89930292986378) true = box22006_4_gram8_right := by decide +kernel

private def box22006_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram8_left.bind (run row22006Orientation.signs 32 0x8432824142318421432184602130321084bab4a784a721a4825343a27462a1324231b46021303210a3b8b396b096b08621a4b08343a2a342a1322130321063b9a3b8b396b38621a4b0426310b296a18661848064924084a7618594a263b9a8b7a6b765b7b4a7b397b09792b6b276))).map Grid.toRows)
private def box22006_4_gram9_run0 : Option (Grid 12) := box22006_4_gram9_run0Rows.map Grid.ofRows
private theorem box22006_4_gram9_run0_eq : (box22006_4_gram8_left.bind (run row22006Orientation.signs 32 0x8432824142318421432184602130321084bab4a784a721a4825343a27462a1324231b46021303210a3b8b396b096b08621a4b08343a2a342a1322130321063b9a3b8b396b38621a4b0426310b296a18661848064924084a7618594a263b9a8b7a6b765b7b4a7b397b09792b6b276)) = box22006_4_gram9_run0 := by decide +kernel

private def box22006_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram9_run0.bind (run row22006Orientation.signs 23 0x8432824142318421432184602130321084bab4a784a721a4825343a27462a1324231b46021303210a3b8b396b096))).map Grid.toRows)
private def box22006_4_gram9_run32 : Option (Grid 12) := box22006_4_gram9_run32Rows.map Grid.ofRows
private theorem box22006_4_gram9_run32_eq : (box22006_4_gram9_run0.bind (run row22006Orientation.signs 23 0x8432824142318421432184602130321084bab4a784a721a4825343a27462a1324231b46021303210a3b8b396b096)) = box22006_4_gram9_run32 := by decide +kernel

private theorem box22006_4_gram9_run : box22006_4_gram8_left.bind (run row22006Orientation.signs 55 0x8432824142318421432184602130321084bab4a784a721a4825343a27462a1324231b46021303210a3b8b396b096b08621a4b08343a2a342a1322130321063b9a3b8b396b38621a4b0426310b296a18661848064924084a7618594a263b9a8b7a6b765b7b4a7b397b09792b6b276) = box22006_4_gram9_run32 :=
  run_from_eq row22006Orientation.signs 32 23 0x8432824142318421432184602130321084bab4a784a721a4825343a27462a1324231b46021303210a3b8b396b096b08621a4b08343a2a342a1322130321063b9a3b8b396b38621a4b0426310b296a18661848064924084a7618594a263b9a8b7a6b765b7b4a7b397b09792b6b276 box22006_4_gram9_run0_eq (box22006_4_gram9_run32_eq)

def box22006_4_gram9 : Tree 12 := .close 55 0x8432824142318421432184602130321084bab4a784a721a4825343a27462a1324231b46021303210a3b8b396b096b08621a4b08343a2a342a1322130321063b9a3b8b396b38621a4b0426310b296a18661848064924084a7618594a263b9a8b7a6b765b7b4a7b397b09792b6b276
private theorem box22006_4_gram9_checked : box22006_4_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box22006_4_gram9_run (by decide +kernel)

private def box22006_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram8_right.bind (run row22006Orientation.signs 2 0x98a7a8b7))).map Grid.toRows)
private def box22006_4_gram10_run0 : Option (Grid 12) := box22006_4_gram10_run0Rows.map Grid.ofRows
private theorem box22006_4_gram10_run0_eq : (box22006_4_gram8_right.bind (run row22006Orientation.signs 2 0x98a7a8b7)) = box22006_4_gram10_run0 := by decide +kernel

private theorem box22006_4_gram10_run : box22006_4_gram8_right.bind (run row22006Orientation.signs 2 0x98a7a8b7) = box22006_4_gram10_run0 :=
  box22006_4_gram10_run0_eq

private def box22006_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram10_run0 0 0 6 11 (79986410702575) false).map Grid.toRows)
private def box22006_4_gram10_left : Option (Grid 12) := box22006_4_gram10_leftRows.map Grid.ofRows
private theorem box22006_4_gram10_left_eq : splitChild? row22006Orientation.signs box22006_4_gram10_run0 0 0 6 11 (79986410702575) false = box22006_4_gram10_left := by decide +kernel

private def box22006_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_4_gram10_run0 0 0 6 11 (79986410702575) true).map Grid.toRows)
private def box22006_4_gram10_right : Option (Grid 12) := box22006_4_gram10_rightRows.map Grid.ofRows
private theorem box22006_4_gram10_right_eq : splitChild? row22006Orientation.signs box22006_4_gram10_run0 0 0 6 11 (79986410702575) true = box22006_4_gram10_right := by decide +kernel

private def box22006_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram10_left.bind (run row22006Orientation.signs 32 0x862182402130321084ba2186b47642766184b4608460824084ba74ba86a7b4a774b6b0969083b460a6b798b6b096b065806465b2b0528460a6b886b782b7b276))).map Grid.toRows)
private def box22006_4_gram11_run0 : Option (Grid 12) := box22006_4_gram11_run0Rows.map Grid.ofRows
private theorem box22006_4_gram11_run0_eq : (box22006_4_gram10_left.bind (run row22006Orientation.signs 32 0x862182402130321084ba2186b47642766184b4608460824084ba74ba86a7b4a774b6b0969083b460a6b798b6b096b065806465b2b0528460a6b886b782b7b276)) = box22006_4_gram11_run0 := by decide +kernel

private theorem box22006_4_gram11_run : box22006_4_gram10_left.bind (run row22006Orientation.signs 32 0x862182402130321084ba2186b47642766184b4608460824084ba74ba86a7b4a774b6b0969083b460a6b798b6b096b065806465b2b0528460a6b886b782b7b276) = box22006_4_gram11_run0 :=
  box22006_4_gram11_run0_eq

def box22006_4_gram11 : Tree 12 := .close 32 0x862182402130321084ba2186b47642766184b4608460824084ba74ba86a7b4a774b6b0969083b460a6b798b6b096b065806465b2b0528460a6b886b782b7b276
private theorem box22006_4_gram11_checked : box22006_4_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box22006_4_gram11_run (by decide +kernel)

private def box22006_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram10_right.bind (run row22006Orientation.signs 23 0x31606130631063b9b3866184631084bab4a774b6b496618494a284609240613063b984a784b674b692b6b386b276))).map Grid.toRows)
private def box22006_4_gram12_run0 : Option (Grid 12) := box22006_4_gram12_run0Rows.map Grid.ofRows
private theorem box22006_4_gram12_run0_eq : (box22006_4_gram10_right.bind (run row22006Orientation.signs 23 0x31606130631063b9b3866184631084bab4a774b6b496618494a284609240613063b984a784b674b692b6b386b276)) = box22006_4_gram12_run0 := by decide +kernel

private theorem box22006_4_gram12_run : box22006_4_gram10_right.bind (run row22006Orientation.signs 23 0x31606130631063b9b3866184631084bab4a774b6b496618494a284609240613063b984a784b674b692b6b386b276) = box22006_4_gram12_run0 :=
  box22006_4_gram12_run0_eq

def box22006_4_gram12 : Tree 12 := .close 23 0x31606130631063b9b3866184631084bab4a774b6b496618494a284609240613063b984a784b674b692b6b386b276
private theorem box22006_4_gram12_checked : box22006_4_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box22006_4_gram12_run (by decide +kernel)

def box22006_4_gram10 : Tree 12 := .split 2 0x98a7a8b7 6 11 (79986410702575) box22006_4_gram11 box22006_4_gram12
private theorem box22006_4_gram10_checked : box22006_4_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box22006_4_gram10_run box22006_4_gram10_left_eq box22006_4_gram10_right_eq box22006_4_gram11_checked box22006_4_gram12_checked

def box22006_4_gram8 : Tree 12 := .split 1 0x84b6 7 11 (-89930292986378) box22006_4_gram9 box22006_4_gram10
private theorem box22006_4_gram8_checked : box22006_4_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_4_gram8_run box22006_4_gram8_left_eq box22006_4_gram8_right_eq box22006_4_gram9_checked box22006_4_gram10_checked

def box22006_4_gram4 : Tree 12 := .split 0 0x0 6 11 (60012309830376) box22006_4_gram5 box22006_4_gram8
private theorem box22006_4_gram4_checked : box22006_4_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box22006_4_gram4_run box22006_4_gram4_left_eq box22006_4_gram4_right_eq box22006_4_gram5_checked box22006_4_gram8_checked

private def box22006_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram3_right.bind (run row22006Orientation.signs 32 0x843282414231842143212130321084bab4a7b49721a4825343a27462a1324231946021303210a3b8b7a8b398a8b798b721a4908343a2a132423121303210a3b8b7a8b398a8b798b721a443a2a132a3b8b7a8b398a8b798b7b375b7a8a8b798a7b7a8a8b7))).map Grid.toRows)
private def box22006_4_gram13_run0 : Option (Grid 12) := box22006_4_gram13_run0Rows.map Grid.ofRows
private theorem box22006_4_gram13_run0_eq : (box22006_4_gram3_right.bind (run row22006Orientation.signs 32 0x843282414231842143212130321084bab4a7b49721a4825343a27462a1324231946021303210a3b8b7a8b398a8b798b721a4908343a2a132423121303210a3b8b7a8b398a8b798b721a443a2a132a3b8b7a8b398a8b798b7b375b7a8a8b798a7b7a8a8b7)) = box22006_4_gram13_run0 := by decide +kernel

private def box22006_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram13_run0.bind (run row22006Orientation.signs 18 0x843282414231842143212130321084bab4a7b49721a4825343a27462a132423194602130))).map Grid.toRows)
private def box22006_4_gram13_run32 : Option (Grid 12) := box22006_4_gram13_run32Rows.map Grid.ofRows
private theorem box22006_4_gram13_run32_eq : (box22006_4_gram13_run0.bind (run row22006Orientation.signs 18 0x843282414231842143212130321084bab4a7b49721a4825343a27462a132423194602130)) = box22006_4_gram13_run32 := by decide +kernel

private theorem box22006_4_gram13_run : box22006_4_gram3_right.bind (run row22006Orientation.signs 50 0x843282414231842143212130321084bab4a7b49721a4825343a27462a1324231946021303210a3b8b7a8b398a8b798b721a4908343a2a132423121303210a3b8b7a8b398a8b798b721a443a2a132a3b8b7a8b398a8b798b7b375b7a8a8b798a7b7a8a8b7) = box22006_4_gram13_run32 :=
  run_from_eq row22006Orientation.signs 32 18 0x843282414231842143212130321084bab4a7b49721a4825343a27462a1324231946021303210a3b8b7a8b398a8b798b721a4908343a2a132423121303210a3b8b7a8b398a8b798b721a443a2a132a3b8b7a8b398a8b798b7b375b7a8a8b798a7b7a8a8b7 box22006_4_gram13_run0_eq (box22006_4_gram13_run32_eq)

def box22006_4_gram13 : Tree 12 := .close 50 0x843282414231842143212130321084bab4a7b49721a4825343a27462a1324231946021303210a3b8b7a8b398a8b798b721a4908343a2a132423121303210a3b8b7a8b398a8b798b721a443a2a132a3b8b7a8b398a8b798b7b375b7a8a8b798a7b7a8a8b7
private theorem box22006_4_gram13_checked : box22006_4_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box22006_4_gram13_run (by decide +kernel)

def box22006_4_gram3 : Tree 12 := .split 0 0x0 7 11 (-66641564686245) box22006_4_gram4 box22006_4_gram13
private theorem box22006_4_gram3_checked : box22006_4_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box22006_4_gram3_run box22006_4_gram3_left_eq box22006_4_gram3_right_eq box22006_4_gram4_checked box22006_4_gram13_checked

private def box22006_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_4_gram2_right.bind (run row22006Orientation.signs 16 0x81baa1b8a8b7b186b765a1648164a632653265318460613063b9a3b884b6b386))).map Grid.toRows)
private def box22006_4_gram14_run0 : Option (Grid 12) := box22006_4_gram14_run0Rows.map Grid.ofRows
private theorem box22006_4_gram14_run0_eq : (box22006_4_gram2_right.bind (run row22006Orientation.signs 16 0x81baa1b8a8b7b186b765a1648164a632653265318460613063b9a3b884b6b386)) = box22006_4_gram14_run0 := by decide +kernel

private theorem box22006_4_gram14_run : box22006_4_gram2_right.bind (run row22006Orientation.signs 16 0x81baa1b8a8b7b186b765a1648164a632653265318460613063b9a3b884b6b386) = box22006_4_gram14_run0 :=
  box22006_4_gram14_run0_eq

def box22006_4_gram14 : Tree 12 := .close 16 0x81baa1b8a8b7b186b765a1648164a632653265318460613063b9a3b884b6b386
private theorem box22006_4_gram14_checked : box22006_4_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box22006_4_gram14_run (by decide +kernel)

def box22006_4_gram2 : Tree 12 := .split 21 0x637250212130321021532130321084a72130742032107064215374203210a8b770642153213074203210 6 11 (99960511574775) box22006_4_gram3 box22006_4_gram14
private theorem box22006_4_gram2_checked : box22006_4_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_4_gram2_run box22006_4_gram2_left_eq box22006_4_gram2_right_eq box22006_4_gram3_checked box22006_4_gram14_checked

def box22006_4_gram0 : Tree 12 := .split 20 0x70642153805150212130742032107064215321303210a39773856185a642b6817490946021303210 7 11 (-113219021286511) box22006_4_gram1 box22006_4_gram2
private theorem box22006_4_gram0_checked : box22006_4_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_4_start = true :=
  Tree.checkToFrom_split_eq box22006_4_gram0_run box22006_4_gram0_left_eq box22006_4_gram0_right_eq box22006_4_gram1_checked box22006_4_gram2_checked

def box22006_4 : CoherenceTree 12 := .box box22006_4_gram0

theorem box22006_4_checked : box22006_4.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22006_4_gram0)
    box22006_4_start_eq box22006_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
