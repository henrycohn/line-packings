module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram418_left.bind (run row17503Orientation.signs 8 0x82a5a28591a4a98082a5a285904182a591a4408184a5))).map Grid.toRows)
private def box17503_6_gram419_run0 : Option (Grid 11) := box17503_6_gram419_run0Rows.map Grid.ofRows
private theorem box17503_6_gram419_run0_eq : (box17503_6_gram418_left.bind (run row17503Orientation.signs 8 0x82a5a28591a4a98082a5a285904182a591a4408184a5)) = box17503_6_gram419_run0 := by decide +kernel

private def box17503_6_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram419_run0.bind (run row17503Orientation.signs 3 0x82a5a28591a4))).map Grid.toRows)
private def box17503_6_gram419_run8 : Option (Grid 11) := box17503_6_gram419_run8Rows.map Grid.ofRows
private theorem box17503_6_gram419_run8_eq : (box17503_6_gram419_run0.bind (run row17503Orientation.signs 3 0x82a5a28591a4)) = box17503_6_gram419_run8 := by decide +kernel

private theorem box17503_6_gram419_run : box17503_6_gram418_left.bind (run row17503Orientation.signs 11 0x82a5a28591a4a98082a5a285904182a591a4408184a5) = box17503_6_gram419_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a5a28591a4a98082a5a285904182a591a4408184a5 box17503_6_gram419_run0_eq (box17503_6_gram419_run8_eq)

private def box17503_6_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram419_run8 0 0 1 8 (49364742922310) false).map Grid.toRows)
private def box17503_6_gram419_left : Option (Grid 11) := box17503_6_gram419_leftRows.map Grid.ofRows
private theorem box17503_6_gram419_left_eq : splitChild? row17503Orientation.signs box17503_6_gram419_run8 0 0 1 8 (49364742922310) false = box17503_6_gram419_left := by decide +kernel

private def box17503_6_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram419_run8 0 0 1 8 (49364742922310) true).map Grid.toRows)
private def box17503_6_gram419_right : Option (Grid 11) := box17503_6_gram419_rightRows.map Grid.ofRows
private theorem box17503_6_gram419_right_eq : splitChild? row17503Orientation.signs box17503_6_gram419_run8 0 0 1 8 (49364742922310) true = box17503_6_gram419_right := by decide +kernel

private def box17503_6_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram419_left.bind (run row17503Orientation.signs 8 0x4031a980431090814031431091a4a98061203210438170814081904187312180))).map Grid.toRows)
private def box17503_6_gram420_run0 : Option (Grid 11) := box17503_6_gram420_run0Rows.map Grid.ofRows
private theorem box17503_6_gram420_run0_eq : (box17503_6_gram419_left.bind (run row17503Orientation.signs 8 0x4031a980431090814031431091a4a98061203210438170814081904187312180)) = box17503_6_gram420_run0 := by decide +kernel

private def box17503_6_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram420_run0.bind (run row17503Orientation.signs 8 0x4031a980431090814031431091a4a980))).map Grid.toRows)
private def box17503_6_gram420_run8 : Option (Grid 11) := box17503_6_gram420_run8Rows.map Grid.ofRows
private theorem box17503_6_gram420_run8_eq : (box17503_6_gram420_run0.bind (run row17503Orientation.signs 8 0x4031a980431090814031431091a4a980)) = box17503_6_gram420_run8 := by decide +kernel

private theorem box17503_6_gram420_run : box17503_6_gram419_left.bind (run row17503Orientation.signs 16 0x4031a980431090814031431091a4a98061203210438170814081904187312180) = box17503_6_gram420_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4031a980431090814031431091a4a98061203210438170814081904187312180 box17503_6_gram420_run0_eq (box17503_6_gram420_run8_eq)

private def box17503_6_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram420_run8 0 0 1 10 (171787356780042) false).map Grid.toRows)
private def box17503_6_gram420_left : Option (Grid 11) := box17503_6_gram420_leftRows.map Grid.ofRows
private theorem box17503_6_gram420_left_eq : splitChild? row17503Orientation.signs box17503_6_gram420_run8 0 0 1 10 (171787356780042) false = box17503_6_gram420_left := by decide +kernel

private def box17503_6_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram420_run8 0 0 1 10 (171787356780042) true).map Grid.toRows)
private def box17503_6_gram420_right : Option (Grid 11) := box17503_6_gram420_rightRows.map Grid.ofRows
private theorem box17503_6_gram420_right_eq : splitChild? row17503Orientation.signs box17503_6_gram420_run8 0 0 1 10 (171787356780042) true = box17503_6_gram420_right := by decide +kernel

private def box17503_6_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram420_left.bind (run row17503Orientation.signs 7 0x908191a4431092a1a07140314310))).map Grid.toRows)
private def box17503_6_gram421_run0 : Option (Grid 11) := box17503_6_gram421_run0Rows.map Grid.ofRows
private theorem box17503_6_gram421_run0_eq : (box17503_6_gram420_left.bind (run row17503Orientation.signs 7 0x908191a4431092a1a07140314310)) = box17503_6_gram421_run0 := by decide +kernel

private theorem box17503_6_gram421_run : box17503_6_gram420_left.bind (run row17503Orientation.signs 7 0x908191a4431092a1a07140314310) = box17503_6_gram421_run0 :=
  box17503_6_gram421_run0_eq

private def box17503_6_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram421_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram421_left : Option (Grid 11) := box17503_6_gram421_leftRows.map Grid.ofRows
private theorem box17503_6_gram421_left_eq : splitChild? row17503Orientation.signs box17503_6_gram421_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram421_left := by decide +kernel

private def box17503_6_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram421_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram421_right : Option (Grid 11) := box17503_6_gram421_rightRows.map Grid.ofRows
private theorem box17503_6_gram421_right_eq : splitChild? row17503Orientation.signs box17503_6_gram421_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram421_right := by decide +kernel

private def box17503_6_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram421_left.bind (run row17503Orientation.signs 8 0x429664829281824042966480428064a940818671927184a0a9806194978142819081408184a0421091a4408184a0a980))).map Grid.toRows)
private def box17503_6_gram422_run0 : Option (Grid 11) := box17503_6_gram422_run0Rows.map Grid.ofRows
private theorem box17503_6_gram422_run0_eq : (box17503_6_gram421_left.bind (run row17503Orientation.signs 8 0x429664829281824042966480428064a940818671927184a0a9806194978142819081408184a0421091a4408184a0a980)) = box17503_6_gram422_run0 := by decide +kernel

private def box17503_6_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram422_run0.bind (run row17503Orientation.signs 8 0x429664829281824042966480428064a940818671927184a0a980619497814281))).map Grid.toRows)
private def box17503_6_gram422_run8 : Option (Grid 11) := box17503_6_gram422_run8Rows.map Grid.ofRows
private theorem box17503_6_gram422_run8_eq : (box17503_6_gram422_run0.bind (run row17503Orientation.signs 8 0x429664829281824042966480428064a940818671927184a0a980619497814281)) = box17503_6_gram422_run8 := by decide +kernel

private def box17503_6_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram422_run8.bind (run row17503Orientation.signs 8 0x429664829281824042966480428064a9))).map Grid.toRows)
private def box17503_6_gram422_run16 : Option (Grid 11) := box17503_6_gram422_run16Rows.map Grid.ofRows
private theorem box17503_6_gram422_run16_eq : (box17503_6_gram422_run8.bind (run row17503Orientation.signs 8 0x429664829281824042966480428064a9)) = box17503_6_gram422_run16 := by decide +kernel

private theorem box17503_6_gram422_run : box17503_6_gram421_left.bind (run row17503Orientation.signs 24 0x429664829281824042966480428064a940818671927184a0a9806194978142819081408184a0421091a4408184a0a980) = box17503_6_gram422_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x429664829281824042966480428064a940818671927184a0a9806194978142819081408184a0421091a4408184a0a980 box17503_6_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x429664829281824042966480428064a940818671927184a0a980619497814281 box17503_6_gram422_run8_eq (box17503_6_gram422_run16_eq))

def box17503_6_gram422 : Tree 11 := .close 24 0x429664829281824042966480428064a940818671927184a0a9806194978142819081408184a0421091a4408184a0a980
private theorem box17503_6_gram422_checked : box17503_6_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram421_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram422_run (by decide +kernel)

private def box17503_6_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram421_right.bind (run row17503Orientation.signs 4 0x82a5619491a4a980))).map Grid.toRows)
private def box17503_6_gram423_run0 : Option (Grid 11) := box17503_6_gram423_run0Rows.map Grid.ofRows
private theorem box17503_6_gram423_run0_eq : (box17503_6_gram421_right.bind (run row17503Orientation.signs 4 0x82a5619491a4a980)) = box17503_6_gram423_run0 := by decide +kernel

private theorem box17503_6_gram423_run : box17503_6_gram421_right.bind (run row17503Orientation.signs 4 0x82a5619491a4a980) = box17503_6_gram423_run0 :=
  box17503_6_gram423_run0_eq

private def box17503_6_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram423_run0 0 0 1 8 (24721068510642) false).map Grid.toRows)
private def box17503_6_gram423_left : Option (Grid 11) := box17503_6_gram423_leftRows.map Grid.ofRows
private theorem box17503_6_gram423_left_eq : splitChild? row17503Orientation.signs box17503_6_gram423_run0 0 0 1 8 (24721068510642) false = box17503_6_gram423_left := by decide +kernel

private def box17503_6_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram423_run0 0 0 1 8 (24721068510642) true).map Grid.toRows)
private def box17503_6_gram423_right : Option (Grid 11) := box17503_6_gram423_rightRows.map Grid.ofRows
private theorem box17503_6_gram423_right_eq : splitChild? row17503Orientation.signs box17503_6_gram423_run0 0 0 1 8 (24721068510642) true = box17503_6_gram423_right := by decide +kernel

private def box17503_6_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram423_left.bind (run row17503Orientation.signs 8 0x80628642604242814081824184312180431042104296608464819281408186718041873184312180))).map Grid.toRows)
private def box17503_6_gram424_run0 : Option (Grid 11) := box17503_6_gram424_run0Rows.map Grid.ofRows
private theorem box17503_6_gram424_run0_eq : (box17503_6_gram423_left.bind (run row17503Orientation.signs 8 0x80628642604242814081824184312180431042104296608464819281408186718041873184312180)) = box17503_6_gram424_run0 := by decide +kernel

private def box17503_6_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram424_run0.bind (run row17503Orientation.signs 8 0x806286426042428140818241843121804310421042966084))).map Grid.toRows)
private def box17503_6_gram424_run8 : Option (Grid 11) := box17503_6_gram424_run8Rows.map Grid.ofRows
private theorem box17503_6_gram424_run8_eq : (box17503_6_gram424_run0.bind (run row17503Orientation.signs 8 0x806286426042428140818241843121804310421042966084)) = box17503_6_gram424_run8 := by decide +kernel

private def box17503_6_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram424_run8.bind (run row17503Orientation.signs 4 0x8062864260424281))).map Grid.toRows)
private def box17503_6_gram424_run16 : Option (Grid 11) := box17503_6_gram424_run16Rows.map Grid.ofRows
private theorem box17503_6_gram424_run16_eq : (box17503_6_gram424_run8.bind (run row17503Orientation.signs 4 0x8062864260424281)) = box17503_6_gram424_run16 := by decide +kernel

private theorem box17503_6_gram424_run : box17503_6_gram423_left.bind (run row17503Orientation.signs 20 0x80628642604242814081824184312180431042104296608464819281408186718041873184312180) = box17503_6_gram424_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80628642604242814081824184312180431042104296608464819281408186718041873184312180 box17503_6_gram424_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x806286426042428140818241843121804310421042966084 box17503_6_gram424_run8_eq (box17503_6_gram424_run16_eq))

def box17503_6_gram424 : Tree 11 := .close 20 0x80628642604242814081824184312180431042104296608464819281408186718041873184312180
private theorem box17503_6_gram424_checked : box17503_6_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram423_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram424_run (by decide +kernel)

private def box17503_6_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram423_right.bind (run row17503Orientation.signs 8 0x84204296648064209281428140818671843143104210408180312180))).map Grid.toRows)
private def box17503_6_gram425_run0 : Option (Grid 11) := box17503_6_gram425_run0Rows.map Grid.ofRows
private theorem box17503_6_gram425_run0_eq : (box17503_6_gram423_right.bind (run row17503Orientation.signs 8 0x84204296648064209281428140818671843143104210408180312180)) = box17503_6_gram425_run0 := by decide +kernel

private def box17503_6_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram425_run0.bind (run row17503Orientation.signs 6 0x842042966480642092814281))).map Grid.toRows)
private def box17503_6_gram425_run8 : Option (Grid 11) := box17503_6_gram425_run8Rows.map Grid.ofRows
private theorem box17503_6_gram425_run8_eq : (box17503_6_gram425_run0.bind (run row17503Orientation.signs 6 0x842042966480642092814281)) = box17503_6_gram425_run8 := by decide +kernel

private theorem box17503_6_gram425_run : box17503_6_gram423_right.bind (run row17503Orientation.signs 14 0x84204296648064209281428140818671843143104210408180312180) = box17503_6_gram425_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x84204296648064209281428140818671843143104210408180312180 box17503_6_gram425_run0_eq (box17503_6_gram425_run8_eq)

def box17503_6_gram425 : Tree 11 := .close 14 0x84204296648064209281428140818671843143104210408180312180
private theorem box17503_6_gram425_checked : box17503_6_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram423_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram425_run (by decide +kernel)

def box17503_6_gram423 : Tree 11 := .split 4 0x82a5619491a4a980 1 8 (24721068510642) box17503_6_gram424 box17503_6_gram425
private theorem box17503_6_gram423_checked : box17503_6_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram421_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram423_run box17503_6_gram423_left_eq box17503_6_gram423_right_eq box17503_6_gram424_checked box17503_6_gram425_checked

def box17503_6_gram421 : Tree 11 := .split 7 0x908191a4431092a1a07140314310 8 10 (-171787356780043) box17503_6_gram422 box17503_6_gram423
private theorem box17503_6_gram421_checked : box17503_6_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram420_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram421_run box17503_6_gram421_left_eq box17503_6_gram421_right_eq box17503_6_gram422_checked box17503_6_gram423_checked

private def box17503_6_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram420_right.bind (run row17503Orientation.signs 8 0x6194908153a8a38591a48431a9804310a071a341a041))).map Grid.toRows)
private def box17503_6_gram426_run0 : Option (Grid 11) := box17503_6_gram426_run0Rows.map Grid.ofRows
private theorem box17503_6_gram426_run0_eq : (box17503_6_gram420_right.bind (run row17503Orientation.signs 8 0x6194908153a8a38591a48431a9804310a071a341a041)) = box17503_6_gram426_run0 := by decide +kernel

private def box17503_6_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram426_run0.bind (run row17503Orientation.signs 3 0x6194908153a8))).map Grid.toRows)
private def box17503_6_gram426_run8 : Option (Grid 11) := box17503_6_gram426_run8Rows.map Grid.ofRows
private theorem box17503_6_gram426_run8_eq : (box17503_6_gram426_run0.bind (run row17503Orientation.signs 3 0x6194908153a8)) = box17503_6_gram426_run8 := by decide +kernel

private theorem box17503_6_gram426_run : box17503_6_gram420_right.bind (run row17503Orientation.signs 11 0x6194908153a8a38591a48431a9804310a071a341a041) = box17503_6_gram426_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x6194908153a8a38591a48431a9804310a071a341a041 box17503_6_gram426_run0_eq (box17503_6_gram426_run8_eq)

private def box17503_6_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram426_run8 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram426_left : Option (Grid 11) := box17503_6_gram426_leftRows.map Grid.ofRows
private theorem box17503_6_gram426_left_eq : splitChild? row17503Orientation.signs box17503_6_gram426_run8 0 0 8 10 (-171787356780043) false = box17503_6_gram426_left := by decide +kernel

private def box17503_6_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram426_run8 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram426_right : Option (Grid 11) := box17503_6_gram426_rightRows.map Grid.ofRows
private theorem box17503_6_gram426_right_eq : splitChild? row17503Orientation.signs box17503_6_gram426_run8 0 0 8 10 (-171787356780043) true = box17503_6_gram426_right := by decide +kernel

private def box17503_6_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram426_left.bind (run row17503Orientation.signs 8 0x846286714280824084206420429682a56194608487a3a253428140819271a34184a064804310421084a964a953a891a8a38591a497814081867184a0a980))).map Grid.toRows)
private def box17503_6_gram427_run0 : Option (Grid 11) := box17503_6_gram427_run0Rows.map Grid.ofRows
private theorem box17503_6_gram427_run0_eq : (box17503_6_gram426_left.bind (run row17503Orientation.signs 8 0x846286714280824084206420429682a56194608487a3a253428140819271a34184a064804310421084a964a953a891a8a38591a497814081867184a0a980)) = box17503_6_gram427_run0 := by decide +kernel

private def box17503_6_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram427_run0.bind (run row17503Orientation.signs 8 0x846286714280824084206420429682a56194608487a3a253428140819271a34184a064804310421084a964a953a8))).map Grid.toRows)
private def box17503_6_gram427_run8 : Option (Grid 11) := box17503_6_gram427_run8Rows.map Grid.ofRows
private theorem box17503_6_gram427_run8_eq : (box17503_6_gram427_run0.bind (run row17503Orientation.signs 8 0x846286714280824084206420429682a56194608487a3a253428140819271a34184a064804310421084a964a953a8)) = box17503_6_gram427_run8 := by decide +kernel

private def box17503_6_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram427_run8.bind (run row17503Orientation.signs 8 0x846286714280824084206420429682a56194608487a3a253428140819271))).map Grid.toRows)
private def box17503_6_gram427_run16 : Option (Grid 11) := box17503_6_gram427_run16Rows.map Grid.ofRows
private theorem box17503_6_gram427_run16_eq : (box17503_6_gram427_run8.bind (run row17503Orientation.signs 8 0x846286714280824084206420429682a56194608487a3a253428140819271)) = box17503_6_gram427_run16 := by decide +kernel

private def box17503_6_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram427_run16.bind (run row17503Orientation.signs 7 0x8462867142808240842064204296))).map Grid.toRows)
private def box17503_6_gram427_run24 : Option (Grid 11) := box17503_6_gram427_run24Rows.map Grid.ofRows
private theorem box17503_6_gram427_run24_eq : (box17503_6_gram427_run16.bind (run row17503Orientation.signs 7 0x8462867142808240842064204296)) = box17503_6_gram427_run24 := by decide +kernel

private theorem box17503_6_gram427_run : box17503_6_gram426_left.bind (run row17503Orientation.signs 31 0x846286714280824084206420429682a56194608487a3a253428140819271a34184a064804310421084a964a953a891a8a38591a497814081867184a0a980) = box17503_6_gram427_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x846286714280824084206420429682a56194608487a3a253428140819271a34184a064804310421084a964a953a891a8a38591a497814081867184a0a980 box17503_6_gram427_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x846286714280824084206420429682a56194608487a3a253428140819271a34184a064804310421084a964a953a8 box17503_6_gram427_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x846286714280824084206420429682a56194608487a3a253428140819271 box17503_6_gram427_run16_eq (box17503_6_gram427_run24_eq)))

def box17503_6_gram427 : Tree 11 := .close 31 0x846286714280824084206420429682a56194608487a3a253428140819271a34184a064804310421084a964a953a891a8a38591a497814081867184a0a980
private theorem box17503_6_gram427_checked : box17503_6_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram426_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram427_run (by decide +kernel)

private def box17503_6_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram426_right.bind (run row17503Orientation.signs 8 0x612042a142a0218053a882a5a38591a4a253a98053a8))).map Grid.toRows)
private def box17503_6_gram428_run0 : Option (Grid 11) := box17503_6_gram428_run0Rows.map Grid.ofRows
private theorem box17503_6_gram428_run0_eq : (box17503_6_gram426_right.bind (run row17503Orientation.signs 8 0x612042a142a0218053a882a5a38591a4a253a98053a8)) = box17503_6_gram428_run0 := by decide +kernel

private def box17503_6_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram428_run0.bind (run row17503Orientation.signs 3 0x612042a142a0))).map Grid.toRows)
private def box17503_6_gram428_run8 : Option (Grid 11) := box17503_6_gram428_run8Rows.map Grid.ofRows
private theorem box17503_6_gram428_run8_eq : (box17503_6_gram428_run0.bind (run row17503Orientation.signs 3 0x612042a142a0)) = box17503_6_gram428_run8 := by decide +kernel

private theorem box17503_6_gram428_run : box17503_6_gram426_right.bind (run row17503Orientation.signs 11 0x612042a142a0218053a882a5a38591a4a253a98053a8) = box17503_6_gram428_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x612042a142a0218053a882a5a38591a4a253a98053a8 box17503_6_gram428_run0_eq (box17503_6_gram428_run8_eq)

private def box17503_6_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram428_run8 0 0 1 8 (24721068510642) false).map Grid.toRows)
private def box17503_6_gram428_left : Option (Grid 11) := box17503_6_gram428_leftRows.map Grid.ofRows
private theorem box17503_6_gram428_left_eq : splitChild? row17503Orientation.signs box17503_6_gram428_run8 0 0 1 8 (24721068510642) false = box17503_6_gram428_left := by decide +kernel

private def box17503_6_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram428_run8 0 0 1 8 (24721068510642) true).map Grid.toRows)
private def box17503_6_gram428_right : Option (Grid 11) := box17503_6_gram428_rightRows.map Grid.ofRows
private theorem box17503_6_gram428_right_eq : splitChild? row17503Orientation.signs box17503_6_gram428_run8 0 0 1 8 (24721068510642) true = box17503_6_gram428_right := by decide +kernel

private def box17503_6_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram428_left.bind (run row17503Orientation.signs 8 0x8042428140818421428021808240429682a5a2536481a38192818671804187318431))).map Grid.toRows)
private def box17503_6_gram429_run0 : Option (Grid 11) := box17503_6_gram429_run0Rows.map Grid.ofRows
private theorem box17503_6_gram429_run0_eq : (box17503_6_gram428_left.bind (run row17503Orientation.signs 8 0x8042428140818421428021808240429682a5a2536481a38192818671804187318431)) = box17503_6_gram429_run0 := by decide +kernel

private def box17503_6_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram429_run0.bind (run row17503Orientation.signs 8 0x8042428140818421428021808240429682a5))).map Grid.toRows)
private def box17503_6_gram429_run8 : Option (Grid 11) := box17503_6_gram429_run8Rows.map Grid.ofRows
private theorem box17503_6_gram429_run8_eq : (box17503_6_gram429_run0.bind (run row17503Orientation.signs 8 0x8042428140818421428021808240429682a5)) = box17503_6_gram429_run8 := by decide +kernel

private def box17503_6_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram429_run8.bind (run row17503Orientation.signs 1 0x8042))).map Grid.toRows)
private def box17503_6_gram429_run16 : Option (Grid 11) := box17503_6_gram429_run16Rows.map Grid.ofRows
private theorem box17503_6_gram429_run16_eq : (box17503_6_gram429_run8.bind (run row17503Orientation.signs 1 0x8042)) = box17503_6_gram429_run16 := by decide +kernel

private theorem box17503_6_gram429_run : box17503_6_gram428_left.bind (run row17503Orientation.signs 17 0x8042428140818421428021808240429682a5a2536481a38192818671804187318431) = box17503_6_gram429_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8042428140818421428021808240429682a5a2536481a38192818671804187318431 box17503_6_gram429_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8042428140818421428021808240429682a5 box17503_6_gram429_run8_eq (box17503_6_gram429_run16_eq))

def box17503_6_gram429 : Tree 11 := .close 17 0x8042428140818421428021808240429682a5a2536481a38192818671804187318431
private theorem box17503_6_gram429_checked : box17503_6_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram428_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram429_run (by decide +kernel)

private def box17503_6_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram428_right.bind (run row17503Orientation.signs 8 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a980918021806420321053a87296a25390629281428190816081408186718031a3212180))).map Grid.toRows)
private def box17503_6_gram430_run0 : Option (Grid 11) := box17503_6_gram430_run0Rows.map Grid.ofRows
private theorem box17503_6_gram430_run0_eq : (box17503_6_gram428_right.bind (run row17503Orientation.signs 8 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a980918021806420321053a87296a25390629281428190816081408186718031a3212180)) = box17503_6_gram430_run0 := by decide +kernel

private def box17503_6_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram430_run0.bind (run row17503Orientation.signs 8 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a980918021806420321053a87296a25390629281))).map Grid.toRows)
private def box17503_6_gram430_run8 : Option (Grid 11) := box17503_6_gram430_run8Rows.map Grid.ofRows
private theorem box17503_6_gram430_run8_eq : (box17503_6_gram430_run0.bind (run row17503Orientation.signs 8 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a980918021806420321053a87296a25390629281)) = box17503_6_gram430_run8 := by decide +kernel

private def box17503_6_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram430_run8.bind (run row17503Orientation.signs 8 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a9809180))).map Grid.toRows)
private def box17503_6_gram430_run16 : Option (Grid 11) := box17503_6_gram430_run16Rows.map Grid.ofRows
private theorem box17503_6_gram430_run16_eq : (box17503_6_gram430_run8.bind (run row17503Orientation.signs 8 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a9809180)) = box17503_6_gram430_run16 := by decide +kernel

private def box17503_6_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram430_run16.bind (run row17503Orientation.signs 8 0x1083816280628291928186718271726121806120729682a591a46194608487a3a253))).map Grid.toRows)
private def box17503_6_gram430_run24 : Option (Grid 11) := box17503_6_gram430_run24Rows.map Grid.ofRows
private theorem box17503_6_gram430_run24_eq : (box17503_6_gram430_run16.bind (run row17503Orientation.signs 8 0x1083816280628291928186718271726121806120729682a591a46194608487a3a253)) = box17503_6_gram430_run24 := by decide +kernel

private def box17503_6_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram430_run24.bind (run row17503Orientation.signs 8 0x108381628062829192818671827172612180))).map Grid.toRows)
private def box17503_6_gram430_run32 : Option (Grid 11) := box17503_6_gram430_run32Rows.map Grid.ofRows
private theorem box17503_6_gram430_run32_eq : (box17503_6_gram430_run24.bind (run row17503Orientation.signs 8 0x108381628062829192818671827172612180)) = box17503_6_gram430_run32 := by decide +kernel

private def box17503_6_gram430_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram430_run32.bind (run row17503Orientation.signs 1 0x1083))).map Grid.toRows)
private def box17503_6_gram430_run40 : Option (Grid 11) := box17503_6_gram430_run40Rows.map Grid.ofRows
private theorem box17503_6_gram430_run40_eq : (box17503_6_gram430_run32.bind (run row17503Orientation.signs 1 0x1083)) = box17503_6_gram430_run40 := by decide +kernel

private theorem box17503_6_gram430_run : box17503_6_gram428_right.bind (run row17503Orientation.signs 41 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a980918021806420321053a87296a25390629281428190816081408186718031a3212180) = box17503_6_gram430_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a980918021806420321053a87296a25390629281428190816081408186718031a3212180 box17503_6_gram430_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a980918021806420321053a87296a25390629281 box17503_6_gram430_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a9809180 box17503_6_gram430_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x1083816280628291928186718271726121806120729682a591a46194608487a3a253 box17503_6_gram430_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x108381628062829192818671827172612180 box17503_6_gram430_run32_eq (box17503_6_gram430_run40_eq)))))

def box17503_6_gram430 : Tree 11 := .close 41 0x1083816280628291928186718271726121806120729682a591a46194608487a3a25391a2928140818271a3218490a980918021806420321053a87296a25390629281428190816081408186718031a3212180
private theorem box17503_6_gram430_checked : box17503_6_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram428_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram430_run (by decide +kernel)

def box17503_6_gram428 : Tree 11 := .split 11 0x612042a142a0218053a882a5a38591a4a253a98053a8 1 8 (24721068510642) box17503_6_gram429 box17503_6_gram430
private theorem box17503_6_gram428_checked : box17503_6_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram426_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram428_run box17503_6_gram428_left_eq box17503_6_gram428_right_eq box17503_6_gram429_checked box17503_6_gram430_checked

def box17503_6_gram426 : Tree 11 := .split 11 0x6194908153a8a38591a48431a9804310a071a341a041 8 10 (-171787356780043) box17503_6_gram427 box17503_6_gram428
private theorem box17503_6_gram426_checked : box17503_6_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram420_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram426_run box17503_6_gram426_left_eq box17503_6_gram426_right_eq box17503_6_gram427_checked box17503_6_gram428_checked

def box17503_6_gram420 : Tree 11 := .split 16 0x4031a980431090814031431091a4a98061203210438170814081904187312180 1 10 (171787356780042) box17503_6_gram421 box17503_6_gram426
private theorem box17503_6_gram420_checked : box17503_6_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram419_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram420_run box17503_6_gram420_left_eq box17503_6_gram420_right_eq box17503_6_gram421_checked box17503_6_gram426_checked

private def box17503_6_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram419_right.bind (run row17503Orientation.signs 3 0x321021808031))).map Grid.toRows)
private def box17503_6_gram431_run0 : Option (Grid 11) := box17503_6_gram431_run0Rows.map Grid.ofRows
private theorem box17503_6_gram431_run0_eq : (box17503_6_gram419_right.bind (run row17503Orientation.signs 3 0x321021808031)) = box17503_6_gram431_run0 := by decide +kernel

private theorem box17503_6_gram431_run : box17503_6_gram419_right.bind (run row17503Orientation.signs 3 0x321021808031) = box17503_6_gram431_run0 :=
  box17503_6_gram431_run0_eq

private def box17503_6_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram431_run0 0 0 1 10 (171787356780042) false).map Grid.toRows)
private def box17503_6_gram431_left : Option (Grid 11) := box17503_6_gram431_leftRows.map Grid.ofRows
private theorem box17503_6_gram431_left_eq : splitChild? row17503Orientation.signs box17503_6_gram431_run0 0 0 1 10 (171787356780042) false = box17503_6_gram431_left := by decide +kernel

private def box17503_6_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram431_run0 0 0 1 10 (171787356780042) true).map Grid.toRows)
private def box17503_6_gram431_right : Option (Grid 11) := box17503_6_gram431_rightRows.map Grid.ofRows
private theorem box17503_6_gram431_right_eq : splitChild? row17503Orientation.signs box17503_6_gram431_run0 0 0 1 10 (171787356780042) true = box17503_6_gram431_right := by decide +kernel

private def box17503_6_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram431_left.bind (run row17503Orientation.signs 4 0x90414210408184a1))).map Grid.toRows)
private def box17503_6_gram432_run0 : Option (Grid 11) := box17503_6_gram432_run0Rows.map Grid.ofRows
private theorem box17503_6_gram432_run0_eq : (box17503_6_gram431_left.bind (run row17503Orientation.signs 4 0x90414210408184a1)) = box17503_6_gram432_run0 := by decide +kernel

private theorem box17503_6_gram432_run : box17503_6_gram431_left.bind (run row17503Orientation.signs 4 0x90414210408184a1) = box17503_6_gram432_run0 :=
  box17503_6_gram432_run0_eq

private def box17503_6_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram432_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram432_left : Option (Grid 11) := box17503_6_gram432_leftRows.map Grid.ofRows
private theorem box17503_6_gram432_left_eq : splitChild? row17503Orientation.signs box17503_6_gram432_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram432_left := by decide +kernel

private def box17503_6_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram432_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram432_right : Option (Grid 11) := box17503_6_gram432_rightRows.map Grid.ofRows
private theorem box17503_6_gram432_right_eq : splitChild? row17503Orientation.signs box17503_6_gram432_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram432_right := by decide +kernel

private def box17503_6_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram432_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182404296619492a184a964a9a9804280a09842819081408191a891a487a184a1a981))).map Grid.toRows)
private def box17503_6_gram433_run0 : Option (Grid 11) := box17503_6_gram433_run0Rows.map Grid.ofRows
private theorem box17503_6_gram433_run0_eq : (box17503_6_gram432_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182404296619492a184a964a9a9804280a09842819081408191a891a487a184a1a981)) = box17503_6_gram433_run0 := by decide +kernel

private def box17503_6_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram433_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182404296619492a184a964a9a9804280a098))).map Grid.toRows)
private def box17503_6_gram433_run8 : Option (Grid 11) := box17503_6_gram433_run8Rows.map Grid.ofRows
private theorem box17503_6_gram433_run8_eq : (box17503_6_gram433_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182404296619492a184a964a9a9804280a098)) = box17503_6_gram433_run8 := by decide +kernel

private def box17503_6_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram433_run8.bind (run row17503Orientation.signs 7 0x8420429682a5a285648286718240))).map Grid.toRows)
private def box17503_6_gram433_run16 : Option (Grid 11) := box17503_6_gram433_run16Rows.map Grid.ofRows
private theorem box17503_6_gram433_run16_eq : (box17503_6_gram433_run8.bind (run row17503Orientation.signs 7 0x8420429682a5a285648286718240)) = box17503_6_gram433_run16 := by decide +kernel

private theorem box17503_6_gram433_run : box17503_6_gram432_left.bind (run row17503Orientation.signs 23 0x8420429682a5a2856482867182404296619492a184a964a9a9804280a09842819081408191a891a487a184a1a981) = box17503_6_gram433_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8420429682a5a2856482867182404296619492a184a964a9a9804280a09842819081408191a891a487a184a1a981 box17503_6_gram433_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8420429682a5a2856482867182404296619492a184a964a9a9804280a098 box17503_6_gram433_run8_eq (box17503_6_gram433_run16_eq))

def box17503_6_gram433 : Tree 11 := .close 23 0x8420429682a5a2856482867182404296619492a184a964a9a9804280a09842819081408191a891a487a184a1a981
private theorem box17503_6_gram433_checked : box17503_6_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram432_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram433_run (by decide +kernel)

private def box17503_6_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram432_right.bind (run row17503Orientation.signs 8 0x91a442a1a9804210321053a8a385a28590819041a321218053a891a882a5a28591a4a980))).map Grid.toRows)
private def box17503_6_gram434_run0 : Option (Grid 11) := box17503_6_gram434_run0Rows.map Grid.ofRows
private theorem box17503_6_gram434_run0_eq : (box17503_6_gram432_right.bind (run row17503Orientation.signs 8 0x91a442a1a9804210321053a8a385a28590819041a321218053a891a882a5a28591a4a980)) = box17503_6_gram434_run0 := by decide +kernel

private def box17503_6_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram434_run0.bind (run row17503Orientation.signs 8 0x91a442a1a9804210321053a8a385a28590819041))).map Grid.toRows)
private def box17503_6_gram434_run8 : Option (Grid 11) := box17503_6_gram434_run8Rows.map Grid.ofRows
private theorem box17503_6_gram434_run8_eq : (box17503_6_gram434_run0.bind (run row17503Orientation.signs 8 0x91a442a1a9804210321053a8a385a28590819041)) = box17503_6_gram434_run8 := by decide +kernel

private def box17503_6_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram434_run8.bind (run row17503Orientation.signs 2 0x91a442a1))).map Grid.toRows)
private def box17503_6_gram434_run16 : Option (Grid 11) := box17503_6_gram434_run16Rows.map Grid.ofRows
private theorem box17503_6_gram434_run16_eq : (box17503_6_gram434_run8.bind (run row17503Orientation.signs 2 0x91a442a1)) = box17503_6_gram434_run16 := by decide +kernel

private theorem box17503_6_gram434_run : box17503_6_gram432_right.bind (run row17503Orientation.signs 18 0x91a442a1a9804210321053a8a385a28590819041a321218053a891a882a5a28591a4a980) = box17503_6_gram434_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x91a442a1a9804210321053a8a385a28590819041a321218053a891a882a5a28591a4a980 box17503_6_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x91a442a1a9804210321053a8a385a28590819041 box17503_6_gram434_run8_eq (box17503_6_gram434_run16_eq))

private def box17503_6_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram434_run16 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram434_left : Option (Grid 11) := box17503_6_gram434_leftRows.map Grid.ofRows
private theorem box17503_6_gram434_left_eq : splitChild? row17503Orientation.signs box17503_6_gram434_run16 0 0 1 8 (74008417333978) false = box17503_6_gram434_left := by decide +kernel

private def box17503_6_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram434_run16 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram434_right : Option (Grid 11) := box17503_6_gram434_rightRows.map Grid.ofRows
private theorem box17503_6_gram434_right_eq : splitChild? row17503Orientation.signs box17503_6_gram434_run16 0 0 1 8 (74008417333978) true = box17503_6_gram434_right := by decide +kernel

private def box17503_6_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram434_left.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a2534081a041a321a98042802180321075a853a884a19381708140818031a3212180))).map Grid.toRows)
private def box17503_6_gram435_run0 : Option (Grid 11) := box17503_6_gram435_run0Rows.map Grid.ofRows
private theorem box17503_6_gram435_run0_eq : (box17503_6_gram434_left.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a2534081a041a321a98042802180321075a853a884a19381708140818031a3212180)) = box17503_6_gram435_run0 := by decide +kernel

private def box17503_6_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram435_run0.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a2534081a041a321a98042802180321075a8))).map Grid.toRows)
private def box17503_6_gram435_run8 : Option (Grid 11) := box17503_6_gram435_run8Rows.map Grid.ofRows
private theorem box17503_6_gram435_run8_eq : (box17503_6_gram435_run0.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a2534081a041a321a98042802180321075a8)) = box17503_6_gram435_run8 := by decide +kernel

private def box17503_6_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram435_run8.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a253))).map Grid.toRows)
private def box17503_6_gram435_run16 : Option (Grid 11) := box17503_6_gram435_run16Rows.map Grid.ofRows
private theorem box17503_6_gram435_run16_eq : (box17503_6_gram435_run8.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a253)) = box17503_6_gram435_run16 := by decide +kernel

private def box17503_6_gram435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram435_run16.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280))).map Grid.toRows)
private def box17503_6_gram435_run24 : Option (Grid 11) := box17503_6_gram435_run24Rows.map Grid.ofRows
private theorem box17503_6_gram435_run24_eq : (box17503_6_gram435_run16.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280)) = box17503_6_gram435_run24 := by decide +kernel

private def box17503_6_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram435_run24.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a4))).map Grid.toRows)
private def box17503_6_gram435_run32 : Option (Grid 11) := box17503_6_gram435_run32Rows.map Grid.ofRows
private theorem box17503_6_gram435_run32_eq : (box17503_6_gram435_run24.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a4)) = box17503_6_gram435_run32 := by decide +kernel

private def box17503_6_gram435_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram435_run32.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4))).map Grid.toRows)
private def box17503_6_gram435_run40 : Option (Grid 11) := box17503_6_gram435_run40Rows.map Grid.ofRows
private theorem box17503_6_gram435_run40_eq : (box17503_6_gram435_run32.bind (run row17503Orientation.signs 8 0x81628291928186718271726187212180824061207296429682a591a4)) = box17503_6_gram435_run40 := by decide +kernel

private def box17503_6_gram435_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram435_run40.bind (run row17503Orientation.signs 6 0x816282919281867182717261))).map Grid.toRows)
private def box17503_6_gram435_run48 : Option (Grid 11) := box17503_6_gram435_run48Rows.map Grid.ofRows
private theorem box17503_6_gram435_run48_eq : (box17503_6_gram435_run40.bind (run row17503Orientation.signs 6 0x816282919281867182717261)) = box17503_6_gram435_run48 := by decide +kernel

private theorem box17503_6_gram435_run : box17503_6_gram434_left.bind (run row17503Orientation.signs 54 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a2534081a041a321a98042802180321075a853a884a19381708140818031a3212180) = box17503_6_gram435_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a2534081a041a321a98042802180321075a853a884a19381708140818031a3212180 box17503_6_gram435_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a2534081a041a321a98042802180321075a8 box17503_6_gram435_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a253 box17503_6_gram435_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280 box17503_6_gram435_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a4 box17503_6_gram435_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x81628291928186718271726187212180824061207296429682a591a4 box17503_6_gram435_run40_eq (box17503_6_gram435_run48_eq))))))

def box17503_6_gram435 : Tree 11 := .close 54 0x81628291928186718271726187212180824061207296429682a591a4619491a292a1a98091802180642091a48254a253905254a19281a041a3214280218053a850a8825495a351835073a2534081a041a321a98042802180321075a853a884a19381708140818031a3212180
private theorem box17503_6_gram435_checked : box17503_6_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram434_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram435_run (by decide +kernel)

private def box17503_6_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram434_right.bind (run row17503Orientation.signs 8 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a243818231a321a9804280218090a8a09882a5a28584a19381a0819081408182318031))).map Grid.toRows)
private def box17503_6_gram436_run0 : Option (Grid 11) := box17503_6_gram436_run0Rows.map Grid.ofRows
private theorem box17503_6_gram436_run0_eq : (box17503_6_gram434_right.bind (run row17503Orientation.signs 8 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a243818231a321a9804280218090a8a09882a5a28584a19381a0819081408182318031)) = box17503_6_gram436_run0 := by decide +kernel

private def box17503_6_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram436_run0.bind (run row17503Orientation.signs 8 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a243818231a321a9804280218090a8a09882a5))).map Grid.toRows)
private def box17503_6_gram436_run8 : Option (Grid 11) := box17503_6_gram436_run8Rows.map Grid.ofRows
private theorem box17503_6_gram436_run8_eq : (box17503_6_gram436_run0.bind (run row17503Orientation.signs 8 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a243818231a321a9804280218090a8a09882a5)) = box17503_6_gram436_run8 := by decide +kernel

private def box17503_6_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram436_run8.bind (run row17503Orientation.signs 8 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a24381))).map Grid.toRows)
private def box17503_6_gram436_run16 : Option (Grid 11) := box17503_6_gram436_run16Rows.map Grid.ofRows
private theorem box17503_6_gram436_run16_eq : (box17503_6_gram436_run8.bind (run row17503Orientation.signs 8 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a24381)) = box17503_6_gram436_run16 := by decide +kernel

private def box17503_6_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram436_run16.bind (run row17503Orientation.signs 8 0x8092908282919281823191802180321021a982a5a285905292a182312180))).map Grid.toRows)
private def box17503_6_gram436_run24 : Option (Grid 11) := box17503_6_gram436_run24Rows.map Grid.ofRows
private theorem box17503_6_gram436_run24_eq : (box17503_6_gram436_run16.bind (run row17503Orientation.signs 8 0x8092908282919281823191802180321021a982a5a285905292a182312180)) = box17503_6_gram436_run24 := by decide +kernel

private def box17503_6_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram436_run24.bind (run row17503Orientation.signs 7 0x8092908282919281823191802180))).map Grid.toRows)
private def box17503_6_gram436_run32 : Option (Grid 11) := box17503_6_gram436_run32Rows.map Grid.ofRows
private theorem box17503_6_gram436_run32_eq : (box17503_6_gram436_run24.bind (run row17503Orientation.signs 7 0x8092908282919281823191802180)) = box17503_6_gram436_run32 := by decide +kernel

private theorem box17503_6_gram436_run : box17503_6_gram434_right.bind (run row17503Orientation.signs 39 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a243818231a321a9804280218090a8a09882a5a28584a19381a0819081408182318031) = box17503_6_gram436_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a243818231a321a9804280218090a8a09882a5a28584a19381a0819081408182318031 box17503_6_gram436_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a243818231a321a9804280218090a8a09882a5 box17503_6_gram436_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a24381 box17503_6_gram436_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8092908282919281823191802180321021a982a5a285905292a182312180 box17503_6_gram436_run24_eq (box17503_6_gram436_run32_eq))))

def box17503_6_gram436 : Tree 11 := .close 39 0x8092908282919281823191802180321021a982a5a285905292a182312180321050a891a495a3504354a291a243818231a321a9804280218090a8a09882a5a28584a19381a0819081408182318031
private theorem box17503_6_gram436_checked : box17503_6_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram434_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram436_run (by decide +kernel)

def box17503_6_gram434 : Tree 11 := .split 18 0x91a442a1a9804210321053a8a385a28590819041a321218053a891a882a5a28591a4a980 1 8 (74008417333978) box17503_6_gram435 box17503_6_gram436
private theorem box17503_6_gram434_checked : box17503_6_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram432_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram434_run box17503_6_gram434_left_eq box17503_6_gram434_right_eq box17503_6_gram435_checked box17503_6_gram436_checked

def box17503_6_gram432 : Tree 11 := .split 4 0x90414210408184a1 8 10 (-171787356780043) box17503_6_gram433 box17503_6_gram434
private theorem box17503_6_gram432_checked : box17503_6_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram431_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram432_run box17503_6_gram432_left_eq box17503_6_gram432_right_eq box17503_6_gram433_checked box17503_6_gram434_checked

private def box17503_6_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram431_right.bind (run row17503Orientation.signs 8 0x91a44081a941904191a891a487a1a981a321))).map Grid.toRows)
private def box17503_6_gram437_run0 : Option (Grid 11) := box17503_6_gram437_run0Rows.map Grid.ofRows
private theorem box17503_6_gram437_run0_eq : (box17503_6_gram431_right.bind (run row17503Orientation.signs 8 0x91a44081a941904191a891a487a1a981a321)) = box17503_6_gram437_run0 := by decide +kernel

private def box17503_6_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram437_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_6_gram437_run8 : Option (Grid 11) := box17503_6_gram437_run8Rows.map Grid.ofRows
private theorem box17503_6_gram437_run8_eq : (box17503_6_gram437_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_6_gram437_run8 := by decide +kernel

private theorem box17503_6_gram437_run : box17503_6_gram431_right.bind (run row17503Orientation.signs 9 0x91a44081a941904191a891a487a1a981a321) = box17503_6_gram437_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a44081a941904191a891a487a1a981a321 box17503_6_gram437_run0_eq (box17503_6_gram437_run8_eq)

private def box17503_6_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram437_run8 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram437_left : Option (Grid 11) := box17503_6_gram437_leftRows.map Grid.ofRows
private theorem box17503_6_gram437_left_eq : splitChild? row17503Orientation.signs box17503_6_gram437_run8 0 0 8 10 (-171787356780043) false = box17503_6_gram437_left := by decide +kernel

private def box17503_6_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram437_run8 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram437_right : Option (Grid 11) := box17503_6_gram437_rightRows.map Grid.ofRows
private theorem box17503_6_gram437_right_eq : splitChild? row17503Orientation.signs box17503_6_gram437_run8 0 0 8 10 (-171787356780043) true = box17503_6_gram437_right := by decide +kernel

private def box17503_6_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram437_left.bind (run row17503Orientation.signs 8 0x80628291867192718031218081a997a891a891a460847183867387a184a1a981))).map Grid.toRows)
private def box17503_6_gram438_run0 : Option (Grid 11) := box17503_6_gram438_run0Rows.map Grid.ofRows
private theorem box17503_6_gram438_run0_eq : (box17503_6_gram437_left.bind (run row17503Orientation.signs 8 0x80628291867192718031218081a997a891a891a460847183867387a184a1a981)) = box17503_6_gram438_run0 := by decide +kernel

private def box17503_6_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram438_run0.bind (run row17503Orientation.signs 8 0x80628291867192718031218081a997a8))).map Grid.toRows)
private def box17503_6_gram438_run8 : Option (Grid 11) := box17503_6_gram438_run8Rows.map Grid.ofRows
private theorem box17503_6_gram438_run8_eq : (box17503_6_gram438_run0.bind (run row17503Orientation.signs 8 0x80628291867192718031218081a997a8)) = box17503_6_gram438_run8 := by decide +kernel

private theorem box17503_6_gram438_run : box17503_6_gram437_left.bind (run row17503Orientation.signs 16 0x80628291867192718031218081a997a891a891a460847183867387a184a1a981) = box17503_6_gram438_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x80628291867192718031218081a997a891a891a460847183867387a184a1a981 box17503_6_gram438_run0_eq (box17503_6_gram438_run8_eq)

def box17503_6_gram438 : Tree 11 := .close 16 0x80628291867192718031218081a997a891a891a460847183867387a184a1a981
private theorem box17503_6_gram438_checked : box17503_6_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram437_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram438_run (by decide +kernel)

private def box17503_6_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram437_right.bind (run row17503Orientation.signs 8 0x53a8a38591a4619442a1a321a9802180421082a5a253908153a8))).map Grid.toRows)
private def box17503_6_gram439_run0 : Option (Grid 11) := box17503_6_gram439_run0Rows.map Grid.ofRows
private theorem box17503_6_gram439_run0_eq : (box17503_6_gram437_right.bind (run row17503Orientation.signs 8 0x53a8a38591a4619442a1a321a9802180421082a5a253908153a8)) = box17503_6_gram439_run0 := by decide +kernel

private def box17503_6_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram439_run0.bind (run row17503Orientation.signs 5 0x53a8a38591a4619442a1))).map Grid.toRows)
private def box17503_6_gram439_run8 : Option (Grid 11) := box17503_6_gram439_run8Rows.map Grid.ofRows
private theorem box17503_6_gram439_run8_eq : (box17503_6_gram439_run0.bind (run row17503Orientation.signs 5 0x53a8a38591a4619442a1)) = box17503_6_gram439_run8 := by decide +kernel

private theorem box17503_6_gram439_run : box17503_6_gram437_right.bind (run row17503Orientation.signs 13 0x53a8a38591a4619442a1a321a9802180421082a5a253908153a8) = box17503_6_gram439_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x53a8a38591a4619442a1a321a9802180421082a5a253908153a8 box17503_6_gram439_run0_eq (box17503_6_gram439_run8_eq)

private def box17503_6_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram439_run8 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram439_left : Option (Grid 11) := box17503_6_gram439_leftRows.map Grid.ofRows
private theorem box17503_6_gram439_left_eq : splitChild? row17503Orientation.signs box17503_6_gram439_run8 0 0 1 8 (74008417333978) false = box17503_6_gram439_left := by decide +kernel

private def box17503_6_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram439_run8 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram439_right : Option (Grid 11) := box17503_6_gram439_rightRows.map Grid.ofRows
private theorem box17503_6_gram439_right_eq : splitChild? row17503Orientation.signs box17503_6_gram439_run8 0 0 1 8 (74008417333978) true = box17503_6_gram439_right := by decide +kernel

private def box17503_6_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram439_left.bind (run row17503Orientation.signs 8 0x842042964081648084a192a1408186718031))).map Grid.toRows)
private def box17503_6_gram440_run0 : Option (Grid 11) := box17503_6_gram440_run0Rows.map Grid.ofRows
private theorem box17503_6_gram440_run0_eq : (box17503_6_gram439_left.bind (run row17503Orientation.signs 8 0x842042964081648084a192a1408186718031)) = box17503_6_gram440_run0 := by decide +kernel

private def box17503_6_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram440_run0.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_6_gram440_run8 : Option (Grid 11) := box17503_6_gram440_run8Rows.map Grid.ofRows
private theorem box17503_6_gram440_run8_eq : (box17503_6_gram440_run0.bind (run row17503Orientation.signs 1 0x8420)) = box17503_6_gram440_run8 := by decide +kernel

private theorem box17503_6_gram440_run : box17503_6_gram439_left.bind (run row17503Orientation.signs 9 0x842042964081648084a192a1408186718031) = box17503_6_gram440_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x842042964081648084a192a1408186718031 box17503_6_gram440_run0_eq (box17503_6_gram440_run8_eq)

def box17503_6_gram440 : Tree 11 := .close 9 0x842042964081648084a192a1408186718031
private theorem box17503_6_gram440_checked : box17503_6_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram439_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram440_run (by decide +kernel)

private def box17503_6_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram439_right.bind (run row17503Orientation.signs 8 0x829182312130321032a921a991a891a492a3a253a98193813281))).map Grid.toRows)
private def box17503_6_gram441_run0 : Option (Grid 11) := box17503_6_gram441_run0Rows.map Grid.ofRows
private theorem box17503_6_gram441_run0_eq : (box17503_6_gram439_right.bind (run row17503Orientation.signs 8 0x829182312130321032a921a991a891a492a3a253a98193813281)) = box17503_6_gram441_run0 := by decide +kernel

private def box17503_6_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram441_run0.bind (run row17503Orientation.signs 5 0x829182312130321032a9))).map Grid.toRows)
private def box17503_6_gram441_run8 : Option (Grid 11) := box17503_6_gram441_run8Rows.map Grid.ofRows
private theorem box17503_6_gram441_run8_eq : (box17503_6_gram441_run0.bind (run row17503Orientation.signs 5 0x829182312130321032a9)) = box17503_6_gram441_run8 := by decide +kernel

private theorem box17503_6_gram441_run : box17503_6_gram439_right.bind (run row17503Orientation.signs 13 0x829182312130321032a921a991a891a492a3a253a98193813281) = box17503_6_gram441_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x829182312130321032a921a991a891a492a3a253a98193813281 box17503_6_gram441_run0_eq (box17503_6_gram441_run8_eq)

def box17503_6_gram441 : Tree 11 := .close 13 0x829182312130321032a921a991a891a492a3a253a98193813281
private theorem box17503_6_gram441_checked : box17503_6_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram439_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram441_run (by decide +kernel)

def box17503_6_gram439 : Tree 11 := .split 13 0x53a8a38591a4619442a1a321a9802180421082a5a253908153a8 1 8 (74008417333978) box17503_6_gram440 box17503_6_gram441
private theorem box17503_6_gram439_checked : box17503_6_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram437_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram439_run box17503_6_gram439_left_eq box17503_6_gram439_right_eq box17503_6_gram440_checked box17503_6_gram441_checked

def box17503_6_gram437 : Tree 11 := .split 9 0x91a44081a941904191a891a487a1a981a321 8 10 (-171787356780043) box17503_6_gram438 box17503_6_gram439
private theorem box17503_6_gram437_checked : box17503_6_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram431_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram437_run box17503_6_gram437_left_eq box17503_6_gram437_right_eq box17503_6_gram438_checked box17503_6_gram439_checked

def box17503_6_gram431 : Tree 11 := .split 3 0x321021808031 1 10 (171787356780042) box17503_6_gram432 box17503_6_gram437
private theorem box17503_6_gram431_checked : box17503_6_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram419_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram431_run box17503_6_gram431_left_eq box17503_6_gram431_right_eq box17503_6_gram432_checked box17503_6_gram437_checked

def box17503_6_gram419 : Tree 11 := .split 11 0x82a5a28591a4a98082a5a285904182a591a4408184a5 1 8 (49364742922310) box17503_6_gram420 box17503_6_gram431
theorem box17503_6_gram419_checked : box17503_6_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram418_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram419_run box17503_6_gram419_left_eq box17503_6_gram419_right_eq box17503_6_gram420_checked box17503_6_gram431_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
