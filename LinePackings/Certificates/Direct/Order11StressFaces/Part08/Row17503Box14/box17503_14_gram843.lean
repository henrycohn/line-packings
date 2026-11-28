module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram842_left.bind (run row17503Orientation.signs 8 0x82a5a28591a4a98082a5a285904182a5a285408184a582a5))).map Grid.toRows)
private def box17503_14_gram843_run0 : Option (Grid 11) := box17503_14_gram843_run0Rows.map Grid.ofRows
private theorem box17503_14_gram843_run0_eq : (box17503_14_gram842_left.bind (run row17503Orientation.signs 8 0x82a5a28591a4a98082a5a285904182a5a285408184a582a5)) = box17503_14_gram843_run0 := by decide +kernel

private def box17503_14_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram843_run0.bind (run row17503Orientation.signs 4 0x82a5a28591a4a980))).map Grid.toRows)
private def box17503_14_gram843_run8 : Option (Grid 11) := box17503_14_gram843_run8Rows.map Grid.ofRows
private theorem box17503_14_gram843_run8_eq : (box17503_14_gram843_run0.bind (run row17503Orientation.signs 4 0x82a5a28591a4a980)) = box17503_14_gram843_run8 := by decide +kernel

private theorem box17503_14_gram843_run : box17503_14_gram842_left.bind (run row17503Orientation.signs 12 0x82a5a28591a4a98082a5a285904182a5a285408184a582a5) = box17503_14_gram843_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a5a28591a4a98082a5a285904182a5a285408184a582a5 box17503_14_gram843_run0_eq (box17503_14_gram843_run8_eq)

private def box17503_14_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram843_run8 0 0 1 8 (56924552795319) false).map Grid.toRows)
private def box17503_14_gram843_left : Option (Grid 11) := box17503_14_gram843_leftRows.map Grid.ofRows
private theorem box17503_14_gram843_left_eq : splitChild? row17503Orientation.signs box17503_14_gram843_run8 0 0 1 8 (56924552795319) false = box17503_14_gram843_left := by decide +kernel

private def box17503_14_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram843_run8 0 0 1 8 (56924552795319) true).map Grid.toRows)
private def box17503_14_gram843_right : Option (Grid 11) := box17503_14_gram843_rightRows.map Grid.ofRows
private theorem box17503_14_gram843_right_eq : splitChild? row17503Orientation.signs box17503_14_gram843_run8 0 0 1 8 (56924552795319) true = box17503_14_gram843_right := by decide +kernel

private def box17503_14_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram843_left.bind (run row17503Orientation.signs 6 0x438170814081904187312180))).map Grid.toRows)
private def box17503_14_gram844_run0 : Option (Grid 11) := box17503_14_gram844_run0Rows.map Grid.ofRows
private theorem box17503_14_gram844_run0_eq : (box17503_14_gram843_left.bind (run row17503Orientation.signs 6 0x438170814081904187312180)) = box17503_14_gram844_run0 := by decide +kernel

private theorem box17503_14_gram844_run : box17503_14_gram843_left.bind (run row17503Orientation.signs 6 0x438170814081904187312180) = box17503_14_gram844_run0 :=
  box17503_14_gram844_run0_eq

private def box17503_14_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram844_run0 0 0 1 10 (176009099206376) false).map Grid.toRows)
private def box17503_14_gram844_left : Option (Grid 11) := box17503_14_gram844_leftRows.map Grid.ofRows
private theorem box17503_14_gram844_left_eq : splitChild? row17503Orientation.signs box17503_14_gram844_run0 0 0 1 10 (176009099206376) false = box17503_14_gram844_left := by decide +kernel

private def box17503_14_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram844_run0 0 0 1 10 (176009099206376) true).map Grid.toRows)
private def box17503_14_gram844_right : Option (Grid 11) := box17503_14_gram844_rightRows.map Grid.ofRows
private theorem box17503_14_gram844_right_eq : splitChild? row17503Orientation.signs box17503_14_gram844_run0 0 0 1 10 (176009099206376) true = box17503_14_gram844_right := by decide +kernel

private def box17503_14_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram844_left.bind (run row17503Orientation.signs 8 0x908191a48671a98061949081431091a44081a98084a1a071))).map Grid.toRows)
private def box17503_14_gram845_run0 : Option (Grid 11) := box17503_14_gram845_run0Rows.map Grid.ofRows
private theorem box17503_14_gram845_run0_eq : (box17503_14_gram844_left.bind (run row17503Orientation.signs 8 0x908191a48671a98061949081431091a44081a98084a1a071)) = box17503_14_gram845_run0 := by decide +kernel

private def box17503_14_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram845_run0.bind (run row17503Orientation.signs 4 0x908191a48671a980))).map Grid.toRows)
private def box17503_14_gram845_run8 : Option (Grid 11) := box17503_14_gram845_run8Rows.map Grid.ofRows
private theorem box17503_14_gram845_run8_eq : (box17503_14_gram845_run0.bind (run row17503Orientation.signs 4 0x908191a48671a980)) = box17503_14_gram845_run8 := by decide +kernel

private theorem box17503_14_gram845_run : box17503_14_gram844_left.bind (run row17503Orientation.signs 12 0x908191a48671a98061949081431091a44081a98084a1a071) = box17503_14_gram845_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x908191a48671a98061949081431091a44081a98084a1a071 box17503_14_gram845_run0_eq (box17503_14_gram845_run8_eq)

private def box17503_14_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram845_run8 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram845_left : Option (Grid 11) := box17503_14_gram845_leftRows.map Grid.ofRows
private theorem box17503_14_gram845_left_eq : splitChild? row17503Orientation.signs box17503_14_gram845_run8 0 0 8 10 (-176009099206376) false = box17503_14_gram845_left := by decide +kernel

private def box17503_14_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram845_run8 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram845_right : Option (Grid 11) := box17503_14_gram845_rightRows.map Grid.ofRows
private theorem box17503_14_gram845_right_eq : splitChild? row17503Orientation.signs box17503_14_gram845_run8 0 0 8 10 (-176009099206376) true = box17503_14_gram845_right := by decide +kernel

private def box17503_14_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram845_left.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980))).map Grid.toRows)
private def box17503_14_gram846_run0 : Option (Grid 11) := box17503_14_gram846_run0Rows.map Grid.ofRows
private theorem box17503_14_gram846_run0_eq : (box17503_14_gram845_left.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980)) = box17503_14_gram846_run0 := by decide +kernel

private def box17503_14_gram846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram846_run0.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194a0846084825492a142814081904184a0))).map Grid.toRows)
private def box17503_14_gram846_run8 : Option (Grid 11) := box17503_14_gram846_run8Rows.map Grid.ofRows
private theorem box17503_14_gram846_run8_eq : (box17503_14_gram846_run0.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194a0846084825492a142814081904184a0)) = box17503_14_gram846_run8 := by decide +kernel

private def box17503_14_gram846_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram846_run8.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194))).map Grid.toRows)
private def box17503_14_gram846_run16 : Option (Grid 11) := box17503_14_gram846_run16Rows.map Grid.ofRows
private theorem box17503_14_gram846_run16_eq : (box17503_14_gram846_run8.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194)) = box17503_14_gram846_run16 := by decide +kernel

private def box17503_14_gram846_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram846_run16.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a980))).map Grid.toRows)
private def box17503_14_gram846_run24 : Option (Grid 11) := box17503_14_gram846_run24Rows.map Grid.ofRows
private theorem box17503_14_gram846_run24_eq : (box17503_14_gram846_run16.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a980)) = box17503_14_gram846_run24 := by decide +kernel

private def box17503_14_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram846_run24.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a285))).map Grid.toRows)
private def box17503_14_gram846_run32 : Option (Grid 11) := box17503_14_gram846_run32Rows.map Grid.ofRows
private theorem box17503_14_gram846_run32_eq : (box17503_14_gram846_run24.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a285)) = box17503_14_gram846_run32 := by decide +kernel

private def box17503_14_gram846_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram846_run32.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280))).map Grid.toRows)
private def box17503_14_gram846_run40 : Option (Grid 11) := box17503_14_gram846_run40Rows.map Grid.ofRows
private theorem box17503_14_gram846_run40_eq : (box17503_14_gram846_run32.bind (run row17503Orientation.signs 8 0x218682a5a285869481946194918464828462816286714280)) = box17503_14_gram846_run40 := by decide +kernel

private def box17503_14_gram846_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram846_run40.bind (run row17503Orientation.signs 4 0x218682a5a2858694))).map Grid.toRows)
private def box17503_14_gram846_run48 : Option (Grid 11) := box17503_14_gram846_run48Rows.map Grid.ofRows
private theorem box17503_14_gram846_run48_eq : (box17503_14_gram846_run40.bind (run row17503Orientation.signs 4 0x218682a5a2858694)) = box17503_14_gram846_run48 := by decide +kernel

private theorem box17503_14_gram846_run : box17503_14_gram845_left.bind (run row17503Orientation.signs 52 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980) = box17503_14_gram846_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980 box17503_14_gram846_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194a0846084825492a142814081904184a0 box17503_14_gram846_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194 box17503_14_gram846_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a980 box17503_14_gram846_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a285 box17503_14_gram846_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x218682a5a285869481946194918464828462816286714280 box17503_14_gram846_run40_eq (box17503_14_gram846_run48_eq))))))

def box17503_14_gram846 : Tree 11 := .close 52 0x218682a5a285869481946194918464828462816286714280218082406420612021a9429682a5a28592a491a4619460844081867184a0a9804280218082406420429682a5a2856194a0846084825492a142814081904184a042a064a991a891a4a084408184a0a980
private theorem box17503_14_gram846_checked : box17503_14_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram845_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram846_run (by decide +kernel)

private def box17503_14_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram845_right.bind (run row17503Orientation.signs 3 0x612092a182a5))).map Grid.toRows)
private def box17503_14_gram847_run0 : Option (Grid 11) := box17503_14_gram847_run0Rows.map Grid.ofRows
private theorem box17503_14_gram847_run0_eq : (box17503_14_gram845_right.bind (run row17503Orientation.signs 3 0x612092a182a5)) = box17503_14_gram847_run0 := by decide +kernel

private theorem box17503_14_gram847_run : box17503_14_gram845_right.bind (run row17503Orientation.signs 3 0x612092a182a5) = box17503_14_gram847_run0 :=
  box17503_14_gram847_run0_eq

private def box17503_14_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram847_run0 0 0 1 8 (32967693274492) false).map Grid.toRows)
private def box17503_14_gram847_left : Option (Grid 11) := box17503_14_gram847_leftRows.map Grid.ofRows
private theorem box17503_14_gram847_left_eq : splitChild? row17503Orientation.signs box17503_14_gram847_run0 0 0 1 8 (32967693274492) false = box17503_14_gram847_left := by decide +kernel

private def box17503_14_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram847_run0 0 0 1 8 (32967693274492) true).map Grid.toRows)
private def box17503_14_gram847_right : Option (Grid 11) := box17503_14_gram847_rightRows.map Grid.ofRows
private theorem box17503_14_gram847_right_eq : splitChild? row17503Orientation.signs box17503_14_gram847_run0 0 0 1 8 (32967693274492) true = box17503_14_gram847_right := by decide +kernel

private def box17503_14_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram847_left.bind (run row17503Orientation.signs 8 0x862121303210218682a5a28561846182648186718431618021808240431042104296608464819281408186718041873184312180))).map Grid.toRows)
private def box17503_14_gram848_run0 : Option (Grid 11) := box17503_14_gram848_run0Rows.map Grid.ofRows
private theorem box17503_14_gram848_run0_eq : (box17503_14_gram847_left.bind (run row17503Orientation.signs 8 0x862121303210218682a5a28561846182648186718431618021808240431042104296608464819281408186718041873184312180)) = box17503_14_gram848_run0 := by decide +kernel

private def box17503_14_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram848_run0.bind (run row17503Orientation.signs 8 0x862121303210218682a5a285618461826481867184316180218082404310421042966084))).map Grid.toRows)
private def box17503_14_gram848_run8 : Option (Grid 11) := box17503_14_gram848_run8Rows.map Grid.ofRows
private theorem box17503_14_gram848_run8_eq : (box17503_14_gram848_run0.bind (run row17503Orientation.signs 8 0x862121303210218682a5a285618461826481867184316180218082404310421042966084)) = box17503_14_gram848_run8 := by decide +kernel

private def box17503_14_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram848_run8.bind (run row17503Orientation.signs 8 0x862121303210218682a5a2856184618264818671))).map Grid.toRows)
private def box17503_14_gram848_run16 : Option (Grid 11) := box17503_14_gram848_run16Rows.map Grid.ofRows
private theorem box17503_14_gram848_run16_eq : (box17503_14_gram848_run8.bind (run row17503Orientation.signs 8 0x862121303210218682a5a2856184618264818671)) = box17503_14_gram848_run16 := by decide +kernel

private def box17503_14_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram848_run16.bind (run row17503Orientation.signs 2 0x86212130))).map Grid.toRows)
private def box17503_14_gram848_run24 : Option (Grid 11) := box17503_14_gram848_run24Rows.map Grid.ofRows
private theorem box17503_14_gram848_run24_eq : (box17503_14_gram848_run16.bind (run row17503Orientation.signs 2 0x86212130)) = box17503_14_gram848_run24 := by decide +kernel

private theorem box17503_14_gram848_run : box17503_14_gram847_left.bind (run row17503Orientation.signs 26 0x862121303210218682a5a28561846182648186718431618021808240431042104296608464819281408186718041873184312180) = box17503_14_gram848_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x862121303210218682a5a28561846182648186718431618021808240431042104296608464819281408186718041873184312180 box17503_14_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x862121303210218682a5a285618461826481867184316180218082404310421042966084 box17503_14_gram848_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x862121303210218682a5a2856184618264818671 box17503_14_gram848_run16_eq (box17503_14_gram848_run24_eq)))

def box17503_14_gram848 : Tree 11 := .close 26 0x862121303210218682a5a28561846182648186718431618021808240431042104296608464819281408186718041873184312180
private theorem box17503_14_gram848_checked : box17503_14_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram847_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram848_run (by decide +kernel)

private def box17503_14_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram847_right.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482928184a08240642042966480428064a94281408186719271a041a980218061204210608484a19781728190814081873180312180))).map Grid.toRows)
private def box17503_14_gram849_run0 : Option (Grid 11) := box17503_14_gram849_run0Rows.map Grid.ofRows
private theorem box17503_14_gram849_run0_eq : (box17503_14_gram847_right.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482928184a08240642042966480428064a94281408186719271a041a980218061204210608484a19781728190814081873180312180)) = box17503_14_gram849_run0 := by decide +kernel

private def box17503_14_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram849_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482928184a08240642042966480428064a94281408186719271a041a9802180612042106084))).map Grid.toRows)
private def box17503_14_gram849_run8 : Option (Grid 11) := box17503_14_gram849_run8Rows.map Grid.ofRows
private theorem box17503_14_gram849_run8_eq : (box17503_14_gram849_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482928184a08240642042966480428064a94281408186719271a041a9802180612042106084)) = box17503_14_gram849_run8 := by decide +kernel

private def box17503_14_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram849_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482928184a08240642042966480428064a942814081))).map Grid.toRows)
private def box17503_14_gram849_run16 : Option (Grid 11) := box17503_14_gram849_run16Rows.map Grid.ofRows
private theorem box17503_14_gram849_run16_eq : (box17503_14_gram849_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482928184a08240642042966480428064a942814081)) = box17503_14_gram849_run16 := by decide +kernel

private def box17503_14_gram849_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram849_run16.bind (run row17503Orientation.signs 7 0x8420429682a5a2856482928184a0))).map Grid.toRows)
private def box17503_14_gram849_run24 : Option (Grid 11) := box17503_14_gram849_run24Rows.map Grid.ofRows
private theorem box17503_14_gram849_run24_eq : (box17503_14_gram849_run16.bind (run row17503Orientation.signs 7 0x8420429682a5a2856482928184a0)) = box17503_14_gram849_run24 := by decide +kernel

private theorem box17503_14_gram849_run : box17503_14_gram847_right.bind (run row17503Orientation.signs 31 0x8420429682a5a2856482928184a08240642042966480428064a94281408186719271a041a980218061204210608484a19781728190814081873180312180) = box17503_14_gram849_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8420429682a5a2856482928184a08240642042966480428064a94281408186719271a041a980218061204210608484a19781728190814081873180312180 box17503_14_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8420429682a5a2856482928184a08240642042966480428064a94281408186719271a041a9802180612042106084 box17503_14_gram849_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8420429682a5a2856482928184a08240642042966480428064a942814081 box17503_14_gram849_run16_eq (box17503_14_gram849_run24_eq)))

def box17503_14_gram849 : Tree 11 := .close 31 0x8420429682a5a2856482928184a08240642042966480428064a94281408186719271a041a980218061204210608484a19781728190814081873180312180
private theorem box17503_14_gram849_checked : box17503_14_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram847_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram849_run (by decide +kernel)

def box17503_14_gram847 : Tree 11 := .split 3 0x612092a182a5 1 8 (32967693274492) box17503_14_gram848 box17503_14_gram849
private theorem box17503_14_gram847_checked : box17503_14_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram845_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram847_run box17503_14_gram847_left_eq box17503_14_gram847_right_eq box17503_14_gram848_checked box17503_14_gram849_checked

def box17503_14_gram845 : Tree 11 := .split 12 0x908191a48671a98061949081431091a44081a98084a1a071 8 10 (-176009099206376) box17503_14_gram846 box17503_14_gram847
private theorem box17503_14_gram845_checked : box17503_14_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram844_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram845_run box17503_14_gram845_left_eq box17503_14_gram845_right_eq box17503_14_gram846_checked box17503_14_gram847_checked

private def box17503_14_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram844_right.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a021804310a38591a470a480737081408184a0a98053a891a870a487a3a071a341a041))).map Grid.toRows)
private def box17503_14_gram850_run0 : Option (Grid 11) := box17503_14_gram850_run0Rows.map Grid.ofRows
private theorem box17503_14_gram850_run0_eq : (box17503_14_gram844_right.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a021804310a38591a470a480737081408184a0a98053a891a870a487a3a071a341a041)) = box17503_14_gram850_run0 := by decide +kernel

private def box17503_14_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram850_run0.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a021804310a38591a470a480737081408184a0))).map Grid.toRows)
private def box17503_14_gram850_run8 : Option (Grid 11) := box17503_14_gram850_run8Rows.map Grid.ofRows
private theorem box17503_14_gram850_run8_eq : (box17503_14_gram850_run0.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a021804310a38591a470a480737081408184a0)) = box17503_14_gram850_run8 := by decide +kernel

private def box17503_14_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram850_run8.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a02180))).map Grid.toRows)
private def box17503_14_gram850_run16 : Option (Grid 11) := box17503_14_gram850_run16Rows.map Grid.ofRows
private theorem box17503_14_gram850_run16_eq : (box17503_14_gram850_run8.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a02180)) = box17503_14_gram850_run16 := by decide +kernel

private def box17503_14_gram850_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram850_run16.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a3))).map Grid.toRows)
private def box17503_14_gram850_run24 : Option (Grid 11) := box17503_14_gram850_run24Rows.map Grid.ofRows
private theorem box17503_14_gram850_run24_eq : (box17503_14_gram850_run16.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a3)) = box17503_14_gram850_run24 := by decide +kernel

private def box17503_14_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram850_run24.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671))).map Grid.toRows)
private def box17503_14_gram850_run32 : Option (Grid 11) := box17503_14_gram850_run32Rows.map Grid.ofRows
private theorem box17503_14_gram850_run32_eq : (box17503_14_gram850_run24.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671)) = box17503_14_gram850_run32 := by decide +kernel

private def box17503_14_gram850_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram850_run32.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0))).map Grid.toRows)
private def box17503_14_gram850_run40 : Option (Grid 11) := box17503_14_gram850_run40Rows.map Grid.ofRows
private theorem box17503_14_gram850_run40_eq : (box17503_14_gram850_run32.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0)) = box17503_14_gram850_run40 := by decide +kernel

private def box17503_14_gram850_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram850_run40.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a3))).map Grid.toRows)
private def box17503_14_gram850_run48 : Option (Grid 11) := box17503_14_gram850_run48Rows.map Grid.ofRows
private theorem box17503_14_gram850_run48_eq : (box17503_14_gram850_run40.bind (run row17503Orientation.signs 8 0xa0424296a28564829281867184a0428082406420612042966194608487a3)) = box17503_14_gram850_run48 := by decide +kernel

private def box17503_14_gram850_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram850_run48.bind (run row17503Orientation.signs 7 0xa0424296a28564829281867184a0))).map Grid.toRows)
private def box17503_14_gram850_run56 : Option (Grid 11) := box17503_14_gram850_run56Rows.map Grid.ofRows
private theorem box17503_14_gram850_run56_eq : (box17503_14_gram850_run48.bind (run row17503Orientation.signs 7 0xa0424296a28564829281867184a0)) = box17503_14_gram850_run56 := by decide +kernel

private theorem box17503_14_gram850_run : box17503_14_gram844_right.bind (run row17503Orientation.signs 63 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a021804310a38591a470a480737081408184a0a98053a891a870a487a3a071a341a041) = box17503_14_gram850_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a021804310a38591a470a480737081408184a0a98053a891a870a487a3a071a341a041 box17503_14_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 47 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a021804310a38591a470a480737081408184a0 box17503_14_gram850_run8_eq (run_from_eq row17503Orientation.signs 8 39 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a02180 box17503_14_gram850_run16_eq (run_from_eq row17503Orientation.signs 8 31 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a3 box17503_14_gram850_run24_eq (run_from_eq row17503Orientation.signs 8 23 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671 box17503_14_gram850_run32_eq (run_from_eq row17503Orientation.signs 8 15 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0 box17503_14_gram850_run40_eq (run_from_eq row17503Orientation.signs 8 7 0xa0424296a28564829281867184a0428082406420612042966194608487a3 box17503_14_gram850_run48_eq (box17503_14_gram850_run56_eq)))))))

def box17503_14_gram850 : Tree 11 := .close 63 0xa0424296a28564829281867184a0428082406420612042966194608487a38073428140819271a071a34184a042a0648070a4807397817281708140818671a07184a021806120431070a4619487a37483807370814081a071a34184a021804310a38591a470a480737081408184a0a98053a891a870a487a3a071a341a041
private theorem box17503_14_gram850_checked : box17503_14_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram844_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram850_run (by decide +kernel)

def box17503_14_gram844 : Tree 11 := .split 6 0x438170814081904187312180 1 10 (176009099206376) box17503_14_gram845 box17503_14_gram850
private theorem box17503_14_gram844_checked : box17503_14_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram843_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram844_run box17503_14_gram844_left_eq box17503_14_gram844_right_eq box17503_14_gram845_checked box17503_14_gram850_checked

private def box17503_14_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram843_right.bind (run row17503Orientation.signs 8 0xa09861949081408184a964a991a4a980908191a891a487a1a98190418031))).map Grid.toRows)
private def box17503_14_gram851_run0 : Option (Grid 11) := box17503_14_gram851_run0Rows.map Grid.ofRows
private theorem box17503_14_gram851_run0_eq : (box17503_14_gram843_right.bind (run row17503Orientation.signs 8 0xa09861949081408184a964a991a4a980908191a891a487a1a98190418031)) = box17503_14_gram851_run0 := by decide +kernel

private def box17503_14_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram851_run0.bind (run row17503Orientation.signs 7 0xa09861949081408184a964a991a4))).map Grid.toRows)
private def box17503_14_gram851_run8 : Option (Grid 11) := box17503_14_gram851_run8Rows.map Grid.ofRows
private theorem box17503_14_gram851_run8_eq : (box17503_14_gram851_run0.bind (run row17503Orientation.signs 7 0xa09861949081408184a964a991a4)) = box17503_14_gram851_run8 := by decide +kernel

private theorem box17503_14_gram851_run : box17503_14_gram843_right.bind (run row17503Orientation.signs 15 0xa09861949081408184a964a991a4a980908191a891a487a1a98190418031) = box17503_14_gram851_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa09861949081408184a964a991a4a980908191a891a487a1a98190418031 box17503_14_gram851_run0_eq (box17503_14_gram851_run8_eq)

private def box17503_14_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram851_run8 0 0 1 10 (176009099206376) false).map Grid.toRows)
private def box17503_14_gram851_left : Option (Grid 11) := box17503_14_gram851_leftRows.map Grid.ofRows
private theorem box17503_14_gram851_left_eq : splitChild? row17503Orientation.signs box17503_14_gram851_run8 0 0 1 10 (176009099206376) false = box17503_14_gram851_left := by decide +kernel

private def box17503_14_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram851_run8 0 0 1 10 (176009099206376) true).map Grid.toRows)
private def box17503_14_gram851_right : Option (Grid 11) := box17503_14_gram851_rightRows.map Grid.ofRows
private theorem box17503_14_gram851_right_eq : splitChild? row17503Orientation.signs box17503_14_gram851_run8 0 0 1 10 (176009099206376) true = box17503_14_gram851_right := by decide +kernel

private def box17503_14_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram851_left.bind (run row17503Orientation.signs 3 0x619464a9a980))).map Grid.toRows)
private def box17503_14_gram852_run0 : Option (Grid 11) := box17503_14_gram852_run0Rows.map Grid.ofRows
private theorem box17503_14_gram852_run0_eq : (box17503_14_gram851_left.bind (run row17503Orientation.signs 3 0x619464a9a980)) = box17503_14_gram852_run0 := by decide +kernel

private theorem box17503_14_gram852_run : box17503_14_gram851_left.bind (run row17503Orientation.signs 3 0x619464a9a980) = box17503_14_gram852_run0 :=
  box17503_14_gram852_run0_eq

private def box17503_14_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram852_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram852_left : Option (Grid 11) := box17503_14_gram852_leftRows.map Grid.ofRows
private theorem box17503_14_gram852_left_eq : splitChild? row17503Orientation.signs box17503_14_gram852_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram852_left := by decide +kernel

private def box17503_14_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram852_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram852_right : Option (Grid 11) := box17503_14_gram852_rightRows.map Grid.ofRows
private theorem box17503_14_gram852_right_eq : splitChild? row17503Orientation.signs box17503_14_gram852_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram852_right := by decide +kernel

private def box17503_14_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram852_left.bind (run row17503Orientation.signs 8 0x8120218682a5a28561948254648142818671803142a0218081a961a991a8a09891a4718387a184a0a980))).map Grid.toRows)
private def box17503_14_gram853_run0 : Option (Grid 11) := box17503_14_gram853_run0Rows.map Grid.ofRows
private theorem box17503_14_gram853_run0_eq : (box17503_14_gram852_left.bind (run row17503Orientation.signs 8 0x8120218682a5a28561948254648142818671803142a0218081a961a991a8a09891a4718387a184a0a980)) = box17503_14_gram853_run0 := by decide +kernel

private def box17503_14_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram853_run0.bind (run row17503Orientation.signs 8 0x8120218682a5a28561948254648142818671803142a0218081a9))).map Grid.toRows)
private def box17503_14_gram853_run8 : Option (Grid 11) := box17503_14_gram853_run8Rows.map Grid.ofRows
private theorem box17503_14_gram853_run8_eq : (box17503_14_gram853_run0.bind (run row17503Orientation.signs 8 0x8120218682a5a28561948254648142818671803142a0218081a9)) = box17503_14_gram853_run8 := by decide +kernel

private def box17503_14_gram853_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram853_run8.bind (run row17503Orientation.signs 5 0x8120218682a5a2856194))).map Grid.toRows)
private def box17503_14_gram853_run16 : Option (Grid 11) := box17503_14_gram853_run16Rows.map Grid.ofRows
private theorem box17503_14_gram853_run16_eq : (box17503_14_gram853_run8.bind (run row17503Orientation.signs 5 0x8120218682a5a2856194)) = box17503_14_gram853_run16 := by decide +kernel

private theorem box17503_14_gram853_run : box17503_14_gram852_left.bind (run row17503Orientation.signs 21 0x8120218682a5a28561948254648142818671803142a0218081a961a991a8a09891a4718387a184a0a980) = box17503_14_gram853_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8120218682a5a28561948254648142818671803142a0218081a961a991a8a09891a4718387a184a0a980 box17503_14_gram853_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8120218682a5a28561948254648142818671803142a0218081a9 box17503_14_gram853_run8_eq (box17503_14_gram853_run16_eq))

def box17503_14_gram853 : Tree 11 := .close 21 0x8120218682a5a28561948254648142818671803142a0218081a961a991a8a09891a4718387a184a0a980
private theorem box17503_14_gram853_checked : box17503_14_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram852_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram853_run (by decide +kernel)

private def box17503_14_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram852_right.bind (run row17503Orientation.signs 1 0x84a9))).map Grid.toRows)
private def box17503_14_gram854_run0 : Option (Grid 11) := box17503_14_gram854_run0Rows.map Grid.ofRows
private theorem box17503_14_gram854_run0_eq : (box17503_14_gram852_right.bind (run row17503Orientation.signs 1 0x84a9)) = box17503_14_gram854_run0 := by decide +kernel

private theorem box17503_14_gram854_run : box17503_14_gram852_right.bind (run row17503Orientation.signs 1 0x84a9) = box17503_14_gram854_run0 :=
  box17503_14_gram854_run0_eq

private def box17503_14_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram854_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram854_left : Option (Grid 11) := box17503_14_gram854_leftRows.map Grid.ofRows
private theorem box17503_14_gram854_left_eq : splitChild? row17503Orientation.signs box17503_14_gram854_run0 0 0 1 8 (80881412316146) false = box17503_14_gram854_left := by decide +kernel

private def box17503_14_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram854_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram854_right : Option (Grid 11) := box17503_14_gram854_rightRows.map Grid.ofRows
private theorem box17503_14_gram854_right_eq : splitChild? row17503Orientation.signs box17503_14_gram854_run0 0 0 1 8 (80881412316146) true = box17503_14_gram854_right := by decide +kernel

private def box17503_14_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram854_left.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a28561946084825492a14081867184906480428021806120421084a190814081867180312180))).map Grid.toRows)
private def box17503_14_gram855_run0 : Option (Grid 11) := box17503_14_gram855_run0Rows.map Grid.ofRows
private theorem box17503_14_gram855_run0_eq : (box17503_14_gram854_left.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a28561946084825492a14081867184906480428021806120421084a190814081867180312180)) = box17503_14_gram855_run0 := by decide +kernel

private def box17503_14_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram855_run0.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a28561946084825492a1408186718490648042802180))).map Grid.toRows)
private def box17503_14_gram855_run8 : Option (Grid 11) := box17503_14_gram855_run8Rows.map Grid.ofRows
private theorem box17503_14_gram855_run8_eq : (box17503_14_gram855_run0.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a28561946084825492a1408186718490648042802180)) = box17503_14_gram855_run8 := by decide +kernel

private def box17503_14_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram855_run8.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a28561946084))).map Grid.toRows)
private def box17503_14_gram855_run16 : Option (Grid 11) := box17503_14_gram855_run16Rows.map Grid.ofRows
private theorem box17503_14_gram855_run16_eq : (box17503_14_gram855_run8.bind (run row17503Orientation.signs 8 0x429664828671428082406420429682a5a28561946084)) = box17503_14_gram855_run16 := by decide +kernel

private def box17503_14_gram855_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram855_run16.bind (run row17503Orientation.signs 3 0x429664828671))).map Grid.toRows)
private def box17503_14_gram855_run24 : Option (Grid 11) := box17503_14_gram855_run24Rows.map Grid.ofRows
private theorem box17503_14_gram855_run24_eq : (box17503_14_gram855_run16.bind (run row17503Orientation.signs 3 0x429664828671)) = box17503_14_gram855_run24 := by decide +kernel

private theorem box17503_14_gram855_run : box17503_14_gram854_left.bind (run row17503Orientation.signs 27 0x429664828671428082406420429682a5a28561946084825492a14081867184906480428021806120421084a190814081867180312180) = box17503_14_gram855_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429664828671428082406420429682a5a28561946084825492a14081867184906480428021806120421084a190814081867180312180 box17503_14_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429664828671428082406420429682a5a28561946084825492a1408186718490648042802180 box17503_14_gram855_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429664828671428082406420429682a5a28561946084 box17503_14_gram855_run16_eq (box17503_14_gram855_run24_eq)))

def box17503_14_gram855 : Tree 11 := .close 27 0x429664828671428082406420429682a5a28561946084825492a14081867184906480428021806120421084a190814081867180312180
private theorem box17503_14_gram855_checked : box17503_14_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram854_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram855_run (by decide +kernel)

private def box17503_14_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram854_right.bind (run row17503Orientation.signs 8 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281408142a08490a9806480218050a8a0987183867387a184a1a081908140818031))).map Grid.toRows)
private def box17503_14_gram856_run0 : Option (Grid 11) := box17503_14_gram856_run0Rows.map Grid.ofRows
private theorem box17503_14_gram856_run0_eq : (box17503_14_gram854_right.bind (run row17503Orientation.signs 8 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281408142a08490a9806480218050a8a0987183867387a184a1a081908140818031)) = box17503_14_gram856_run0 := by decide +kernel

private def box17503_14_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram856_run0.bind (run row17503Orientation.signs 8 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281408142a08490a9806480218050a8a098))).map Grid.toRows)
private def box17503_14_gram856_run8 : Option (Grid 11) := box17503_14_gram856_run8Rows.map Grid.ofRows
private theorem box17503_14_gram856_run8_eq : (box17503_14_gram856_run0.bind (run row17503Orientation.signs 8 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281408142a08490a9806480218050a8a098)) = box17503_14_gram856_run8 := by decide +kernel

private def box17503_14_gram856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram856_run8.bind (run row17503Orientation.signs 8 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281))).map Grid.toRows)
private def box17503_14_gram856_run16 : Option (Grid 11) := box17503_14_gram856_run16Rows.map Grid.ofRows
private theorem box17503_14_gram856_run16_eq : (box17503_14_gram856_run8.bind (run row17503Orientation.signs 8 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281)) = box17503_14_gram856_run16 := by decide +kernel

private def box17503_14_gram856_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram856_run16.bind (run row17503Orientation.signs 8 0x429664926482867192717261428021808240612072964296))).map Grid.toRows)
private def box17503_14_gram856_run24 : Option (Grid 11) := box17503_14_gram856_run24Rows.map Grid.ofRows
private theorem box17503_14_gram856_run24_eq : (box17503_14_gram856_run16.bind (run row17503Orientation.signs 8 0x429664926482867192717261428021808240612072964296)) = box17503_14_gram856_run24 := by decide +kernel

private def box17503_14_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram856_run24.bind (run row17503Orientation.signs 4 0x4296649264828671))).map Grid.toRows)
private def box17503_14_gram856_run32 : Option (Grid 11) := box17503_14_gram856_run32Rows.map Grid.ofRows
private theorem box17503_14_gram856_run32_eq : (box17503_14_gram856_run24.bind (run row17503Orientation.signs 4 0x4296649264828671)) = box17503_14_gram856_run32 := by decide +kernel

private theorem box17503_14_gram856_run : box17503_14_gram854_right.bind (run row17503Orientation.signs 36 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281408142a08490a9806480218050a8a0987183867387a184a1a081908140818031) = box17503_14_gram856_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281408142a08490a9806480218050a8a0987183867387a184a1a081908140818031 box17503_14_gram856_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281408142a08490a9806480218050a8a098 box17503_14_gram856_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281 box17503_14_gram856_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x429664926482867192717261428021808240612072964296 box17503_14_gram856_run24_eq (box17503_14_gram856_run32_eq))))

def box17503_14_gram856 : Tree 11 := .close 36 0x42966492648286719271726142802180824061207296429682a5a28561948254605292a197814281408142a08490a9806480218050a8a0987183867387a184a1a081908140818031
private theorem box17503_14_gram856_checked : box17503_14_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram854_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram856_run (by decide +kernel)

def box17503_14_gram854 : Tree 11 := .split 1 0x84a9 1 8 (80881412316146) box17503_14_gram855 box17503_14_gram856
private theorem box17503_14_gram854_checked : box17503_14_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram852_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram854_run box17503_14_gram854_left_eq box17503_14_gram854_right_eq box17503_14_gram855_checked box17503_14_gram856_checked

def box17503_14_gram852 : Tree 11 := .split 3 0x619464a9a980 8 10 (-176009099206376) box17503_14_gram853 box17503_14_gram854
private theorem box17503_14_gram852_checked : box17503_14_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram851_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram852_run box17503_14_gram852_left_eq box17503_14_gram852_right_eq box17503_14_gram853_checked box17503_14_gram854_checked

private def box17503_14_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram851_right.bind (run row17503Orientation.signs 8 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a194619460847183849190818671a9418031648081a961a991a886a782a591a4718387a184a1a841a980))).map Grid.toRows)
private def box17503_14_gram857_run0 : Option (Grid 11) := box17503_14_gram857_run0Rows.map Grid.ofRows
private theorem box17503_14_gram857_run0_eq : (box17503_14_gram851_right.bind (run row17503Orientation.signs 8 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a194619460847183849190818671a9418031648081a961a991a886a782a591a4718387a184a1a841a980)) = box17503_14_gram857_run0 := by decide +kernel

private def box17503_14_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram857_run0.bind (run row17503Orientation.signs 8 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a194619460847183849190818671a9418031648081a961a991a8))).map Grid.toRows)
private def box17503_14_gram857_run8 : Option (Grid 11) := box17503_14_gram857_run8Rows.map Grid.ofRows
private theorem box17503_14_gram857_run8_eq : (box17503_14_gram857_run0.bind (run row17503Orientation.signs 8 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a194619460847183849190818671a9418031648081a961a991a8)) = box17503_14_gram857_run8 := by decide +kernel

private def box17503_14_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram857_run8.bind (run row17503Orientation.signs 8 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a1946194608471838491))).map Grid.toRows)
private def box17503_14_gram857_run16 : Option (Grid 11) := box17503_14_gram857_run16Rows.map Grid.ofRows
private theorem box17503_14_gram857_run16_eq : (box17503_14_gram857_run8.bind (run row17503Orientation.signs 8 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a1946194608471838491)) = box17503_14_gram857_run16 := by decide +kernel

private def box17503_14_gram857_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram857_run16.bind (run row17503Orientation.signs 8 0x312032a9218682a5a285619493818671a3718261a941a841849064806180))).map Grid.toRows)
private def box17503_14_gram857_run24 : Option (Grid 11) := box17503_14_gram857_run24Rows.map Grid.ofRows
private theorem box17503_14_gram857_run24_eq : (box17503_14_gram857_run16.bind (run row17503Orientation.signs 8 0x312032a9218682a5a285619493818671a3718261a941a841849064806180)) = box17503_14_gram857_run24 := by decide +kernel

private def box17503_14_gram857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram857_run24.bind (run row17503Orientation.signs 7 0x312032a9218682a5a28561949381))).map Grid.toRows)
private def box17503_14_gram857_run32 : Option (Grid 11) := box17503_14_gram857_run32Rows.map Grid.ofRows
private theorem box17503_14_gram857_run32_eq : (box17503_14_gram857_run24.bind (run row17503Orientation.signs 7 0x312032a9218682a5a28561949381)) = box17503_14_gram857_run32 := by decide +kernel

private theorem box17503_14_gram857_run : box17503_14_gram851_right.bind (run row17503Orientation.signs 39 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a194619460847183849190818671a9418031648081a961a991a886a782a591a4718387a184a1a841a980) = box17503_14_gram857_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a194619460847183849190818671a9418031648081a961a991a886a782a591a4718387a184a1a841a980 box17503_14_gram857_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a194619460847183849190818671a9418031648081a961a991a8 box17503_14_gram857_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a1946194608471838491 box17503_14_gram857_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a9218682a5a285619493818671a3718261a941a841849064806180 box17503_14_gram857_run24_eq (box17503_14_gram857_run32_eq))))

def box17503_14_gram857 : Tree 11 := .close 39 0x312032a9218682a5a285619493818671a3718261a941a84184906480618081a961a991a4a194619460847183849190818671a9418031648081a961a991a886a782a591a4718387a184a1a841a980
private theorem box17503_14_gram857_checked : box17503_14_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram851_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram857_run (by decide +kernel)

def box17503_14_gram851 : Tree 11 := .split 15 0xa09861949081408184a964a991a4a980908191a891a487a1a98190418031 1 10 (176009099206376) box17503_14_gram852 box17503_14_gram857
private theorem box17503_14_gram851_checked : box17503_14_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram843_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram851_run box17503_14_gram851_left_eq box17503_14_gram851_right_eq box17503_14_gram852_checked box17503_14_gram857_checked

def box17503_14_gram843 : Tree 11 := .split 12 0x82a5a28591a4a98082a5a285904182a5a285408184a582a5 1 8 (56924552795319) box17503_14_gram844 box17503_14_gram851
theorem box17503_14_gram843_checked : box17503_14_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram842_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram843_run box17503_14_gram843_left_eq box17503_14_gram843_right_eq box17503_14_gram844_checked box17503_14_gram851_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
