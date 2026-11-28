module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_7_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram412_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_7_gram413_run0 : Option (Grid 11) := box36653_7_gram413_run0Rows.map Grid.ofRows
private theorem box36653_7_gram413_run0_eq : (box36653_7_gram412_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_7_gram413_run0 := by decide +kernel

private theorem box36653_7_gram413_run : box36653_7_gram412_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_7_gram413_run0 :=
  box36653_7_gram413_run0_eq

private def box36653_7_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram413_run0 0 0 5 8 (-45600282120600) false).map Grid.toRows)
private def box36653_7_gram413_left : Option (Grid 11) := box36653_7_gram413_leftRows.map Grid.ofRows
private theorem box36653_7_gram413_left_eq : splitChild? row36653Orientation.signs box36653_7_gram413_run0 0 0 5 8 (-45600282120600) false = box36653_7_gram413_left := by decide +kernel

private def box36653_7_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram413_run0 0 0 5 8 (-45600282120600) true).map Grid.toRows)
private def box36653_7_gram413_right : Option (Grid 11) := box36653_7_gram413_rightRows.map Grid.ofRows
private theorem box36653_7_gram413_right_eq : splitChild? row36653Orientation.signs box36653_7_gram413_run0 0 0 5 8 (-45600282120600) true = box36653_7_gram413_right := by decide +kernel

private theorem box36653_7_gram414_run : box36653_7_gram413_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram413_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram413_left

private def box36653_7_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram413_left 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram414_left : Option (Grid 11) := box36653_7_gram414_leftRows.map Grid.ofRows
private theorem box36653_7_gram414_left_eq : splitChild? row36653Orientation.signs box36653_7_gram413_left 0 0 0 5 (172313925735362) false = box36653_7_gram414_left := by decide +kernel

private def box36653_7_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram413_left 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram414_right : Option (Grid 11) := box36653_7_gram414_rightRows.map Grid.ofRows
private theorem box36653_7_gram414_right_eq : splitChild? row36653Orientation.signs box36653_7_gram413_left 0 0 0 5 (172313925735362) true = box36653_7_gram414_right := by decide +kernel

private def box36653_7_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram414_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram415_run0 : Option (Grid 11) := box36653_7_gram415_run0Rows.map Grid.ofRows
private theorem box36653_7_gram415_run0_eq : (box36653_7_gram414_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram415_run0 := by decide +kernel

private theorem box36653_7_gram415_run : box36653_7_gram414_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram415_run0 :=
  box36653_7_gram415_run0_eq

private def box36653_7_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram415_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram415_left : Option (Grid 11) := box36653_7_gram415_leftRows.map Grid.ofRows
private theorem box36653_7_gram415_left_eq : splitChild? row36653Orientation.signs box36653_7_gram415_run0 0 0 0 8 (121628468289456) false = box36653_7_gram415_left := by decide +kernel

private def box36653_7_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram415_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram415_right : Option (Grid 11) := box36653_7_gram415_rightRows.map Grid.ofRows
private theorem box36653_7_gram415_right_eq : splitChild? row36653Orientation.signs box36653_7_gram415_run0 0 0 0 8 (121628468289456) true = box36653_7_gram415_right := by decide +kernel

private theorem box36653_7_gram416_run : box36653_7_gram415_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram415_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram415_left

private def box36653_7_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram415_left 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram416_left : Option (Grid 11) := box36653_7_gram416_leftRows.map Grid.ofRows
private theorem box36653_7_gram416_left_eq : splitChild? row36653Orientation.signs box36653_7_gram415_left 0 0 5 8 (-70943010843553) false = box36653_7_gram416_left := by decide +kernel

private def box36653_7_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram415_left 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram416_right : Option (Grid 11) := box36653_7_gram416_rightRows.map Grid.ofRows
private theorem box36653_7_gram416_right_eq : splitChild? row36653Orientation.signs box36653_7_gram415_left 0 0 5 8 (-70943010843553) true = box36653_7_gram416_right := by decide +kernel

private def box36653_7_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram416_left.bind (run row36653Orientation.signs 4 0xa083a38443804210))).map Grid.toRows)
private def box36653_7_gram417_run0 : Option (Grid 11) := box36653_7_gram417_run0Rows.map Grid.ofRows
private theorem box36653_7_gram417_run0_eq : (box36653_7_gram416_left.bind (run row36653Orientation.signs 4 0xa083a38443804210)) = box36653_7_gram417_run0 := by decide +kernel

private theorem box36653_7_gram417_run : box36653_7_gram416_left.bind (run row36653Orientation.signs 4 0xa083a38443804210) = box36653_7_gram417_run0 :=
  box36653_7_gram417_run0_eq

private def box36653_7_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram417_run0 0 0 0 5 (159642561373885) false).map Grid.toRows)
private def box36653_7_gram417_left : Option (Grid 11) := box36653_7_gram417_leftRows.map Grid.ofRows
private theorem box36653_7_gram417_left_eq : splitChild? row36653Orientation.signs box36653_7_gram417_run0 0 0 0 5 (159642561373885) false = box36653_7_gram417_left := by decide +kernel

private def box36653_7_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram417_run0 0 0 0 5 (159642561373885) true).map Grid.toRows)
private def box36653_7_gram417_right : Option (Grid 11) := box36653_7_gram417_rightRows.map Grid.ofRows
private theorem box36653_7_gram417_right_eq : splitChild? row36653Orientation.signs box36653_7_gram417_run0 0 0 0 5 (159642561373885) true = box36653_7_gram417_right := by decide +kernel

private def box36653_7_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram417_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250))).map Grid.toRows)
private def box36653_7_gram418_run0 : Option (Grid 11) := box36653_7_gram418_run0Rows.map Grid.ofRows
private theorem box36653_7_gram418_run0_eq : (box36653_7_gram417_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250)) = box36653_7_gram418_run0 := by decide +kernel

private theorem box36653_7_gram418_run : box36653_7_gram417_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250) = box36653_7_gram418_run0 :=
  box36653_7_gram418_run0_eq

def box36653_7_gram418 : Tree 11 := .close 6 0xa083a340a085a052a2858250
private theorem box36653_7_gram418_checked : box36653_7_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram417_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram418_run (by decide +kernel)

private def box36653_7_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram417_right.bind (run row36653Orientation.signs 8 0x53a8618464836120603253203210318081502150))).map Grid.toRows)
private def box36653_7_gram419_run0 : Option (Grid 11) := box36653_7_gram419_run0Rows.map Grid.ofRows
private theorem box36653_7_gram419_run0_eq : (box36653_7_gram417_right.bind (run row36653Orientation.signs 8 0x53a8618464836120603253203210318081502150)) = box36653_7_gram419_run0 := by decide +kernel

private def box36653_7_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram419_run0.bind (run row36653Orientation.signs 2 0x53a86184))).map Grid.toRows)
private def box36653_7_gram419_run8 : Option (Grid 11) := box36653_7_gram419_run8Rows.map Grid.ofRows
private theorem box36653_7_gram419_run8_eq : (box36653_7_gram419_run0.bind (run row36653Orientation.signs 2 0x53a86184)) = box36653_7_gram419_run8 := by decide +kernel

private theorem box36653_7_gram419_run : box36653_7_gram417_right.bind (run row36653Orientation.signs 10 0x53a8618464836120603253203210318081502150) = box36653_7_gram419_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8618464836120603253203210318081502150 box36653_7_gram419_run0_eq (box36653_7_gram419_run8_eq)

private def box36653_7_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram419_run8 0 0 0 8 (108957103927980) false).map Grid.toRows)
private def box36653_7_gram419_left : Option (Grid 11) := box36653_7_gram419_leftRows.map Grid.ofRows
private theorem box36653_7_gram419_left_eq : splitChild? row36653Orientation.signs box36653_7_gram419_run8 0 0 0 8 (108957103927980) false = box36653_7_gram419_left := by decide +kernel

private def box36653_7_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram419_run8 0 0 0 8 (108957103927980) true).map Grid.toRows)
private def box36653_7_gram419_right : Option (Grid 11) := box36653_7_gram419_rightRows.map Grid.ofRows
private theorem box36653_7_gram419_right_eq : splitChild? row36653Orientation.signs box36653_7_gram419_run8 0 0 0 8 (108957103927980) true = box36653_7_gram419_right := by decide +kernel

private def box36653_7_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram419_left.bind (run row36653Orientation.signs 8 0x85328241324142314321438042864081643153804380318082508150))).map Grid.toRows)
private def box36653_7_gram420_run0 : Option (Grid 11) := box36653_7_gram420_run0Rows.map Grid.ofRows
private theorem box36653_7_gram420_run0_eq : (box36653_7_gram419_left.bind (run row36653Orientation.signs 8 0x85328241324142314321438042864081643153804380318082508150)) = box36653_7_gram420_run0 := by decide +kernel

private def box36653_7_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram420_run0.bind (run row36653Orientation.signs 6 0x853282413241423143214380))).map Grid.toRows)
private def box36653_7_gram420_run8 : Option (Grid 11) := box36653_7_gram420_run8Rows.map Grid.ofRows
private theorem box36653_7_gram420_run8_eq : (box36653_7_gram420_run0.bind (run row36653Orientation.signs 6 0x853282413241423143214380)) = box36653_7_gram420_run8 := by decide +kernel

private theorem box36653_7_gram420_run : box36653_7_gram419_left.bind (run row36653Orientation.signs 14 0x85328241324142314321438042864081643153804380318082508150) = box36653_7_gram420_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x85328241324142314321438042864081643153804380318082508150 box36653_7_gram420_run0_eq (box36653_7_gram420_run8_eq)

def box36653_7_gram420 : Tree 11 := .close 14 0x85328241324142314321438042864081643153804380318082508150
private theorem box36653_7_gram420_checked : box36653_7_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram419_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram420_run (by decide +kernel)

private def box36653_7_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram419_right.bind (run row36653Orientation.signs 8 0x835053a8a35454315380438031808150))).map Grid.toRows)
private def box36653_7_gram421_run0 : Option (Grid 11) := box36653_7_gram421_run0Rows.map Grid.ofRows
private theorem box36653_7_gram421_run0_eq : (box36653_7_gram419_right.bind (run row36653Orientation.signs 8 0x835053a8a35454315380438031808150)) = box36653_7_gram421_run0 := by decide +kernel

private theorem box36653_7_gram421_run : box36653_7_gram419_right.bind (run row36653Orientation.signs 8 0x835053a8a35454315380438031808150) = box36653_7_gram421_run0 :=
  box36653_7_gram421_run0_eq

def box36653_7_gram421 : Tree 11 := .close 8 0x835053a8a35454315380438031808150
private theorem box36653_7_gram421_checked : box36653_7_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram419_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram421_run (by decide +kernel)

def box36653_7_gram419 : Tree 11 := .split 10 0x53a8618464836120603253203210318081502150 0 8 (108957103927980) box36653_7_gram420 box36653_7_gram421
private theorem box36653_7_gram419_checked : box36653_7_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram417_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram419_run box36653_7_gram419_left_eq box36653_7_gram419_right_eq box36653_7_gram420_checked box36653_7_gram421_checked

def box36653_7_gram417 : Tree 11 := .split 4 0xa083a38443804210 0 5 (159642561373885) box36653_7_gram418 box36653_7_gram419
private theorem box36653_7_gram417_checked : box36653_7_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram416_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram417_run box36653_7_gram417_left_eq box36653_7_gram417_right_eq box36653_7_gram418_checked box36653_7_gram419_checked

private def box36653_7_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram416_right.bind (run row36653Orientation.signs 7 0x53a8a38443804210531031808150))).map Grid.toRows)
private def box36653_7_gram422_run0 : Option (Grid 11) := box36653_7_gram422_run0Rows.map Grid.ofRows
private theorem box36653_7_gram422_run0_eq : (box36653_7_gram416_right.bind (run row36653Orientation.signs 7 0x53a8a38443804210531031808150)) = box36653_7_gram422_run0 := by decide +kernel

private theorem box36653_7_gram422_run : box36653_7_gram416_right.bind (run row36653Orientation.signs 7 0x53a8a38443804210531031808150) = box36653_7_gram422_run0 :=
  box36653_7_gram422_run0_eq

private def box36653_7_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram422_run0 0 0 0 5 (159642561373885) false).map Grid.toRows)
private def box36653_7_gram422_left : Option (Grid 11) := box36653_7_gram422_leftRows.map Grid.ofRows
private theorem box36653_7_gram422_left_eq : splitChild? row36653Orientation.signs box36653_7_gram422_run0 0 0 0 5 (159642561373885) false = box36653_7_gram422_left := by decide +kernel

private def box36653_7_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram422_run0 0 0 0 5 (159642561373885) true).map Grid.toRows)
private def box36653_7_gram422_right : Option (Grid 11) := box36653_7_gram422_rightRows.map Grid.ofRows
private theorem box36653_7_gram422_right_eq : splitChild? row36653Orientation.signs box36653_7_gram422_run0 0 0 0 5 (159642561373885) true = box36653_7_gram422_right := by decide +kernel

private def box36653_7_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram422_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424231438032104286a28564536582408153803180825081502150))).map Grid.toRows)
private def box36653_7_gram423_run0 : Option (Grid 11) := box36653_7_gram423_run0Rows.map Grid.ofRows
private theorem box36653_7_gram423_run0_eq : (box36653_7_gram422_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424231438032104286a28564536582408153803180825081502150)) = box36653_7_gram423_run0 := by decide +kernel

private def box36653_7_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram423_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424231438032104286a285))).map Grid.toRows)
private def box36653_7_gram423_run8 : Option (Grid 11) := box36653_7_gram423_run8Rows.map Grid.ofRows
private theorem box36653_7_gram423_run8_eq : (box36653_7_gram423_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424231438032104286a285)) = box36653_7_gram423_run8 := by decide +kernel

private def box36653_7_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram423_run8.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_7_gram423_run16 : Option (Grid 11) := box36653_7_gram423_run16Rows.map Grid.ofRows
private theorem box36653_7_gram423_run16_eq : (box36653_7_gram423_run8.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_7_gram423_run16 := by decide +kernel

private theorem box36653_7_gram423_run : box36653_7_gram422_left.bind (run row36653Orientation.signs 18 0x80a5a085a083a052a3424231438032104286a28564536582408153803180825081502150) = box36653_7_gram423_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x80a5a085a083a052a3424231438032104286a28564536582408153803180825081502150 box36653_7_gram423_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x80a5a085a083a052a3424231438032104286a285 box36653_7_gram423_run8_eq (box36653_7_gram423_run16_eq))

def box36653_7_gram423 : Tree 11 := .close 18 0x80a5a085a083a052a3424231438032104286a28564536582408153803180825081502150
private theorem box36653_7_gram423_checked : box36653_7_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram422_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram423_run (by decide +kernel)

private def box36653_7_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram422_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_7_gram424_run0 : Option (Grid 11) := box36653_7_gram424_run0Rows.map Grid.ofRows
private theorem box36653_7_gram424_run0_eq : (box36653_7_gram422_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_7_gram424_run0 := by decide +kernel

private theorem box36653_7_gram424_run : box36653_7_gram422_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_7_gram424_run0 :=
  box36653_7_gram424_run0_eq

def box36653_7_gram424 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_7_gram424_checked : box36653_7_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram422_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram424_run (by decide +kernel)

def box36653_7_gram422 : Tree 11 := .split 7 0x53a8a38443804210531031808150 0 5 (159642561373885) box36653_7_gram423 box36653_7_gram424
private theorem box36653_7_gram422_checked : box36653_7_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram416_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram422_run box36653_7_gram422_left_eq box36653_7_gram422_right_eq box36653_7_gram423_checked box36653_7_gram424_checked

def box36653_7_gram416 : Tree 11 := .split 0 0x0 5 8 (-70943010843553) box36653_7_gram417 box36653_7_gram422
private theorem box36653_7_gram416_checked : box36653_7_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram415_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram416_run box36653_7_gram416_left_eq box36653_7_gram416_right_eq box36653_7_gram417_checked box36653_7_gram422_checked

private def box36653_7_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram415_right.bind (run row36653Orientation.signs 8 0xa38443805410a643405143805320541040515410321040833180))).map Grid.toRows)
private def box36653_7_gram425_run0 : Option (Grid 11) := box36653_7_gram425_run0Rows.map Grid.ofRows
private theorem box36653_7_gram425_run0_eq : (box36653_7_gram415_right.bind (run row36653Orientation.signs 8 0xa38443805410a643405143805320541040515410321040833180)) = box36653_7_gram425_run0 := by decide +kernel

private def box36653_7_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram425_run0.bind (run row36653Orientation.signs 5 0xa38443805410a6434051))).map Grid.toRows)
private def box36653_7_gram425_run8 : Option (Grid 11) := box36653_7_gram425_run8Rows.map Grid.ofRows
private theorem box36653_7_gram425_run8_eq : (box36653_7_gram425_run0.bind (run row36653Orientation.signs 5 0xa38443805410a6434051)) = box36653_7_gram425_run8 := by decide +kernel

private theorem box36653_7_gram425_run : box36653_7_gram415_right.bind (run row36653Orientation.signs 13 0xa38443805410a643405143805320541040515410321040833180) = box36653_7_gram425_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa38443805410a643405143805320541040515410321040833180 box36653_7_gram425_run0_eq (box36653_7_gram425_run8_eq)

private def box36653_7_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram425_run8 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram425_left : Option (Grid 11) := box36653_7_gram425_leftRows.map Grid.ofRows
private theorem box36653_7_gram425_left_eq : splitChild? row36653Orientation.signs box36653_7_gram425_run8 0 0 5 8 (-70943010843553) false = box36653_7_gram425_left := by decide +kernel

private def box36653_7_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram425_run8 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram425_right : Option (Grid 11) := box36653_7_gram425_rightRows.map Grid.ofRows
private theorem box36653_7_gram425_right_eq : splitChild? row36653Orientation.signs box36653_7_gram425_run8 0 0 5 8 (-70943010843553) true = box36653_7_gram425_right := by decide +kernel

private def box36653_7_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram425_left.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652053a8a35440636052405154315320321065a853a831808150))).map Grid.toRows)
private def box36653_7_gram426_run0 : Option (Grid 11) := box36653_7_gram426_run0Rows.map Grid.ofRows
private theorem box36653_7_gram426_run0_eq : (box36653_7_gram425_left.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652053a8a35440636052405154315320321065a853a831808150)) = box36653_7_gram426_run0 := by decide +kernel

private def box36653_7_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram426_run0.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652053a8a35440636052))).map Grid.toRows)
private def box36653_7_gram426_run8 : Option (Grid 11) := box36653_7_gram426_run8Rows.map Grid.ofRows
private theorem box36653_7_gram426_run8_eq : (box36653_7_gram426_run0.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052543143805360652053a8a35440636052)) = box36653_7_gram426_run8 := by decide +kernel

private def box36653_7_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram426_run8.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052))).map Grid.toRows)
private def box36653_7_gram426_run16 : Option (Grid 11) := box36653_7_gram426_run16Rows.map Grid.ofRows
private theorem box36653_7_gram426_run16_eq : (box36653_7_gram426_run8.bind (run row36653Orientation.signs 8 0x4086406360524051543165306430652053a8a35465436052)) = box36653_7_gram426_run16 := by decide +kernel

private def box36653_7_gram426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram426_run16.bind (run row36653Orientation.signs 4 0x4086406360524051))).map Grid.toRows)
private def box36653_7_gram426_run24 : Option (Grid 11) := box36653_7_gram426_run24Rows.map Grid.ofRows
private theorem box36653_7_gram426_run24_eq : (box36653_7_gram426_run16.bind (run row36653Orientation.signs 4 0x4086406360524051)) = box36653_7_gram426_run24 := by decide +kernel

private theorem box36653_7_gram426_run : box36653_7_gram425_left.bind (run row36653Orientation.signs 28 0x4086406360524051543165306430652053a8a35465436052543143805360652053a8a35440636052405154315320321065a853a831808150) = box36653_7_gram426_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x4086406360524051543165306430652053a8a35465436052543143805360652053a8a35440636052405154315320321065a853a831808150 box36653_7_gram426_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x4086406360524051543165306430652053a8a35465436052543143805360652053a8a35440636052 box36653_7_gram426_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x4086406360524051543165306430652053a8a35465436052 box36653_7_gram426_run16_eq (box36653_7_gram426_run24_eq)))

def box36653_7_gram426 : Tree 11 := .close 28 0x4086406360524051543165306430652053a8a35465436052543143805360652053a8a35440636052405154315320321065a853a831808150
private theorem box36653_7_gram426_checked : box36653_7_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram425_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram426_run (by decide +kernel)

private def box36653_7_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram425_right.bind (run row36653Orientation.signs 8 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a354654354315380536065206052652053a8a3546543605254314380534065434051543153a8))).map Grid.toRows)
private def box36653_7_gram427_run0 : Option (Grid 11) := box36653_7_gram427_run0Rows.map Grid.ofRows
private theorem box36653_7_gram427_run0_eq : (box36653_7_gram425_right.bind (run row36653Orientation.signs 8 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a354654354315380536065206052652053a8a3546543605254314380534065434051543153a8)) = box36653_7_gram427_run0 := by decide +kernel

private def box36653_7_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram427_run0.bind (run row36653Orientation.signs 8 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a354654354315380536065206052652053a8a3546543))).map Grid.toRows)
private def box36653_7_gram427_run8 : Option (Grid 11) := box36653_7_gram427_run8Rows.map Grid.ofRows
private theorem box36653_7_gram427_run8_eq : (box36653_7_gram427_run0.bind (run row36653Orientation.signs 8 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a354654354315380536065206052652053a8a3546543)) = box36653_7_gram427_run8 := by decide +kernel

private def box36653_7_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram427_run8.bind (run row36653Orientation.signs 8 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a35465435431))).map Grid.toRows)
private def box36653_7_gram427_run16 : Option (Grid 11) := box36653_7_gram427_run16Rows.map Grid.ofRows
private theorem box36653_7_gram427_run16_eq : (box36653_7_gram427_run8.bind (run row36653Orientation.signs 8 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a35465435431)) = box36653_7_gram427_run16 := by decide +kernel

private def box36653_7_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram427_run16.bind (run row36653Orientation.signs 8 0x1054508354634063605240516531543153804380315065206184508340636453))).map Grid.toRows)
private def box36653_7_gram427_run24 : Option (Grid 11) := box36653_7_gram427_run24Rows.map Grid.ofRows
private theorem box36653_7_gram427_run24_eq : (box36653_7_gram427_run16.bind (run row36653Orientation.signs 8 0x1054508354634063605240516531543153804380315065206184508340636453)) = box36653_7_gram427_run24 := by decide +kernel

private def box36653_7_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram427_run24.bind (run row36653Orientation.signs 8 0x10545083546340636052405165315431))).map Grid.toRows)
private def box36653_7_gram427_run32 : Option (Grid 11) := box36653_7_gram427_run32Rows.map Grid.ofRows
private theorem box36653_7_gram427_run32_eq : (box36653_7_gram427_run24.bind (run row36653Orientation.signs 8 0x10545083546340636052405165315431)) = box36653_7_gram427_run32 := by decide +kernel

private theorem box36653_7_gram427_run : box36653_7_gram425_right.bind (run row36653Orientation.signs 40 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a354654354315380536065206052652053a8a3546543605254314380534065434051543153a8) = box36653_7_gram427_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a354654354315380536065206052652053a8a3546543605254314380534065434051543153a8 box36653_7_gram427_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a354654354315380536065206052652053a8a3546543 box36653_7_gram427_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a35465435431 box36653_7_gram427_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x1054508354634063605240516531543153804380315065206184508340636453 box36653_7_gram427_run24_eq (box36653_7_gram427_run32_eq))))

def box36653_7_gram427 : Tree 11 := .close 40 0x1054508354634063605240516531543153804380315065206184508340636453815380536052612053a8a354654354315380536065206052652053a8a3546543605254314380534065434051543153a8
private theorem box36653_7_gram427_checked : box36653_7_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram425_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram427_run (by decide +kernel)

def box36653_7_gram425 : Tree 11 := .split 13 0xa38443805410a643405143805320541040515410321040833180 5 8 (-70943010843553) box36653_7_gram426 box36653_7_gram427
private theorem box36653_7_gram425_checked : box36653_7_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram415_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram425_run box36653_7_gram425_left_eq box36653_7_gram425_right_eq box36653_7_gram426_checked box36653_7_gram427_checked

def box36653_7_gram415 : Tree 11 := .split 1 0x2150 0 8 (121628468289456) box36653_7_gram416 box36653_7_gram425
private theorem box36653_7_gram415_checked : box36653_7_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram414_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram415_run box36653_7_gram415_left_eq box36653_7_gram415_right_eq box36653_7_gram416_checked box36653_7_gram425_checked

private def box36653_7_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram414_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram428_run0 : Option (Grid 11) := box36653_7_gram428_run0Rows.map Grid.ofRows
private theorem box36653_7_gram428_run0_eq : (box36653_7_gram414_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram428_run0 := by decide +kernel

private theorem box36653_7_gram428_run : box36653_7_gram414_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram428_run0 :=
  box36653_7_gram428_run0_eq

private def box36653_7_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram428_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram428_left : Option (Grid 11) := box36653_7_gram428_leftRows.map Grid.ofRows
private theorem box36653_7_gram428_left_eq : splitChild? row36653Orientation.signs box36653_7_gram428_run0 0 0 0 8 (121628468289456) false = box36653_7_gram428_left := by decide +kernel

private def box36653_7_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram428_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram428_right : Option (Grid 11) := box36653_7_gram428_rightRows.map Grid.ofRows
private theorem box36653_7_gram428_right_eq : splitChild? row36653Orientation.signs box36653_7_gram428_run0 0 0 0 8 (121628468289456) true = box36653_7_gram428_right := by decide +kernel

private theorem box36653_7_gram429_run : box36653_7_gram428_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram428_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram428_left

private def box36653_7_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram428_left 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram429_left : Option (Grid 11) := box36653_7_gram429_leftRows.map Grid.ofRows
private theorem box36653_7_gram429_left_eq : splitChild? row36653Orientation.signs box36653_7_gram428_left 0 0 5 8 (-70943010843553) false = box36653_7_gram429_left := by decide +kernel

private def box36653_7_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram428_left 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram429_right : Option (Grid 11) := box36653_7_gram429_rightRows.map Grid.ofRows
private theorem box36653_7_gram429_right_eq : splitChild? row36653Orientation.signs box36653_7_gram428_left 0 0 5 8 (-70943010843553) true = box36653_7_gram429_right := by decide +kernel

private theorem box36653_7_gram430_run : box36653_7_gram429_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram429_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram429_left

private def box36653_7_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram429_left 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram430_left : Option (Grid 11) := box36653_7_gram430_leftRows.map Grid.ofRows
private theorem box36653_7_gram430_left_eq : splitChild? row36653Orientation.signs box36653_7_gram429_left 0 0 0 5 (184985290096838) false = box36653_7_gram430_left := by decide +kernel

private def box36653_7_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram429_left 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram430_right : Option (Grid 11) := box36653_7_gram430_rightRows.map Grid.ofRows
private theorem box36653_7_gram430_right_eq : splitChild? row36653Orientation.signs box36653_7_gram429_left 0 0 0 5 (184985290096838) true = box36653_7_gram430_right := by decide +kernel

private def box36653_7_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram430_left.bind (run row36653Orientation.signs 8 0x53206120618464836032438032104251318081502150))).map Grid.toRows)
private def box36653_7_gram431_run0 : Option (Grid 11) := box36653_7_gram431_run0Rows.map Grid.ofRows
private theorem box36653_7_gram431_run0_eq : (box36653_7_gram430_left.bind (run row36653Orientation.signs 8 0x53206120618464836032438032104251318081502150)) = box36653_7_gram431_run0 := by decide +kernel

private def box36653_7_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram431_run0.bind (run row36653Orientation.signs 3 0x532061206184))).map Grid.toRows)
private def box36653_7_gram431_run8 : Option (Grid 11) := box36653_7_gram431_run8Rows.map Grid.ofRows
private theorem box36653_7_gram431_run8_eq : (box36653_7_gram431_run0.bind (run row36653Orientation.signs 3 0x532061206184)) = box36653_7_gram431_run8 := by decide +kernel

private theorem box36653_7_gram431_run : box36653_7_gram430_left.bind (run row36653Orientation.signs 11 0x53206120618464836032438032104251318081502150) = box36653_7_gram431_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53206120618464836032438032104251318081502150 box36653_7_gram431_run0_eq (box36653_7_gram431_run8_eq)

private def box36653_7_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram431_run8 0 0 0 8 (108957103927980) false).map Grid.toRows)
private def box36653_7_gram431_left : Option (Grid 11) := box36653_7_gram431_leftRows.map Grid.ofRows
private theorem box36653_7_gram431_left_eq : splitChild? row36653Orientation.signs box36653_7_gram431_run8 0 0 0 8 (108957103927980) false = box36653_7_gram431_left := by decide +kernel

private def box36653_7_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram431_run8 0 0 0 8 (108957103927980) true).map Grid.toRows)
private def box36653_7_gram431_right : Option (Grid 11) := box36653_7_gram431_rightRows.map Grid.ofRows
private theorem box36653_7_gram431_right_eq : splitChild? row36653Orientation.signs box36653_7_gram431_run8 0 0 0 8 (108957103927980) true = box36653_7_gram431_right := by decide +kernel

private def box36653_7_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram431_left.bind (run row36653Orientation.signs 8 0x615361436582314282414231432153a84286a3846184643153804380318082508150))).map Grid.toRows)
private def box36653_7_gram432_run0 : Option (Grid 11) := box36653_7_gram432_run0Rows.map Grid.ofRows
private theorem box36653_7_gram432_run0_eq : (box36653_7_gram431_left.bind (run row36653Orientation.signs 8 0x615361436582314282414231432153a84286a3846184643153804380318082508150)) = box36653_7_gram432_run0 := by decide +kernel

private def box36653_7_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram432_run0.bind (run row36653Orientation.signs 8 0x615361436582314282414231432153a84286))).map Grid.toRows)
private def box36653_7_gram432_run8 : Option (Grid 11) := box36653_7_gram432_run8Rows.map Grid.ofRows
private theorem box36653_7_gram432_run8_eq : (box36653_7_gram432_run0.bind (run row36653Orientation.signs 8 0x615361436582314282414231432153a84286)) = box36653_7_gram432_run8 := by decide +kernel

private def box36653_7_gram432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram432_run8.bind (run row36653Orientation.signs 1 0x6153))).map Grid.toRows)
private def box36653_7_gram432_run16 : Option (Grid 11) := box36653_7_gram432_run16Rows.map Grid.ofRows
private theorem box36653_7_gram432_run16_eq : (box36653_7_gram432_run8.bind (run row36653Orientation.signs 1 0x6153)) = box36653_7_gram432_run16 := by decide +kernel

private theorem box36653_7_gram432_run : box36653_7_gram431_left.bind (run row36653Orientation.signs 17 0x615361436582314282414231432153a84286a3846184643153804380318082508150) = box36653_7_gram432_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x615361436582314282414231432153a84286a3846184643153804380318082508150 box36653_7_gram432_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x615361436582314282414231432153a84286 box36653_7_gram432_run8_eq (box36653_7_gram432_run16_eq))

def box36653_7_gram432 : Tree 11 := .close 17 0x615361436582314282414231432153a84286a3846184643153804380318082508150
private theorem box36653_7_gram432_checked : box36653_7_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram431_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram432_run (by decide +kernel)

private def box36653_7_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram431_right.bind (run row36653Orientation.signs 8 0x50424051543142314321438053a842864085a354405164315431548053804380318082508150))).map Grid.toRows)
private def box36653_7_gram433_run0 : Option (Grid 11) := box36653_7_gram433_run0Rows.map Grid.ofRows
private theorem box36653_7_gram433_run0_eq : (box36653_7_gram431_right.bind (run row36653Orientation.signs 8 0x50424051543142314321438053a842864085a354405164315431548053804380318082508150)) = box36653_7_gram433_run0 := by decide +kernel

private def box36653_7_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram433_run0.bind (run row36653Orientation.signs 8 0x50424051543142314321438053a842864085a3544051))).map Grid.toRows)
private def box36653_7_gram433_run8 : Option (Grid 11) := box36653_7_gram433_run8Rows.map Grid.ofRows
private theorem box36653_7_gram433_run8_eq : (box36653_7_gram433_run0.bind (run row36653Orientation.signs 8 0x50424051543142314321438053a842864085a3544051)) = box36653_7_gram433_run8 := by decide +kernel

private def box36653_7_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram433_run8.bind (run row36653Orientation.signs 3 0x504240515431))).map Grid.toRows)
private def box36653_7_gram433_run16 : Option (Grid 11) := box36653_7_gram433_run16Rows.map Grid.ofRows
private theorem box36653_7_gram433_run16_eq : (box36653_7_gram433_run8.bind (run row36653Orientation.signs 3 0x504240515431)) = box36653_7_gram433_run16 := by decide +kernel

private theorem box36653_7_gram433_run : box36653_7_gram431_right.bind (run row36653Orientation.signs 19 0x50424051543142314321438053a842864085a354405164315431548053804380318082508150) = box36653_7_gram433_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x50424051543142314321438053a842864085a354405164315431548053804380318082508150 box36653_7_gram433_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x50424051543142314321438053a842864085a3544051 box36653_7_gram433_run8_eq (box36653_7_gram433_run16_eq))

def box36653_7_gram433 : Tree 11 := .close 19 0x50424051543142314321438053a842864085a354405164315431548053804380318082508150
private theorem box36653_7_gram433_checked : box36653_7_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram431_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram433_run (by decide +kernel)

def box36653_7_gram431 : Tree 11 := .split 11 0x53206120618464836032438032104251318081502150 0 8 (108957103927980) box36653_7_gram432 box36653_7_gram433
private theorem box36653_7_gram431_checked : box36653_7_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram430_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram431_run box36653_7_gram431_left_eq box36653_7_gram431_right_eq box36653_7_gram432_checked box36653_7_gram433_checked

private def box36653_7_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram430_right.bind (run row36653Orientation.signs 8 0x40515480652053206120312032606032405154803210318081502150))).map Grid.toRows)
private def box36653_7_gram434_run0 : Option (Grid 11) := box36653_7_gram434_run0Rows.map Grid.ofRows
private theorem box36653_7_gram434_run0_eq : (box36653_7_gram430_right.bind (run row36653Orientation.signs 8 0x40515480652053206120312032606032405154803210318081502150)) = box36653_7_gram434_run0 := by decide +kernel

private def box36653_7_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram434_run0.bind (run row36653Orientation.signs 6 0x405154806520532061203120))).map Grid.toRows)
private def box36653_7_gram434_run8 : Option (Grid 11) := box36653_7_gram434_run8Rows.map Grid.ofRows
private theorem box36653_7_gram434_run8_eq : (box36653_7_gram434_run0.bind (run row36653Orientation.signs 6 0x405154806520532061203120)) = box36653_7_gram434_run8 := by decide +kernel

private theorem box36653_7_gram434_run : box36653_7_gram430_right.bind (run row36653Orientation.signs 14 0x40515480652053206120312032606032405154803210318081502150) = box36653_7_gram434_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40515480652053206120312032606032405154803210318081502150 box36653_7_gram434_run0_eq (box36653_7_gram434_run8_eq)

private def box36653_7_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram434_run8 0 0 0 8 (108957103927980) false).map Grid.toRows)
private def box36653_7_gram434_left : Option (Grid 11) := box36653_7_gram434_leftRows.map Grid.ofRows
private theorem box36653_7_gram434_left_eq : splitChild? row36653Orientation.signs box36653_7_gram434_run8 0 0 0 8 (108957103927980) false = box36653_7_gram434_left := by decide +kernel

private def box36653_7_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram434_run8 0 0 0 8 (108957103927980) true).map Grid.toRows)
private def box36653_7_gram434_right : Option (Grid 11) := box36653_7_gram434_rightRows.map Grid.ofRows
private theorem box36653_7_gram434_right_eq : splitChild? row36653Orientation.signs box36653_7_gram434_run8 0 0 0 8 (108957103927980) true = box36653_7_gram434_right := by decide +kernel

private def box36653_7_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram434_left.bind (run row36653Orientation.signs 8 0x408660844063645360526531543153a86184a3546453405154315380438031808150))).map Grid.toRows)
private def box36653_7_gram435_run0 : Option (Grid 11) := box36653_7_gram435_run0Rows.map Grid.ofRows
private theorem box36653_7_gram435_run0_eq : (box36653_7_gram434_left.bind (run row36653Orientation.signs 8 0x408660844063645360526531543153a86184a3546453405154315380438031808150)) = box36653_7_gram435_run0 := by decide +kernel

private def box36653_7_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram435_run0.bind (run row36653Orientation.signs 8 0x408660844063645360526531543153a86184))).map Grid.toRows)
private def box36653_7_gram435_run8 : Option (Grid 11) := box36653_7_gram435_run8Rows.map Grid.ofRows
private theorem box36653_7_gram435_run8_eq : (box36653_7_gram435_run0.bind (run row36653Orientation.signs 8 0x408660844063645360526531543153a86184)) = box36653_7_gram435_run8 := by decide +kernel

private def box36653_7_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram435_run8.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_7_gram435_run16 : Option (Grid 11) := box36653_7_gram435_run16Rows.map Grid.ofRows
private theorem box36653_7_gram435_run16_eq : (box36653_7_gram435_run8.bind (run row36653Orientation.signs 1 0x4086)) = box36653_7_gram435_run16 := by decide +kernel

private theorem box36653_7_gram435_run : box36653_7_gram434_left.bind (run row36653Orientation.signs 17 0x408660844063645360526531543153a86184a3546453405154315380438031808150) = box36653_7_gram435_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x408660844063645360526531543153a86184a3546453405154315380438031808150 box36653_7_gram435_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x408660844063645360526531543153a86184 box36653_7_gram435_run8_eq (box36653_7_gram435_run16_eq))

def box36653_7_gram435 : Tree 11 := .close 17 0x408660844063645360526531543153a86184a3546453405154315380438031808150
private theorem box36653_7_gram435_checked : box36653_7_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram434_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram435_run (by decide +kernel)

private def box36653_7_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram434_right.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380652053206120321053a840856184a3546453605240515431658053804380318081508130))).map Grid.toRows)
private def box36653_7_gram436_run0 : Option (Grid 11) := box36653_7_gram436_run0Rows.map Grid.ofRows
private theorem box36653_7_gram436_run0_eq : (box36653_7_gram434_right.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380652053206120321053a840856184a3546453605240515431658053804380318081508130)) = box36653_7_gram436_run0 := by decide +kernel

private def box36653_7_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram436_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380652053206120321053a840856184a35464536052))).map Grid.toRows)
private def box36653_7_gram436_run8 : Option (Grid 11) := box36653_7_gram436_run8Rows.map Grid.ofRows
private theorem box36653_7_gram436_run8_eq : (box36653_7_gram436_run0.bind (run row36653Orientation.signs 8 0x60844063645360524051653154314380652053206120321053a840856184a35464536052)) = box36653_7_gram436_run8 := by decide +kernel

private def box36653_7_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram436_run8.bind (run row36653Orientation.signs 8 0x6084406364536052405165315431438065205320))).map Grid.toRows)
private def box36653_7_gram436_run16 : Option (Grid 11) := box36653_7_gram436_run16Rows.map Grid.ofRows
private theorem box36653_7_gram436_run16_eq : (box36653_7_gram436_run8.bind (run row36653Orientation.signs 8 0x6084406364536052405165315431438065205320)) = box36653_7_gram436_run16 := by decide +kernel

private def box36653_7_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram436_run16.bind (run row36653Orientation.signs 2 0x60844063))).map Grid.toRows)
private def box36653_7_gram436_run24 : Option (Grid 11) := box36653_7_gram436_run24Rows.map Grid.ofRows
private theorem box36653_7_gram436_run24_eq : (box36653_7_gram436_run16.bind (run row36653Orientation.signs 2 0x60844063)) = box36653_7_gram436_run24 := by decide +kernel

private theorem box36653_7_gram436_run : box36653_7_gram434_right.bind (run row36653Orientation.signs 26 0x60844063645360524051653154314380652053206120321053a840856184a3546453605240515431658053804380318081508130) = box36653_7_gram436_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x60844063645360524051653154314380652053206120321053a840856184a3546453605240515431658053804380318081508130 box36653_7_gram436_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x60844063645360524051653154314380652053206120321053a840856184a35464536052 box36653_7_gram436_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6084406364536052405165315431438065205320 box36653_7_gram436_run16_eq (box36653_7_gram436_run24_eq)))

def box36653_7_gram436 : Tree 11 := .close 26 0x60844063645360524051653154314380652053206120321053a840856184a3546453605240515431658053804380318081508130
private theorem box36653_7_gram436_checked : box36653_7_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram434_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram436_run (by decide +kernel)

def box36653_7_gram434 : Tree 11 := .split 14 0x40515480652053206120312032606032405154803210318081502150 0 8 (108957103927980) box36653_7_gram435 box36653_7_gram436
private theorem box36653_7_gram434_checked : box36653_7_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram430_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram434_run box36653_7_gram434_left_eq box36653_7_gram434_right_eq box36653_7_gram435_checked box36653_7_gram436_checked

def box36653_7_gram430 : Tree 11 := .split 0 0x0 0 5 (184985290096838) box36653_7_gram431 box36653_7_gram434
private theorem box36653_7_gram430_checked : box36653_7_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram429_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram430_run box36653_7_gram430_left_eq box36653_7_gram430_right_eq box36653_7_gram431_checked box36653_7_gram434_checked

private theorem box36653_7_gram437_run : box36653_7_gram429_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram429_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram429_right

private def box36653_7_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram429_right 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram437_left : Option (Grid 11) := box36653_7_gram437_leftRows.map Grid.ofRows
private theorem box36653_7_gram437_left_eq : splitChild? row36653Orientation.signs box36653_7_gram429_right 0 0 0 5 (184985290096838) false = box36653_7_gram437_left := by decide +kernel

private def box36653_7_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram429_right 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram437_right : Option (Grid 11) := box36653_7_gram437_rightRows.map Grid.ofRows
private theorem box36653_7_gram437_right_eq : splitChild? row36653Orientation.signs box36653_7_gram429_right 0 0 0 5 (184985290096838) true = box36653_7_gram437_right := by decide +kernel

private def box36653_7_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram437_left.bind (run row36653Orientation.signs 8 0x405153a8a38454a1438053104210a1854051318081502150))).map Grid.toRows)
private def box36653_7_gram438_run0 : Option (Grid 11) := box36653_7_gram438_run0Rows.map Grid.ofRows
private theorem box36653_7_gram438_run0_eq : (box36653_7_gram437_left.bind (run row36653Orientation.signs 8 0x405153a8a38454a1438053104210a1854051318081502150)) = box36653_7_gram438_run0 := by decide +kernel

private def box36653_7_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram438_run0.bind (run row36653Orientation.signs 4 0x405153a8a38454a1))).map Grid.toRows)
private def box36653_7_gram438_run8 : Option (Grid 11) := box36653_7_gram438_run8Rows.map Grid.ofRows
private theorem box36653_7_gram438_run8_eq : (box36653_7_gram438_run0.bind (run row36653Orientation.signs 4 0x405153a8a38454a1)) = box36653_7_gram438_run8 := by decide +kernel

private theorem box36653_7_gram438_run : box36653_7_gram437_left.bind (run row36653Orientation.signs 12 0x405153a8a38454a1438053104210a1854051318081502150) = box36653_7_gram438_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x405153a8a38454a1438053104210a1854051318081502150 box36653_7_gram438_run0_eq (box36653_7_gram438_run8_eq)

private def box36653_7_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram438_run8 0 0 5 8 (-58271646482077) false).map Grid.toRows)
private def box36653_7_gram438_left : Option (Grid 11) := box36653_7_gram438_leftRows.map Grid.ofRows
private theorem box36653_7_gram438_left_eq : splitChild? row36653Orientation.signs box36653_7_gram438_run8 0 0 5 8 (-58271646482077) false = box36653_7_gram438_left := by decide +kernel

private def box36653_7_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram438_run8 0 0 5 8 (-58271646482077) true).map Grid.toRows)
private def box36653_7_gram438_right : Option (Grid 11) := box36653_7_gram438_rightRows.map Grid.ofRows
private theorem box36653_7_gram438_right_eq : splitChild? row36653Orientation.signs box36653_7_gram438_run8 0 0 5 8 (-58271646482077) true = box36653_7_gram438_right := by decide +kernel

private def box36653_7_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram438_left.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_7_gram439_run0 : Option (Grid 11) := box36653_7_gram439_run0Rows.map Grid.ofRows
private theorem box36653_7_gram439_run0_eq : (box36653_7_gram438_left.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a085a052a2858250)) = box36653_7_gram439_run0 := by decide +kernel

private theorem box36653_7_gram439_run : box36653_7_gram438_left.bind (run row36653Orientation.signs 8 0x85a080a5a083a340a085a052a2858250) = box36653_7_gram439_run0 :=
  box36653_7_gram439_run0_eq

def box36653_7_gram439 : Tree 11 := .close 8 0x85a080a5a083a340a085a052a2858250
private theorem box36653_7_gram439_checked : box36653_7_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram438_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram439_run (by decide +kernel)

private def box36653_7_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram438_right.bind (run row36653Orientation.signs 8 0xa152a14242a1a24142314286a285a18564536582538082508150))).map Grid.toRows)
private def box36653_7_gram440_run0 : Option (Grid 11) := box36653_7_gram440_run0Rows.map Grid.ofRows
private theorem box36653_7_gram440_run0_eq : (box36653_7_gram438_right.bind (run row36653Orientation.signs 8 0xa152a14242a1a24142314286a285a18564536582538082508150)) = box36653_7_gram440_run0 := by decide +kernel

private def box36653_7_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram440_run0.bind (run row36653Orientation.signs 5 0xa152a14242a1a2414231))).map Grid.toRows)
private def box36653_7_gram440_run8 : Option (Grid 11) := box36653_7_gram440_run8Rows.map Grid.ofRows
private theorem box36653_7_gram440_run8_eq : (box36653_7_gram440_run0.bind (run row36653Orientation.signs 5 0xa152a14242a1a2414231)) = box36653_7_gram440_run8 := by decide +kernel

private theorem box36653_7_gram440_run : box36653_7_gram438_right.bind (run row36653Orientation.signs 13 0xa152a14242a1a24142314286a285a18564536582538082508150) = box36653_7_gram440_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa152a14242a1a24142314286a285a18564536582538082508150 box36653_7_gram440_run0_eq (box36653_7_gram440_run8_eq)

def box36653_7_gram440 : Tree 11 := .close 13 0xa152a14242a1a24142314286a285a18564536582538082508150
private theorem box36653_7_gram440_checked : box36653_7_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram438_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram440_run (by decide +kernel)

def box36653_7_gram438 : Tree 11 := .split 12 0x405153a8a38454a1438053104210a1854051318081502150 5 8 (-58271646482077) box36653_7_gram439 box36653_7_gram440
private theorem box36653_7_gram438_checked : box36653_7_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram437_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram438_run box36653_7_gram438_left_eq box36653_7_gram438_right_eq box36653_7_gram439_checked box36653_7_gram440_checked

private def box36653_7_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram437_right.bind (run row36653Orientation.signs 6 0x612053104210318081502150))).map Grid.toRows)
private def box36653_7_gram441_run0 : Option (Grid 11) := box36653_7_gram441_run0Rows.map Grid.ofRows
private theorem box36653_7_gram441_run0_eq : (box36653_7_gram437_right.bind (run row36653Orientation.signs 6 0x612053104210318081502150)) = box36653_7_gram441_run0 := by decide +kernel

private theorem box36653_7_gram441_run : box36653_7_gram437_right.bind (run row36653Orientation.signs 6 0x612053104210318081502150) = box36653_7_gram441_run0 :=
  box36653_7_gram441_run0_eq

private def box36653_7_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram441_run0 0 0 5 8 (-58271646482077) false).map Grid.toRows)
private def box36653_7_gram441_left : Option (Grid 11) := box36653_7_gram441_leftRows.map Grid.ofRows
private theorem box36653_7_gram441_left_eq : splitChild? row36653Orientation.signs box36653_7_gram441_run0 0 0 5 8 (-58271646482077) false = box36653_7_gram441_left := by decide +kernel

private def box36653_7_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram441_run0 0 0 5 8 (-58271646482077) true).map Grid.toRows)
private def box36653_7_gram441_right : Option (Grid 11) := box36653_7_gram441_rightRows.map Grid.ofRows
private theorem box36653_7_gram441_right_eq : splitChild? row36653Orientation.signs box36653_7_gram441_run0 0 0 5 8 (-58271646482077) true = box36653_7_gram441_right := by decide +kernel

private theorem box36653_7_gram442_run : box36653_7_gram441_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram441_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram441_left

private def box36653_7_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram441_left 0 0 0 8 (108957103927980) false).map Grid.toRows)
private def box36653_7_gram442_left : Option (Grid 11) := box36653_7_gram442_leftRows.map Grid.ofRows
private theorem box36653_7_gram442_left_eq : splitChild? row36653Orientation.signs box36653_7_gram441_left 0 0 0 8 (108957103927980) false = box36653_7_gram442_left := by decide +kernel

private def box36653_7_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram441_left 0 0 0 8 (108957103927980) true).map Grid.toRows)
private def box36653_7_gram442_right : Option (Grid 11) := box36653_7_gram442_rightRows.map Grid.ofRows
private theorem box36653_7_gram442_right_eq : splitChild? row36653Orientation.signs box36653_7_gram441_left 0 0 0 8 (108957103927980) true = box36653_7_gram442_right := by decide +kernel

private def box36653_7_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram442_left.bind (run row36653Orientation.signs 8 0x4321324042864385645365824081543153804380318082508150))).map Grid.toRows)
private def box36653_7_gram443_run0 : Option (Grid 11) := box36653_7_gram443_run0Rows.map Grid.ofRows
private theorem box36653_7_gram443_run0_eq : (box36653_7_gram442_left.bind (run row36653Orientation.signs 8 0x4321324042864385645365824081543153804380318082508150)) = box36653_7_gram443_run0 := by decide +kernel

private def box36653_7_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram443_run0.bind (run row36653Orientation.signs 5 0x43213240428643856453))).map Grid.toRows)
private def box36653_7_gram443_run8 : Option (Grid 11) := box36653_7_gram443_run8Rows.map Grid.ofRows
private theorem box36653_7_gram443_run8_eq : (box36653_7_gram443_run0.bind (run row36653Orientation.signs 5 0x43213240428643856453)) = box36653_7_gram443_run8 := by decide +kernel

private theorem box36653_7_gram443_run : box36653_7_gram442_left.bind (run row36653Orientation.signs 13 0x4321324042864385645365824081543153804380318082508150) = box36653_7_gram443_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321324042864385645365824081543153804380318082508150 box36653_7_gram443_run0_eq (box36653_7_gram443_run8_eq)

def box36653_7_gram443 : Tree 11 := .close 13 0x4321324042864385645365824081543153804380318082508150
private theorem box36653_7_gram443_checked : box36653_7_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram442_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram443_run (by decide +kernel)

private def box36653_7_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram442_right.bind (run row36653Orientation.signs 8 0x4321324042864385408564534051543153804380318082508150))).map Grid.toRows)
private def box36653_7_gram444_run0 : Option (Grid 11) := box36653_7_gram444_run0Rows.map Grid.ofRows
private theorem box36653_7_gram444_run0_eq : (box36653_7_gram442_right.bind (run row36653Orientation.signs 8 0x4321324042864385408564534051543153804380318082508150)) = box36653_7_gram444_run0 := by decide +kernel

private def box36653_7_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram444_run0.bind (run row36653Orientation.signs 5 0x43213240428643854085))).map Grid.toRows)
private def box36653_7_gram444_run8 : Option (Grid 11) := box36653_7_gram444_run8Rows.map Grid.ofRows
private theorem box36653_7_gram444_run8_eq : (box36653_7_gram444_run0.bind (run row36653Orientation.signs 5 0x43213240428643854085)) = box36653_7_gram444_run8 := by decide +kernel

private theorem box36653_7_gram444_run : box36653_7_gram442_right.bind (run row36653Orientation.signs 13 0x4321324042864385408564534051543153804380318082508150) = box36653_7_gram444_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321324042864385408564534051543153804380318082508150 box36653_7_gram444_run0_eq (box36653_7_gram444_run8_eq)

def box36653_7_gram444 : Tree 11 := .close 13 0x4321324042864385408564534051543153804380318082508150
private theorem box36653_7_gram444_checked : box36653_7_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram442_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram444_run (by decide +kernel)

def box36653_7_gram442 : Tree 11 := .split 0 0x0 0 8 (108957103927980) box36653_7_gram443 box36653_7_gram444
private theorem box36653_7_gram442_checked : box36653_7_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram441_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram442_run box36653_7_gram442_left_eq box36653_7_gram442_right_eq box36653_7_gram443_checked box36653_7_gram444_checked

private def box36653_7_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram441_right.bind (run row36653Orientation.signs 8 0x4286645353a8a3844380405154a1a1856582538082508150))).map Grid.toRows)
private def box36653_7_gram445_run0 : Option (Grid 11) := box36653_7_gram445_run0Rows.map Grid.ofRows
private theorem box36653_7_gram445_run0_eq : (box36653_7_gram441_right.bind (run row36653Orientation.signs 8 0x4286645353a8a3844380405154a1a1856582538082508150)) = box36653_7_gram445_run0 := by decide +kernel

private def box36653_7_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram445_run0.bind (run row36653Orientation.signs 4 0x4286645353a8a384))).map Grid.toRows)
private def box36653_7_gram445_run8 : Option (Grid 11) := box36653_7_gram445_run8Rows.map Grid.ofRows
private theorem box36653_7_gram445_run8_eq : (box36653_7_gram445_run0.bind (run row36653Orientation.signs 4 0x4286645353a8a384)) = box36653_7_gram445_run8 := by decide +kernel

private theorem box36653_7_gram445_run : box36653_7_gram441_right.bind (run row36653Orientation.signs 12 0x4286645353a8a3844380405154a1a1856582538082508150) = box36653_7_gram445_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x4286645353a8a3844380405154a1a1856582538082508150 box36653_7_gram445_run0_eq (box36653_7_gram445_run8_eq)

private def box36653_7_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram445_run8 0 0 0 8 (108957103927980) false).map Grid.toRows)
private def box36653_7_gram445_left : Option (Grid 11) := box36653_7_gram445_leftRows.map Grid.ofRows
private theorem box36653_7_gram445_left_eq : splitChild? row36653Orientation.signs box36653_7_gram445_run8 0 0 0 8 (108957103927980) false = box36653_7_gram445_left := by decide +kernel

private def box36653_7_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram445_run8 0 0 0 8 (108957103927980) true).map Grid.toRows)
private def box36653_7_gram445_right : Option (Grid 11) := box36653_7_gram445_rightRows.map Grid.ofRows
private theorem box36653_7_gram445_right_eq : splitChild? row36653Orientation.signs box36653_7_gram445_run8 0 0 0 8 (108957103927980) true = box36653_7_gram445_right := by decide +kernel

private def box36653_7_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram445_left.bind (run row36653Orientation.signs 8 0x4321324042866453658240814380318082508150))).map Grid.toRows)
private def box36653_7_gram446_run0 : Option (Grid 11) := box36653_7_gram446_run0Rows.map Grid.ofRows
private theorem box36653_7_gram446_run0_eq : (box36653_7_gram445_left.bind (run row36653Orientation.signs 8 0x4321324042866453658240814380318082508150)) = box36653_7_gram446_run0 := by decide +kernel

private def box36653_7_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram446_run0.bind (run row36653Orientation.signs 2 0x43213240))).map Grid.toRows)
private def box36653_7_gram446_run8 : Option (Grid 11) := box36653_7_gram446_run8Rows.map Grid.ofRows
private theorem box36653_7_gram446_run8_eq : (box36653_7_gram446_run0.bind (run row36653Orientation.signs 2 0x43213240)) = box36653_7_gram446_run8 := by decide +kernel

private theorem box36653_7_gram446_run : box36653_7_gram445_left.bind (run row36653Orientation.signs 10 0x4321324042866453658240814380318082508150) = box36653_7_gram446_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4321324042866453658240814380318082508150 box36653_7_gram446_run0_eq (box36653_7_gram446_run8_eq)

def box36653_7_gram446 : Tree 11 := .close 10 0x4321324042866453658240814380318082508150
private theorem box36653_7_gram446_checked : box36653_7_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram445_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram446_run (by decide +kernel)

private def box36653_7_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram445_right.bind (run row36653Orientation.signs 8 0x216565846184546364536153658282415431423153804380318082508150))).map Grid.toRows)
private def box36653_7_gram447_run0 : Option (Grid 11) := box36653_7_gram447_run0Rows.map Grid.ofRows
private theorem box36653_7_gram447_run0_eq : (box36653_7_gram445_right.bind (run row36653Orientation.signs 8 0x216565846184546364536153658282415431423153804380318082508150)) = box36653_7_gram447_run0 := by decide +kernel

private def box36653_7_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram447_run0.bind (run row36653Orientation.signs 7 0x2165658461845463645361536582))).map Grid.toRows)
private def box36653_7_gram447_run8 : Option (Grid 11) := box36653_7_gram447_run8Rows.map Grid.ofRows
private theorem box36653_7_gram447_run8_eq : (box36653_7_gram447_run0.bind (run row36653Orientation.signs 7 0x2165658461845463645361536582)) = box36653_7_gram447_run8 := by decide +kernel

private theorem box36653_7_gram447_run : box36653_7_gram445_right.bind (run row36653Orientation.signs 15 0x216565846184546364536153658282415431423153804380318082508150) = box36653_7_gram447_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x216565846184546364536153658282415431423153804380318082508150 box36653_7_gram447_run0_eq (box36653_7_gram447_run8_eq)

def box36653_7_gram447 : Tree 11 := .close 15 0x216565846184546364536153658282415431423153804380318082508150
private theorem box36653_7_gram447_checked : box36653_7_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram445_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram447_run (by decide +kernel)

def box36653_7_gram445 : Tree 11 := .split 12 0x4286645353a8a3844380405154a1a1856582538082508150 0 8 (108957103927980) box36653_7_gram446 box36653_7_gram447
private theorem box36653_7_gram445_checked : box36653_7_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram441_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram445_run box36653_7_gram445_left_eq box36653_7_gram445_right_eq box36653_7_gram446_checked box36653_7_gram447_checked

def box36653_7_gram441 : Tree 11 := .split 6 0x612053104210318081502150 5 8 (-58271646482077) box36653_7_gram442 box36653_7_gram445
private theorem box36653_7_gram441_checked : box36653_7_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram437_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram441_run box36653_7_gram441_left_eq box36653_7_gram441_right_eq box36653_7_gram442_checked box36653_7_gram445_checked

def box36653_7_gram437 : Tree 11 := .split 0 0x0 0 5 (184985290096838) box36653_7_gram438 box36653_7_gram441
private theorem box36653_7_gram437_checked : box36653_7_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram429_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram437_run box36653_7_gram437_left_eq box36653_7_gram437_right_eq box36653_7_gram438_checked box36653_7_gram441_checked

def box36653_7_gram429 : Tree 11 := .split 0 0x0 5 8 (-70943010843553) box36653_7_gram430 box36653_7_gram437
private theorem box36653_7_gram429_checked : box36653_7_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram428_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram429_run box36653_7_gram429_left_eq box36653_7_gram429_right_eq box36653_7_gram430_checked box36653_7_gram437_checked

private def box36653_7_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram428_right.bind (run row36653Orientation.signs 8 0x53a8a384a643438040515410405153205410321040833180))).map Grid.toRows)
private def box36653_7_gram448_run0 : Option (Grid 11) := box36653_7_gram448_run0Rows.map Grid.ofRows
private theorem box36653_7_gram448_run0_eq : (box36653_7_gram428_right.bind (run row36653Orientation.signs 8 0x53a8a384a643438040515410405153205410321040833180)) = box36653_7_gram448_run0 := by decide +kernel

private def box36653_7_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram448_run0.bind (run row36653Orientation.signs 4 0x53a8a384a6434380))).map Grid.toRows)
private def box36653_7_gram448_run8 : Option (Grid 11) := box36653_7_gram448_run8Rows.map Grid.ofRows
private theorem box36653_7_gram448_run8_eq : (box36653_7_gram448_run0.bind (run row36653Orientation.signs 4 0x53a8a384a6434380)) = box36653_7_gram448_run8 := by decide +kernel

private theorem box36653_7_gram448_run : box36653_7_gram428_right.bind (run row36653Orientation.signs 12 0x53a8a384a643438040515410405153205410321040833180) = box36653_7_gram448_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a384a643438040515410405153205410321040833180 box36653_7_gram448_run0_eq (box36653_7_gram448_run8_eq)

private def box36653_7_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram448_run8 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram448_left : Option (Grid 11) := box36653_7_gram448_leftRows.map Grid.ofRows
private theorem box36653_7_gram448_left_eq : splitChild? row36653Orientation.signs box36653_7_gram448_run8 0 0 5 8 (-70943010843553) false = box36653_7_gram448_left := by decide +kernel

private def box36653_7_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram448_run8 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram448_right : Option (Grid 11) := box36653_7_gram448_rightRows.map Grid.ofRows
private theorem box36653_7_gram448_right_eq : splitChild? row36653Orientation.signs box36653_7_gram448_run8 0 0 5 8 (-70943010843553) true = box36653_7_gram448_right := by decide +kernel

private def box36653_7_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram448_left.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a643605240515431438065205320321065a853a840856052405154316580548031808150))).map Grid.toRows)
private def box36653_7_gram449_run0 : Option (Grid 11) := box36653_7_gram449_run0Rows.map Grid.ofRows
private theorem box36653_7_gram449_run0_eq : (box36653_7_gram448_left.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a643605240515431438065205320321065a853a840856052405154316580548031808150)) = box36653_7_gram449_run0 := by decide +kernel

private def box36653_7_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram449_run0.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a643605240515431438065205320321065a853a8))).map Grid.toRows)
private def box36653_7_gram449_run8 : Option (Grid 11) := box36653_7_gram449_run8Rows.map Grid.ofRows
private theorem box36653_7_gram449_run8_eq : (box36653_7_gram449_run0.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a643605240515431438065205320321065a853a8)) = box36653_7_gram449_run8 := by decide +kernel

private def box36653_7_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram449_run8.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a6436052))).map Grid.toRows)
private def box36653_7_gram449_run16 : Option (Grid 11) := box36653_7_gram449_run16Rows.map Grid.ofRows
private theorem box36653_7_gram449_run16_eq : (box36653_7_gram449_run8.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a6436052)) = box36653_7_gram449_run16 := by decide +kernel

private def box36653_7_gram449_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram449_run16.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a3544063654360524051543143805360))).map Grid.toRows)
private def box36653_7_gram449_run24 : Option (Grid 11) := box36653_7_gram449_run24Rows.map Grid.ofRows
private theorem box36653_7_gram449_run24_eq : (box36653_7_gram449_run16.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a3544063654360524051543143805360)) = box36653_7_gram449_run24 := by decide +kernel

private def box36653_7_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram449_run24.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685))).map Grid.toRows)
private def box36653_7_gram449_run32 : Option (Grid 11) := box36653_7_gram449_run32Rows.map Grid.ofRows
private theorem box36653_7_gram449_run32_eq : (box36653_7_gram449_run24.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685)) = box36653_7_gram449_run32 := by decide +kernel

private def box36653_7_gram449_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram449_run32.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a083546365436052405154314380))).map Grid.toRows)
private def box36653_7_gram449_run40 : Option (Grid 11) := box36653_7_gram449_run40Rows.map Grid.ofRows
private theorem box36653_7_gram449_run40_eq : (box36653_7_gram449_run32.bind (run row36653Orientation.signs 8 0x541054864086648560a4a054a083546365436052405154314380)) = box36653_7_gram449_run40 := by decide +kernel

private def box36653_7_gram449_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram449_run40.bind (run row36653Orientation.signs 5 0x541054864086648560a4))).map Grid.toRows)
private def box36653_7_gram449_run48 : Option (Grid 11) := box36653_7_gram449_run48Rows.map Grid.ofRows
private theorem box36653_7_gram449_run48_eq : (box36653_7_gram449_run40.bind (run row36653Orientation.signs 5 0x541054864086648560a4)) = box36653_7_gram449_run48 := by decide +kernel

private theorem box36653_7_gram449_run : box36653_7_gram448_left.bind (run row36653Orientation.signs 53 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a643605240515431438065205320321065a853a840856052405154316580548031808150) = box36653_7_gram449_run48 :=
  run_from_eq row36653Orientation.signs 8 45 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a643605240515431438065205320321065a853a840856052405154316580548031808150 box36653_7_gram449_run0_eq (run_from_eq row36653Orientation.signs 8 37 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a643605240515431438065205320321065a853a8 box36653_7_gram449_run8_eq (run_from_eq row36653Orientation.signs 8 29 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a6436052 box36653_7_gram449_run16_eq (run_from_eq row36653Orientation.signs 8 21 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a3544063654360524051543143805360 box36653_7_gram449_run24_eq (run_from_eq row36653Orientation.signs 8 13 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685 box36653_7_gram449_run32_eq (run_from_eq row36653Orientation.signs 8 5 0x541054864086648560a4a054a083546365436052405154314380 box36653_7_gram449_run40_eq (box36653_7_gram449_run48_eq))))))

def box36653_7_gram449 : Tree 11 := .close 53 0x541054864086648560a4a054a08354636543605240515431438031805360814064306520312053a8a685a35440636543605240515431438053603260652065a853a8a3544063a643605240515431438065205320321065a853a840856052405154316580548031808150
private theorem box36653_7_gram449_checked : box36653_7_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram448_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram449_run (by decide +kernel)

private def box36653_7_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram448_right.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051543143803260652040636052652065436052405154314380652053a8a3846543605240515431438065434051543153a8))).map Grid.toRows)
private def box36653_7_gram450_run0 : Option (Grid 11) := box36653_7_gram450_run0Rows.map Grid.ofRows
private theorem box36653_7_gram450_run0_eq : (box36653_7_gram448_right.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051543143803260652040636052652065436052405154314380652053a8a3846543605240515431438065434051543153a8)) = box36653_7_gram450_run0 := by decide +kernel

private def box36653_7_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram450_run0.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051543143803260652040636052652065436052405154314380652053a8a3846543))).map Grid.toRows)
private def box36653_7_gram450_run8 : Option (Grid 11) := box36653_7_gram450_run8Rows.map Grid.ofRows
private theorem box36653_7_gram450_run8_eq : (box36653_7_gram450_run0.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051543143803260652040636052652065436052405154314380652053a8a3846543)) = box36653_7_gram450_run8 := by decide +kernel

private def box36653_7_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram450_run8.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a384406365436052405154314380326065204063605265206543))).map Grid.toRows)
private def box36653_7_gram450_run16 : Option (Grid 11) := box36653_7_gram450_run16Rows.map Grid.ofRows
private theorem box36653_7_gram450_run16_eq : (box36653_7_gram450_run8.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a384406365436052405154314380326065204063605265206543)) = box36653_7_gram450_run16 := by decide +kernel

private def box36653_7_gram450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram450_run16.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051))).map Grid.toRows)
private def box36653_7_gram450_run24 : Option (Grid 11) := box36653_7_gram450_run24Rows.map Grid.ofRows
private theorem box36653_7_gram450_run24_eq : (box36653_7_gram450_run16.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051)) = box36653_7_gram450_run24 := by decide +kernel

private def box36653_7_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram450_run24.bind (run row36653Orientation.signs 8 0x50415486648565844063605243806430652054104063654360524380536065204063654360524051543143806520))).map Grid.toRows)
private def box36653_7_gram450_run32 : Option (Grid 11) := box36653_7_gram450_run32Rows.map Grid.ofRows
private theorem box36653_7_gram450_run32_eq : (box36653_7_gram450_run24.bind (run row36653Orientation.signs 8 0x50415486648565844063605243806430652054104063654360524380536065204063654360524051543143806520)) = box36653_7_gram450_run32 := by decide +kernel

private def box36653_7_gram450_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram450_run32.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360))).map Grid.toRows)
private def box36653_7_gram450_run40 : Option (Grid 11) := box36653_7_gram450_run40Rows.map Grid.ofRows
private theorem box36653_7_gram450_run40_eq : (box36653_7_gram450_run32.bind (run row36653Orientation.signs 8 0x504154866485658440636052438064306520541040636543605243805360)) = box36653_7_gram450_run40 := by decide +kernel

private def box36653_7_gram450_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram450_run40.bind (run row36653Orientation.signs 7 0x5041548664856584406360524380))).map Grid.toRows)
private def box36653_7_gram450_run48 : Option (Grid 11) := box36653_7_gram450_run48Rows.map Grid.ofRows
private theorem box36653_7_gram450_run48_eq : (box36653_7_gram450_run40.bind (run row36653Orientation.signs 7 0x5041548664856584406360524380)) = box36653_7_gram450_run48 := by decide +kernel

private theorem box36653_7_gram450_run : box36653_7_gram448_right.bind (run row36653Orientation.signs 55 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051543143803260652040636052652065436052405154314380652053a8a3846543605240515431438065434051543153a8) = box36653_7_gram450_run48 :=
  run_from_eq row36653Orientation.signs 8 47 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051543143803260652040636052652065436052405154314380652053a8a3846543605240515431438065434051543153a8 box36653_7_gram450_run0_eq (run_from_eq row36653Orientation.signs 8 39 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051543143803260652040636052652065436052405154314380652053a8a3846543 box36653_7_gram450_run8_eq (run_from_eq row36653Orientation.signs 8 31 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a384406365436052405154314380326065204063605265206543 box36653_7_gram450_run16_eq (run_from_eq row36653Orientation.signs 8 23 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051 box36653_7_gram450_run24_eq (run_from_eq row36653Orientation.signs 8 15 0x50415486648565844063605243806430652054104063654360524380536065204063654360524051543143806520 box36653_7_gram450_run32_eq (run_from_eq row36653Orientation.signs 8 7 0x504154866485658440636052438064306520541040636543605243805360 box36653_7_gram450_run40_eq (box36653_7_gram450_run48_eq))))))

def box36653_7_gram450 : Tree 11 := .close 55 0x504154866485658440636052438064306520541040636543605243805360652040636543605240515431438065205320312053a8a3844063654360524051543143803260652040636052652065436052405154314380652053a8a3846543605240515431438065434051543153a8
private theorem box36653_7_gram450_checked : box36653_7_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram448_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram450_run (by decide +kernel)

def box36653_7_gram448 : Tree 11 := .split 12 0x53a8a384a643438040515410405153205410321040833180 5 8 (-70943010843553) box36653_7_gram449 box36653_7_gram450
private theorem box36653_7_gram448_checked : box36653_7_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram428_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram448_run box36653_7_gram448_left_eq box36653_7_gram448_right_eq box36653_7_gram449_checked box36653_7_gram450_checked

def box36653_7_gram428 : Tree 11 := .split 1 0x2150 0 8 (121628468289456) box36653_7_gram429 box36653_7_gram448
private theorem box36653_7_gram428_checked : box36653_7_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram414_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram428_run box36653_7_gram428_left_eq box36653_7_gram428_right_eq box36653_7_gram429_checked box36653_7_gram448_checked

def box36653_7_gram414 : Tree 11 := .split 0 0x0 0 5 (172313925735362) box36653_7_gram415 box36653_7_gram428
private theorem box36653_7_gram414_checked : box36653_7_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram413_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram414_run box36653_7_gram414_left_eq box36653_7_gram414_right_eq box36653_7_gram415_checked box36653_7_gram428_checked

private theorem box36653_7_gram451_run : box36653_7_gram413_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram413_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram413_right

private def box36653_7_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram413_right 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram451_left : Option (Grid 11) := box36653_7_gram451_leftRows.map Grid.ofRows
private theorem box36653_7_gram451_left_eq : splitChild? row36653Orientation.signs box36653_7_gram413_right 0 0 0 5 (172313925735362) false = box36653_7_gram451_left := by decide +kernel

private def box36653_7_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram413_right 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram451_right : Option (Grid 11) := box36653_7_gram451_rightRows.map Grid.ofRows
private theorem box36653_7_gram451_right_eq : splitChild? row36653Orientation.signs box36653_7_gram413_right 0 0 0 5 (172313925735362) true = box36653_7_gram451_right := by decide +kernel

private def box36653_7_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram451_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram452_run0 : Option (Grid 11) := box36653_7_gram452_run0Rows.map Grid.ofRows
private theorem box36653_7_gram452_run0_eq : (box36653_7_gram451_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram452_run0 := by decide +kernel

private theorem box36653_7_gram452_run : box36653_7_gram451_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram452_run0 :=
  box36653_7_gram452_run0_eq

private def box36653_7_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram452_run0 0 0 5 8 (-20257553397647) false).map Grid.toRows)
private def box36653_7_gram452_left : Option (Grid 11) := box36653_7_gram452_leftRows.map Grid.ofRows
private theorem box36653_7_gram452_left_eq : splitChild? row36653Orientation.signs box36653_7_gram452_run0 0 0 5 8 (-20257553397647) false = box36653_7_gram452_left := by decide +kernel

private def box36653_7_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram452_run0 0 0 5 8 (-20257553397647) true).map Grid.toRows)
private def box36653_7_gram452_right : Option (Grid 11) := box36653_7_gram452_rightRows.map Grid.ofRows
private theorem box36653_7_gram452_right_eq : splitChild? row36653Orientation.signs box36653_7_gram452_run0 0 0 5 8 (-20257553397647) true = box36653_7_gram452_right := by decide +kernel

private def box36653_7_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram452_left.bind (run row36653Orientation.signs 4 0x405154a1a1858150))).map Grid.toRows)
private def box36653_7_gram453_run0 : Option (Grid 11) := box36653_7_gram453_run0Rows.map Grid.ofRows
private theorem box36653_7_gram453_run0_eq : (box36653_7_gram452_left.bind (run row36653Orientation.signs 4 0x405154a1a1858150)) = box36653_7_gram453_run0 := by decide +kernel

private theorem box36653_7_gram453_run : box36653_7_gram452_left.bind (run row36653Orientation.signs 4 0x405154a1a1858150) = box36653_7_gram453_run0 :=
  box36653_7_gram453_run0_eq

private def box36653_7_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram453_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram453_left : Option (Grid 11) := box36653_7_gram453_leftRows.map Grid.ofRows
private theorem box36653_7_gram453_left_eq : splitChild? row36653Orientation.signs box36653_7_gram453_run0 0 0 0 8 (121628468289456) false = box36653_7_gram453_left := by decide +kernel

private def box36653_7_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram453_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram453_right : Option (Grid 11) := box36653_7_gram453_rightRows.map Grid.ofRows
private theorem box36653_7_gram453_right_eq : splitChild? row36653Orientation.signs box36653_7_gram453_run0 0 0 0 8 (121628468289456) true = box36653_7_gram453_right := by decide +kernel

private def box36653_7_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram453_left.bind (run row36653Orientation.signs 8 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a34053a8a384a083a052538043805310a285a3846582405154804380318082508150))).map Grid.toRows)
private def box36653_7_gram454_run0 : Option (Grid 11) := box36653_7_gram454_run0Rows.map Grid.ofRows
private theorem box36653_7_gram454_run0_eq : (box36653_7_gram453_left.bind (run row36653Orientation.signs 8 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a34053a8a384a083a052538043805310a285a3846582405154804380318082508150)) = box36653_7_gram454_run0 := by decide +kernel

private def box36653_7_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram454_run0.bind (run row36653Orientation.signs 8 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a34053a8a384a083a052538043805310a285))).map Grid.toRows)
private def box36653_7_gram454_run8 : Option (Grid 11) := box36653_7_gram454_run8Rows.map Grid.ofRows
private theorem box36653_7_gram454_run8_eq : (box36653_7_gram454_run0.bind (run row36653Orientation.signs 8 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a34053a8a384a083a052538043805310a285)) = box36653_7_gram454_run8 := by decide +kernel

private def box36653_7_gram454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram454_run8.bind (run row36653Orientation.signs 8 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a340))).map Grid.toRows)
private def box36653_7_gram454_run16 : Option (Grid 11) := box36653_7_gram454_run16Rows.map Grid.ofRows
private theorem box36653_7_gram454_run16_eq : (box36653_7_gram454_run8.bind (run row36653Orientation.signs 8 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a340)) = box36653_7_gram454_run16 := by decide +kernel

private def box36653_7_gram454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram454_run16.bind (run row36653Orientation.signs 8 0x632161502150324065204210428643856184508364536043))).map Grid.toRows)
private def box36653_7_gram454_run24 : Option (Grid 11) := box36653_7_gram454_run24Rows.map Grid.ofRows
private theorem box36653_7_gram454_run24_eq : (box36653_7_gram454_run16.bind (run row36653Orientation.signs 8 0x632161502150324065204210428643856184508364536043)) = box36653_7_gram454_run24 := by decide +kernel

private def box36653_7_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram454_run24.bind (run row36653Orientation.signs 4 0x6321615021503240))).map Grid.toRows)
private def box36653_7_gram454_run32 : Option (Grid 11) := box36653_7_gram454_run32Rows.map Grid.ofRows
private theorem box36653_7_gram454_run32_eq : (box36653_7_gram454_run24.bind (run row36653Orientation.signs 4 0x6321615021503240)) = box36653_7_gram454_run32 := by decide +kernel

private theorem box36653_7_gram454_run : box36653_7_gram453_left.bind (run row36653Orientation.signs 36 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a34053a8a384a083a052538043805310a285a3846582405154804380318082508150) = box36653_7_gram454_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a34053a8a384a083a052538043805310a285a3846582405154804380318082508150 box36653_7_gram454_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a34053a8a384a083a052538043805310a285 box36653_7_gram454_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a340 box36653_7_gram454_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x632161502150324065204210428643856184508364536043 box36653_7_gram454_run24_eq (box36653_7_gram454_run32_eq))))

def box36653_7_gram454 : Tree 11 := .close 36 0x63216150215032406520421042864385618450836453604360524051543154a053a8a0836543a34053a8a384a083a052538043805310a285a3846582405154804380318082508150
private theorem box36653_7_gram454_checked : box36653_7_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram453_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram454_run (by decide +kernel)

private def box36653_7_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram453_right.bind (run row36653Orientation.signs 8 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a84385a3845380438061205410531053a8a3846083408365824380318082508150))).map Grid.toRows)
private def box36653_7_gram455_run0 : Option (Grid 11) := box36653_7_gram455_run0Rows.map Grid.ofRows
private theorem box36653_7_gram455_run0_eq : (box36653_7_gram453_right.bind (run row36653Orientation.signs 8 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a84385a3845380438061205410531053a8a3846083408365824380318082508150)) = box36653_7_gram455_run0 := by decide +kernel

private def box36653_7_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram455_run0.bind (run row36653Orientation.signs 8 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a84385a3845380438061205410531053a8))).map Grid.toRows)
private def box36653_7_gram455_run8 : Option (Grid 11) := box36653_7_gram455_run8Rows.map Grid.ofRows
private theorem box36653_7_gram455_run8_eq : (box36653_7_gram455_run0.bind (run row36653Orientation.signs 8 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a84385a3845380438061205410531053a8)) = box36653_7_gram455_run8 := by decide +kernel

private def box36653_7_gram455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram455_run8.bind (run row36653Orientation.signs 8 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a8))).map Grid.toRows)
private def box36653_7_gram455_run16 : Option (Grid 11) := box36653_7_gram455_run16Rows.map Grid.ofRows
private theorem box36653_7_gram455_run16_eq : (box36653_7_gram455_run8.bind (run row36653Orientation.signs 8 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a8)) = box36653_7_gram455_run16 := by decide +kernel

private def box36653_7_gram455_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram455_run16.bind (run row36653Orientation.signs 8 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431))).map Grid.toRows)
private def box36653_7_gram455_run24 : Option (Grid 11) := box36653_7_gram455_run24Rows.map Grid.ofRows
private theorem box36653_7_gram455_run24_eq : (box36653_7_gram455_run16.bind (run row36653Orientation.signs 8 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431)) = box36653_7_gram455_run24 := by decide +kernel

private def box36653_7_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram455_run24.bind (run row36653Orientation.signs 8 0x403242514051324154314321548031803260316081502150428643858265))).map Grid.toRows)
private def box36653_7_gram455_run32 : Option (Grid 11) := box36653_7_gram455_run32Rows.map Grid.ofRows
private theorem box36653_7_gram455_run32_eq : (box36653_7_gram455_run24.bind (run row36653Orientation.signs 8 0x403242514051324154314321548031803260316081502150428643858265)) = box36653_7_gram455_run32 := by decide +kernel

private def box36653_7_gram455_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram455_run32.bind (run row36653Orientation.signs 7 0x4032425140513241543143215480))).map Grid.toRows)
private def box36653_7_gram455_run40 : Option (Grid 11) := box36653_7_gram455_run40Rows.map Grid.ofRows
private theorem box36653_7_gram455_run40_eq : (box36653_7_gram455_run32.bind (run row36653Orientation.signs 7 0x4032425140513241543143215480)) = box36653_7_gram455_run40 := by decide +kernel

private theorem box36653_7_gram455_run : box36653_7_gram453_right.bind (run row36653Orientation.signs 47 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a84385a3845380438061205410531053a8a3846083408365824380318082508150) = box36653_7_gram455_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a84385a3845380438061205410531053a8a3846083408365824380318082508150 box36653_7_gram455_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a84385a3845380438061205410531053a8 box36653_7_gram455_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a8 box36653_7_gram455_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431 box36653_7_gram455_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x403242514051324154314321548031803260316081502150428643858265 box36653_7_gram455_run32_eq (box36653_7_gram455_run40_eq)))))

def box36653_7_gram455 : Tree 11 := .close 47 0x40324251405132415431432154803180326031608150215042864385826550834063645365436143605265315431421053a843856184a3546453543153a84385a3845380438061205410531053a8a3846083408365824380318082508150
private theorem box36653_7_gram455_checked : box36653_7_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram453_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram455_run (by decide +kernel)

def box36653_7_gram453 : Tree 11 := .split 4 0x405154a1a1858150 0 8 (121628468289456) box36653_7_gram454 box36653_7_gram455
private theorem box36653_7_gram453_checked : box36653_7_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram452_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram453_run box36653_7_gram453_left_eq box36653_7_gram453_right_eq box36653_7_gram454_checked box36653_7_gram455_checked

private def box36653_7_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram452_right.bind (run row36653Orientation.signs 8 0x3261324061844263643261324380324031404286405143806430612042104385605254a1405153804380531054a853a882a5a18531846582408182508150))).map Grid.toRows)
private def box36653_7_gram456_run0 : Option (Grid 11) := box36653_7_gram456_run0Rows.map Grid.ofRows
private theorem box36653_7_gram456_run0_eq : (box36653_7_gram452_right.bind (run row36653Orientation.signs 8 0x3261324061844263643261324380324031404286405143806430612042104385605254a1405153804380531054a853a882a5a18531846582408182508150)) = box36653_7_gram456_run0 := by decide +kernel

private def box36653_7_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram456_run0.bind (run row36653Orientation.signs 8 0x3261324061844263643261324380324031404286405143806430612042104385605254a1405153804380531054a8))).map Grid.toRows)
private def box36653_7_gram456_run8 : Option (Grid 11) := box36653_7_gram456_run8Rows.map Grid.ofRows
private theorem box36653_7_gram456_run8_eq : (box36653_7_gram456_run0.bind (run row36653Orientation.signs 8 0x3261324061844263643261324380324031404286405143806430612042104385605254a1405153804380531054a8)) = box36653_7_gram456_run8 := by decide +kernel

private def box36653_7_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram456_run8.bind (run row36653Orientation.signs 8 0x326132406184426364326132438032403140428640514380643061204210))).map Grid.toRows)
private def box36653_7_gram456_run16 : Option (Grid 11) := box36653_7_gram456_run16Rows.map Grid.ofRows
private theorem box36653_7_gram456_run16_eq : (box36653_7_gram456_run8.bind (run row36653Orientation.signs 8 0x326132406184426364326132438032403140428640514380643061204210)) = box36653_7_gram456_run16 := by decide +kernel

private def box36653_7_gram456_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram456_run16.bind (run row36653Orientation.signs 7 0x3261324061844263643261324380))).map Grid.toRows)
private def box36653_7_gram456_run24 : Option (Grid 11) := box36653_7_gram456_run24Rows.map Grid.ofRows
private theorem box36653_7_gram456_run24_eq : (box36653_7_gram456_run16.bind (run row36653Orientation.signs 7 0x3261324061844263643261324380)) = box36653_7_gram456_run24 := by decide +kernel

private theorem box36653_7_gram456_run : box36653_7_gram452_right.bind (run row36653Orientation.signs 31 0x3261324061844263643261324380324031404286405143806430612042104385605254a1405153804380531054a853a882a5a18531846582408182508150) = box36653_7_gram456_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x3261324061844263643261324380324031404286405143806430612042104385605254a1405153804380531054a853a882a5a18531846582408182508150 box36653_7_gram456_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x3261324061844263643261324380324031404286405143806430612042104385605254a1405153804380531054a8 box36653_7_gram456_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x326132406184426364326132438032403140428640514380643061204210 box36653_7_gram456_run16_eq (box36653_7_gram456_run24_eq)))

def box36653_7_gram456 : Tree 11 := .close 31 0x3261324061844263643261324380324031404286405143806430612042104385605254a1405153804380531054a853a882a5a18531846582408182508150
private theorem box36653_7_gram456_checked : box36653_7_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram452_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram456_run (by decide +kernel)

def box36653_7_gram452 : Tree 11 := .split 1 0x2150 5 8 (-20257553397647) box36653_7_gram453 box36653_7_gram456
private theorem box36653_7_gram452_checked : box36653_7_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram451_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram452_run box36653_7_gram452_left_eq box36653_7_gram452_right_eq box36653_7_gram453_checked box36653_7_gram456_checked

private def box36653_7_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram451_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram457_run0 : Option (Grid 11) := box36653_7_gram457_run0Rows.map Grid.ofRows
private theorem box36653_7_gram457_run0_eq : (box36653_7_gram451_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram457_run0 := by decide +kernel

private theorem box36653_7_gram457_run : box36653_7_gram451_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram457_run0 :=
  box36653_7_gram457_run0_eq

private def box36653_7_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram457_run0 0 0 5 8 (-20257553397647) false).map Grid.toRows)
private def box36653_7_gram457_left : Option (Grid 11) := box36653_7_gram457_leftRows.map Grid.ofRows
private theorem box36653_7_gram457_left_eq : splitChild? row36653Orientation.signs box36653_7_gram457_run0 0 0 5 8 (-20257553397647) false = box36653_7_gram457_left := by decide +kernel

private def box36653_7_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram457_run0 0 0 5 8 (-20257553397647) true).map Grid.toRows)
private def box36653_7_gram457_right : Option (Grid 11) := box36653_7_gram457_rightRows.map Grid.ofRows
private theorem box36653_7_gram457_right_eq : splitChild? row36653Orientation.signs box36653_7_gram457_run0 0 0 5 8 (-20257553397647) true = box36653_7_gram457_right := by decide +kernel

private theorem box36653_7_gram458_run : box36653_7_gram457_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram457_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram457_left

private def box36653_7_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram457_left 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram458_left : Option (Grid 11) := box36653_7_gram458_leftRows.map Grid.ofRows
private theorem box36653_7_gram458_left_eq : splitChild? row36653Orientation.signs box36653_7_gram457_left 0 0 0 8 (121628468289456) false = box36653_7_gram458_left := by decide +kernel

private def box36653_7_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram457_left 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram458_right : Option (Grid 11) := box36653_7_gram458_rightRows.map Grid.ofRows
private theorem box36653_7_gram458_right_eq : splitChild? row36653Orientation.signs box36653_7_gram457_left 0 0 0 8 (121628468289456) true = box36653_7_gram458_right := by decide +kernel

private def box36653_7_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram458_left.bind (run row36653Orientation.signs 8 0x54a143805310421053a8a185a3844081438031808150))).map Grid.toRows)
private def box36653_7_gram459_run0 : Option (Grid 11) := box36653_7_gram459_run0Rows.map Grid.ofRows
private theorem box36653_7_gram459_run0_eq : (box36653_7_gram458_left.bind (run row36653Orientation.signs 8 0x54a143805310421053a8a185a3844081438031808150)) = box36653_7_gram459_run0 := by decide +kernel

private def box36653_7_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram459_run0.bind (run row36653Orientation.signs 3 0x54a143805310))).map Grid.toRows)
private def box36653_7_gram459_run8 : Option (Grid 11) := box36653_7_gram459_run8Rows.map Grid.ofRows
private theorem box36653_7_gram459_run8_eq : (box36653_7_gram459_run0.bind (run row36653Orientation.signs 3 0x54a143805310)) = box36653_7_gram459_run8 := by decide +kernel

private theorem box36653_7_gram459_run : box36653_7_gram458_left.bind (run row36653Orientation.signs 11 0x54a143805310421053a8a185a3844081438031808150) = box36653_7_gram459_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x54a143805310421053a8a185a3844081438031808150 box36653_7_gram459_run0_eq (box36653_7_gram459_run8_eq)

private def box36653_7_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram459_run8 0 0 0 5 (184985290096838) false).map Grid.toRows)
private def box36653_7_gram459_left : Option (Grid 11) := box36653_7_gram459_leftRows.map Grid.ofRows
private theorem box36653_7_gram459_left_eq : splitChild? row36653Orientation.signs box36653_7_gram459_run8 0 0 0 5 (184985290096838) false = box36653_7_gram459_left := by decide +kernel

private def box36653_7_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram459_run8 0 0 0 5 (184985290096838) true).map Grid.toRows)
private def box36653_7_gram459_right : Option (Grid 11) := box36653_7_gram459_rightRows.map Grid.ofRows
private theorem box36653_7_gram459_right_eq : splitChild? row36653Orientation.signs box36653_7_gram459_run8 0 0 0 5 (184985290096838) true = box36653_7_gram459_right := by decide +kernel

private def box36653_7_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram459_left.bind (run row36653Orientation.signs 8 0x43213240428664536582824142314380428664536582408153803180825081502150))).map Grid.toRows)
private def box36653_7_gram460_run0 : Option (Grid 11) := box36653_7_gram460_run0Rows.map Grid.ofRows
private theorem box36653_7_gram460_run0_eq : (box36653_7_gram459_left.bind (run row36653Orientation.signs 8 0x43213240428664536582824142314380428664536582408153803180825081502150)) = box36653_7_gram460_run0 := by decide +kernel

private def box36653_7_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram460_run0.bind (run row36653Orientation.signs 8 0x432132404286645365828241423143804286))).map Grid.toRows)
private def box36653_7_gram460_run8 : Option (Grid 11) := box36653_7_gram460_run8Rows.map Grid.ofRows
private theorem box36653_7_gram460_run8_eq : (box36653_7_gram460_run0.bind (run row36653Orientation.signs 8 0x432132404286645365828241423143804286)) = box36653_7_gram460_run8 := by decide +kernel

private def box36653_7_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram460_run8.bind (run row36653Orientation.signs 1 0x4321))).map Grid.toRows)
private def box36653_7_gram460_run16 : Option (Grid 11) := box36653_7_gram460_run16Rows.map Grid.ofRows
private theorem box36653_7_gram460_run16_eq : (box36653_7_gram460_run8.bind (run row36653Orientation.signs 1 0x4321)) = box36653_7_gram460_run16 := by decide +kernel

private theorem box36653_7_gram460_run : box36653_7_gram459_left.bind (run row36653Orientation.signs 17 0x43213240428664536582824142314380428664536582408153803180825081502150) = box36653_7_gram460_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x43213240428664536582824142314380428664536582408153803180825081502150 box36653_7_gram460_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x432132404286645365828241423143804286 box36653_7_gram460_run8_eq (box36653_7_gram460_run16_eq))

def box36653_7_gram460 : Tree 11 := .close 17 0x43213240428664536582824142314380428664536582408153803180825081502150
private theorem box36653_7_gram460_checked : box36653_7_gram460.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram459_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram460_run (by decide +kernel)

private def box36653_7_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram459_right.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286645365828241423143804286a285a1856453658240814251538031808250815021505310))).map Grid.toRows)
private def box36653_7_gram461_run0 : Option (Grid 11) := box36653_7_gram461_run0Rows.map Grid.ofRows
private theorem box36653_7_gram461_run0_eq : (box36653_7_gram459_right.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286645365828241423143804286a285a1856453658240814251538031808250815021505310)) = box36653_7_gram461_run0 := by decide +kernel

private def box36653_7_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram461_run0.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286645365828241423143804286a285a18564536582))).map Grid.toRows)
private def box36653_7_gram461_run8 : Option (Grid 11) := box36653_7_gram461_run8Rows.map Grid.ofRows
private theorem box36653_7_gram461_run8_eq : (box36653_7_gram461_run0.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a2414286645365828241423143804286a285a18564536582)) = box36653_7_gram461_run8 := by decide +kernel

private def box36653_7_gram461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram461_run8.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a241428664536582))).map Grid.toRows)
private def box36653_7_gram461_run16 : Option (Grid 11) := box36653_7_gram461_run16Rows.map Grid.ofRows
private theorem box36653_7_gram461_run16_eq : (box36653_7_gram461_run8.bind (run row36653Orientation.signs 8 0x21a521a4a152a142a241428664536582)) = box36653_7_gram461_run16 := by decide +kernel

private theorem box36653_7_gram461_run : box36653_7_gram459_right.bind (run row36653Orientation.signs 24 0x21a521a4a152a142a2414286645365828241423143804286a285a1856453658240814251538031808250815021505310) = box36653_7_gram461_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x21a521a4a152a142a2414286645365828241423143804286a285a1856453658240814251538031808250815021505310 box36653_7_gram461_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x21a521a4a152a142a2414286645365828241423143804286a285a18564536582 box36653_7_gram461_run8_eq (box36653_7_gram461_run16_eq))

def box36653_7_gram461 : Tree 11 := .close 24 0x21a521a4a152a142a2414286645365828241423143804286a285a1856453658240814251538031808250815021505310
private theorem box36653_7_gram461_checked : box36653_7_gram461.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram459_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram461_run (by decide +kernel)

def box36653_7_gram459 : Tree 11 := .split 11 0x54a143805310421053a8a185a3844081438031808150 0 5 (184985290096838) box36653_7_gram460 box36653_7_gram461
private theorem box36653_7_gram459_checked : box36653_7_gram459.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram458_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram459_run box36653_7_gram459_left_eq box36653_7_gram459_right_eq box36653_7_gram460_checked box36653_7_gram461_checked

private def box36653_7_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram458_right.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354654340515431438053a8a3844051438054104051538053205410321040833180))).map Grid.toRows)
private def box36653_7_gram462_run0 : Option (Grid 11) := box36653_7_gram462_run0Rows.map Grid.ofRows
private theorem box36653_7_gram462_run0_eq : (box36653_7_gram458_right.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354654340515431438053a8a3844051438054104051538053205410321040833180)) = box36653_7_gram462_run0 := by decide +kernel

private def box36653_7_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram462_run0.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354654340515431438053a8a38440514380))).map Grid.toRows)
private def box36653_7_gram462_run8 : Option (Grid 11) := box36653_7_gram462_run8Rows.map Grid.ofRows
private theorem box36653_7_gram462_run8_eq : (box36653_7_gram462_run0.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354654340515431438053a8a38440514380)) = box36653_7_gram462_run8 := by decide +kernel

private def box36653_7_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram462_run8.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354))).map Grid.toRows)
private def box36653_7_gram462_run16 : Option (Grid 11) := box36653_7_gram462_run16Rows.map Grid.ofRows
private theorem box36653_7_gram462_run16_eq : (box36653_7_gram462_run8.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354)) = box36653_7_gram462_run16 := by decide +kernel

private def box36653_7_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram462_run16.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a8))).map Grid.toRows)
private def box36653_7_gram462_run24 : Option (Grid 11) := box36653_7_gram462_run24Rows.map Grid.ofRows
private theorem box36653_7_gram462_run24_eq : (box36653_7_gram462_run16.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a8)) = box36653_7_gram462_run24 := by decide +kernel

private def box36653_7_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram462_run24.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a84385))).map Grid.toRows)
private def box36653_7_gram462_run32 : Option (Grid 11) := box36653_7_gram462_run32Rows.map Grid.ofRows
private theorem box36653_7_gram462_run32_eq : (box36653_7_gram462_run24.bind (run row36653Orientation.signs 8 0x541054864086648565846052405165205410406364536543605240515431652053a84385)) = box36653_7_gram462_run32 := by decide +kernel

private def box36653_7_gram462_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram462_run32.bind (run row36653Orientation.signs 8 0x5410548640866485658460524051652054104063))).map Grid.toRows)
private def box36653_7_gram462_run40 : Option (Grid 11) := box36653_7_gram462_run40Rows.map Grid.ofRows
private theorem box36653_7_gram462_run40_eq : (box36653_7_gram462_run32.bind (run row36653Orientation.signs 8 0x5410548640866485658460524051652054104063)) = box36653_7_gram462_run40 := by decide +kernel

private def box36653_7_gram462_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram462_run40.bind (run row36653Orientation.signs 2 0x54105486))).map Grid.toRows)
private def box36653_7_gram462_run48 : Option (Grid 11) := box36653_7_gram462_run48Rows.map Grid.ofRows
private theorem box36653_7_gram462_run48_eq : (box36653_7_gram462_run40.bind (run row36653Orientation.signs 2 0x54105486)) = box36653_7_gram462_run48 := by decide +kernel

private theorem box36653_7_gram462_run : box36653_7_gram458_right.bind (run row36653Orientation.signs 50 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354654340515431438053a8a3844051438054104051538053205410321040833180) = box36653_7_gram462_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354654340515431438053a8a3844051438054104051538053205410321040833180 box36653_7_gram462_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354654340515431438053a8a38440514380 box36653_7_gram462_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354 box36653_7_gram462_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a8 box36653_7_gram462_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x541054864086648565846052405165205410406364536543605240515431652053a84385 box36653_7_gram462_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x5410548640866485658460524051652054104063 box36653_7_gram462_run40_eq (box36653_7_gram462_run48_eq))))))

def box36653_7_gram462 : Tree 11 := .close 50 0x541054864086648565846052405165205410406364536543605240515431652053a843856584a3546453654360525431652053a84385a354654360525431438053a8a354654340515431438053a8a3844051438054104051538053205410321040833180
private theorem box36653_7_gram462_checked : box36653_7_gram462.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram458_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram462_run (by decide +kernel)

def box36653_7_gram458 : Tree 11 := .split 0 0x0 0 8 (121628468289456) box36653_7_gram459 box36653_7_gram462
private theorem box36653_7_gram458_checked : box36653_7_gram458.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram457_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram458_run box36653_7_gram458_left_eq box36653_7_gram458_right_eq box36653_7_gram459_checked box36653_7_gram462_checked

private def box36653_7_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram457_right.bind (run row36653Orientation.signs 8 0x6520651065846184645360525340652065436043405153414380534081405410405154a8))).map Grid.toRows)
private def box36653_7_gram463_run0 : Option (Grid 11) := box36653_7_gram463_run0Rows.map Grid.ofRows
private theorem box36653_7_gram463_run0_eq : (box36653_7_gram457_right.bind (run row36653Orientation.signs 8 0x6520651065846184645360525340652065436043405153414380534081405410405154a8)) = box36653_7_gram463_run0 := by decide +kernel

private def box36653_7_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram463_run0.bind (run row36653Orientation.signs 8 0x6520651065846184645360525340652065436043))).map Grid.toRows)
private def box36653_7_gram463_run8 : Option (Grid 11) := box36653_7_gram463_run8Rows.map Grid.ofRows
private theorem box36653_7_gram463_run8_eq : (box36653_7_gram463_run0.bind (run row36653Orientation.signs 8 0x6520651065846184645360525340652065436043)) = box36653_7_gram463_run8 := by decide +kernel

private def box36653_7_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram463_run8.bind (run row36653Orientation.signs 2 0x65206510))).map Grid.toRows)
private def box36653_7_gram463_run16 : Option (Grid 11) := box36653_7_gram463_run16Rows.map Grid.ofRows
private theorem box36653_7_gram463_run16_eq : (box36653_7_gram463_run8.bind (run row36653Orientation.signs 2 0x65206510)) = box36653_7_gram463_run16 := by decide +kernel

private theorem box36653_7_gram463_run : box36653_7_gram457_right.bind (run row36653Orientation.signs 18 0x6520651065846184645360525340652065436043405153414380534081405410405154a8) = box36653_7_gram463_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x6520651065846184645360525340652065436043405153414380534081405410405154a8 box36653_7_gram463_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6520651065846184645360525340652065436043 box36653_7_gram463_run8_eq (box36653_7_gram463_run16_eq))

def box36653_7_gram463 : Tree 11 := .close 18 0x6520651065846184645360525340652065436043405153414380534081405410405154a8
private theorem box36653_7_gram463_checked : box36653_7_gram463.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram457_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram463_run (by decide +kernel)

def box36653_7_gram457 : Tree 11 := .split 1 0x2150 5 8 (-20257553397647) box36653_7_gram458 box36653_7_gram463
private theorem box36653_7_gram457_checked : box36653_7_gram457.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram451_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram457_run box36653_7_gram457_left_eq box36653_7_gram457_right_eq box36653_7_gram458_checked box36653_7_gram463_checked

def box36653_7_gram451 : Tree 11 := .split 0 0x0 0 5 (172313925735362) box36653_7_gram452 box36653_7_gram457
private theorem box36653_7_gram451_checked : box36653_7_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram413_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram451_run box36653_7_gram451_left_eq box36653_7_gram451_right_eq box36653_7_gram452_checked box36653_7_gram457_checked

def box36653_7_gram413 : Tree 11 := .split 1 0x3180 5 8 (-45600282120600) box36653_7_gram414 box36653_7_gram451
theorem box36653_7_gram413_checked : box36653_7_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram412_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram413_run box36653_7_gram413_left_eq box36653_7_gram413_right_eq box36653_7_gram414_checked box36653_7_gram451_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
