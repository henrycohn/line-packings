module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram504_run : box17503_10_gram476_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram476_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram476_right

private def box17503_10_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram476_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram504_left : Option (Grid 11) := box17503_10_gram504_leftRows.map Grid.ofRows
private theorem box17503_10_gram504_left_eq : splitChild? row17503Orientation.signs box17503_10_gram476_right 0 0 1 8 (174642295447019) false = box17503_10_gram504_left := by decide +kernel

private def box17503_10_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram476_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram504_right : Option (Grid 11) := box17503_10_gram504_rightRows.map Grid.ofRows
private theorem box17503_10_gram504_right_eq : splitChild? row17503Orientation.signs box17503_10_gram476_right 0 0 1 8 (174642295447019) true = box17503_10_gram504_right := by decide +kernel

private def box17503_10_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram504_left.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a174a1745187a575a154a19381a25151a891835183a08153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_10_gram505_run0 : Option (Grid 11) := box17503_10_gram505_run0Rows.map Grid.ofRows
private theorem box17503_10_gram505_run0_eq : (box17503_10_gram504_left.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a174a1745187a575a154a19381a25151a891835183a08153a8a08384a1a3818031)) = box17503_10_gram505_run0 := by decide +kernel

private def box17503_10_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram505_run0.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a174a1745187a575a154a19381a25151a8))).map Grid.toRows)
private def box17503_10_gram505_run8 : Option (Grid 11) := box17503_10_gram505_run8Rows.map Grid.ofRows
private theorem box17503_10_gram505_run8_eq : (box17503_10_gram505_run0.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a174a1745187a575a154a19381a25151a8)) = box17503_10_gram505_run8 := by decide +kernel

private def box17503_10_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram505_run8.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a1))).map Grid.toRows)
private def box17503_10_gram505_run16 : Option (Grid 11) := box17503_10_gram505_run16Rows.map Grid.ofRows
private theorem box17503_10_gram505_run16_eq : (box17503_10_gram505_run8.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a1)) = box17503_10_gram505_run16 := by decide +kernel

private def box17503_10_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram505_run16.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a1))).map Grid.toRows)
private def box17503_10_gram505_run24 : Option (Grid 11) := box17503_10_gram505_run24Rows.map Grid.ofRows
private theorem box17503_10_gram505_run24_eq : (box17503_10_gram505_run16.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a1)) = box17503_10_gram505_run24 := by decide +kernel

private def box17503_10_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram505_run24.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a0))).map Grid.toRows)
private def box17503_10_gram505_run32 : Option (Grid 11) := box17503_10_gram505_run32Rows.map Grid.ofRows
private theorem box17503_10_gram505_run32_eq : (box17503_10_gram505_run24.bind (run row17503Orientation.signs 8 0xa19491a2a92121a09276a28572859184a97475a1978184a0)) = box17503_10_gram505_run32 := by decide +kernel

private def box17503_10_gram505_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram505_run32.bind (run row17503Orientation.signs 4 0xa19491a2a92121a0))).map Grid.toRows)
private def box17503_10_gram505_run40 : Option (Grid 11) := box17503_10_gram505_run40Rows.map Grid.ofRows
private theorem box17503_10_gram505_run40_eq : (box17503_10_gram505_run32.bind (run row17503Orientation.signs 4 0xa19491a2a92121a0)) = box17503_10_gram505_run40 := by decide +kernel

private theorem box17503_10_gram505_run : box17503_10_gram504_left.bind (run row17503Orientation.signs 44 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a174a1745187a575a154a19381a25151a891835183a08153a8a08384a1a3818031) = box17503_10_gram505_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a174a1745187a575a154a19381a25151a891835183a08153a8a08384a1a3818031 box17503_10_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a174a1745187a575a154a19381a25151a8 box17503_10_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a1 box17503_10_gram505_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a1 box17503_10_gram505_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa19491a2a92121a09276a28572859184a97475a1978184a0 box17503_10_gram505_run32_eq (box17503_10_gram505_run40_eq)))))

def box17503_10_gram505 : Tree 11 := .close 44 0xa19491a2a92121a09276a28572859184a97475a1978184a082a05187a2859184918375a174a140a182a075a871a884a75187a087708387a174a1745187a575a154a19381a25151a891835183a08153a8a08384a1a3818031
private theorem box17503_10_gram505_checked : box17503_10_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram504_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram505_run (by decide +kernel)

private def box17503_10_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram504_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_10_gram506_run0 : Option (Grid 11) := box17503_10_gram506_run0Rows.map Grid.ofRows
private theorem box17503_10_gram506_run0_eq : (box17503_10_gram504_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_10_gram506_run0 := by decide +kernel

private theorem box17503_10_gram506_run : box17503_10_gram504_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_10_gram506_run0 :=
  box17503_10_gram506_run0_eq

private def box17503_10_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram506_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram506_left : Option (Grid 11) := box17503_10_gram506_leftRows.map Grid.ofRows
private theorem box17503_10_gram506_left_eq : splitChild? row17503Orientation.signs box17503_10_gram506_run0 0 0 1 10 (86218335450390) false = box17503_10_gram506_left := by decide +kernel

private def box17503_10_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram506_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram506_right : Option (Grid 11) := box17503_10_gram506_rightRows.map Grid.ofRows
private theorem box17503_10_gram506_right_eq : splitChild? row17503Orientation.signs box17503_10_gram506_run0 0 0 1 10 (86218335450390) true = box17503_10_gram506_right := by decide +kernel

private def box17503_10_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram506_left.bind (run row17503Orientation.signs 4 0x9183a083a381a371))).map Grid.toRows)
private def box17503_10_gram507_run0 : Option (Grid 11) := box17503_10_gram507_run0Rows.map Grid.ofRows
private theorem box17503_10_gram507_run0_eq : (box17503_10_gram506_left.bind (run row17503Orientation.signs 4 0x9183a083a381a371)) = box17503_10_gram507_run0 := by decide +kernel

private theorem box17503_10_gram507_run : box17503_10_gram506_left.bind (run row17503Orientation.signs 4 0x9183a083a381a371) = box17503_10_gram507_run0 :=
  box17503_10_gram507_run0_eq

private def box17503_10_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram507_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram507_left : Option (Grid 11) := box17503_10_gram507_leftRows.map Grid.ofRows
private theorem box17503_10_gram507_left_eq : splitChild? row17503Orientation.signs box17503_10_gram507_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram507_left := by decide +kernel

private def box17503_10_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram507_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram507_right : Option (Grid 11) := box17503_10_gram507_rightRows.map Grid.ofRows
private theorem box17503_10_gram507_right_eq : splitChild? row17503Orientation.signs box17503_10_gram507_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram507_right := by decide +kernel

private def box17503_10_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram507_left.bind (run row17503Orientation.signs 8 0x75a887a175a1a25151a887a384a1a381))).map Grid.toRows)
private def box17503_10_gram508_run0 : Option (Grid 11) := box17503_10_gram508_run0Rows.map Grid.ofRows
private theorem box17503_10_gram508_run0_eq : (box17503_10_gram507_left.bind (run row17503Orientation.signs 8 0x75a887a175a1a25151a887a384a1a381)) = box17503_10_gram508_run0 := by decide +kernel

private theorem box17503_10_gram508_run : box17503_10_gram507_left.bind (run row17503Orientation.signs 8 0x75a887a175a1a25151a887a384a1a381) = box17503_10_gram508_run0 :=
  box17503_10_gram508_run0_eq

private def box17503_10_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram508_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram508_left : Option (Grid 11) := box17503_10_gram508_leftRows.map Grid.ofRows
private theorem box17503_10_gram508_left_eq : splitChild? row17503Orientation.signs box17503_10_gram508_run0 0 0 1 8 (186794272551659) false = box17503_10_gram508_left := by decide +kernel

private def box17503_10_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram508_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram508_right : Option (Grid 11) := box17503_10_gram508_rightRows.map Grid.ofRows
private theorem box17503_10_gram508_right_eq : splitChild? row17503Orientation.signs box17503_10_gram508_run0 0 0 1 8 (186794272551659) true = box17503_10_gram508_right := by decide +kernel

private def box17503_10_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram508_left.bind (run row17503Orientation.signs 8 0x7296728597a175a192a1a9819781a25182a0215051a850a8a087918487a184a1a0818031))).map Grid.toRows)
private def box17503_10_gram509_run0 : Option (Grid 11) := box17503_10_gram509_run0Rows.map Grid.ofRows
private theorem box17503_10_gram509_run0_eq : (box17503_10_gram508_left.bind (run row17503Orientation.signs 8 0x7296728597a175a192a1a9819781a25182a0215051a850a8a087918487a184a1a0818031)) = box17503_10_gram509_run0 := by decide +kernel

private def box17503_10_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram509_run0.bind (run row17503Orientation.signs 8 0x7296728597a175a192a1a9819781a25182a02150))).map Grid.toRows)
private def box17503_10_gram509_run8 : Option (Grid 11) := box17503_10_gram509_run8Rows.map Grid.ofRows
private theorem box17503_10_gram509_run8_eq : (box17503_10_gram509_run0.bind (run row17503Orientation.signs 8 0x7296728597a175a192a1a9819781a25182a02150)) = box17503_10_gram509_run8 := by decide +kernel

private def box17503_10_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram509_run8.bind (run row17503Orientation.signs 2 0x72967285))).map Grid.toRows)
private def box17503_10_gram509_run16 : Option (Grid 11) := box17503_10_gram509_run16Rows.map Grid.ofRows
private theorem box17503_10_gram509_run16_eq : (box17503_10_gram509_run8.bind (run row17503Orientation.signs 2 0x72967285)) = box17503_10_gram509_run16 := by decide +kernel

private theorem box17503_10_gram509_run : box17503_10_gram508_left.bind (run row17503Orientation.signs 18 0x7296728597a175a192a1a9819781a25182a0215051a850a8a087918487a184a1a0818031) = box17503_10_gram509_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x7296728597a175a192a1a9819781a25182a0215051a850a8a087918487a184a1a0818031 box17503_10_gram509_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x7296728597a175a192a1a9819781a25182a02150 box17503_10_gram509_run8_eq (box17503_10_gram509_run16_eq))

def box17503_10_gram509 : Tree 11 := .close 18 0x7296728597a175a192a1a9819781a25182a0215051a850a8a087918487a184a1a0818031
private theorem box17503_10_gram509_checked : box17503_10_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram508_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram509_run (by decide +kernel)

private def box17503_10_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram508_right.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a0927697859183954375a154a143814081a25172519031215053a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram510_run0 : Option (Grid 11) := box17503_10_gram510_run0Rows.map Grid.ofRows
private theorem box17503_10_gram510_run0_eq : (box17503_10_gram508_right.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a0927697859183954375a154a143814081a25172519031215053a851a850a89384918484a1a3814381a0818031)) = box17503_10_gram510_run0 := by decide +kernel

private def box17503_10_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram510_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a0927697859183954375a154a143814081a25172519031215053a851a8))).map Grid.toRows)
private def box17503_10_gram510_run8 : Option (Grid 11) := box17503_10_gram510_run8Rows.map Grid.ofRows
private theorem box17503_10_gram510_run8_eq : (box17503_10_gram510_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a0927697859183954375a154a143814081a25172519031215053a851a8)) = box17503_10_gram510_run8 := by decide +kernel

private def box17503_10_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram510_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a0927697859183954375a154a1))).map Grid.toRows)
private def box17503_10_gram510_run16 : Option (Grid 11) := box17503_10_gram510_run16Rows.map Grid.ofRows
private theorem box17503_10_gram510_run16_eq : (box17503_10_gram510_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a0927697859183954375a154a1)) = box17503_10_gram510_run16 := by decide +kernel

private def box17503_10_gram510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram510_run16.bind (run row17503Orientation.signs 4 0x8094905292a1a251))).map Grid.toRows)
private def box17503_10_gram510_run24 : Option (Grid 11) := box17503_10_gram510_run24Rows.map Grid.ofRows
private theorem box17503_10_gram510_run24_eq : (box17503_10_gram510_run16.bind (run row17503Orientation.signs 4 0x8094905292a1a251)) = box17503_10_gram510_run24 := by decide +kernel

private theorem box17503_10_gram510_run : box17503_10_gram508_right.bind (run row17503Orientation.signs 28 0x8094905292a1a251a94121a0927697859183954375a154a143814081a25172519031215053a851a850a89384918484a1a3814381a0818031) = box17503_10_gram510_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094905292a1a251a94121a0927697859183954375a154a143814081a25172519031215053a851a850a89384918484a1a3814381a0818031 box17503_10_gram510_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905292a1a251a94121a0927697859183954375a154a143814081a25172519031215053a851a8 box17503_10_gram510_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a1a251a94121a0927697859183954375a154a1 box17503_10_gram510_run16_eq (box17503_10_gram510_run24_eq)))

def box17503_10_gram510 : Tree 11 := .close 28 0x8094905292a1a251a94121a0927697859183954375a154a143814081a25172519031215053a851a850a89384918484a1a3814381a0818031
private theorem box17503_10_gram510_checked : box17503_10_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram508_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram510_run (by decide +kernel)

def box17503_10_gram508 : Tree 11 := .split 8 0x75a887a175a1a25151a887a384a1a381 1 8 (186794272551659) box17503_10_gram509 box17503_10_gram510
private theorem box17503_10_gram508_checked : box17503_10_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram507_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram508_run box17503_10_gram508_left_eq box17503_10_gram508_right_eq box17503_10_gram509_checked box17503_10_gram510_checked

private def box17503_10_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram507_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a0879183708387a175a174a193817451a25175a854a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram511_run0 : Option (Grid 11) := box17503_10_gram511_run0Rows.map Grid.ofRows
private theorem box17503_10_gram511_run0_eq : (box17503_10_gram507_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a0879183708387a175a174a193817451a25175a854a851a8918487a384a1a381a081)) = box17503_10_gram511_run0 := by decide +kernel

private def box17503_10_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram511_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a0879183708387a175a174a193817451a251))).map Grid.toRows)
private def box17503_10_gram511_run8 : Option (Grid 11) := box17503_10_gram511_run8Rows.map Grid.ofRows
private theorem box17503_10_gram511_run8_eq : (box17503_10_gram511_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a0879183708387a175a174a193817451a251)) = box17503_10_gram511_run8 := by decide +kernel

private def box17503_10_gram511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram511_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a087))).map Grid.toRows)
private def box17503_10_gram511_run16 : Option (Grid 11) := box17503_10_gram511_run16Rows.map Grid.ofRows
private theorem box17503_10_gram511_run16_eq : (box17503_10_gram511_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a087)) = box17503_10_gram511_run16 := by decide +kernel

private def box17503_10_gram511_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram511_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_10_gram511_run24 : Option (Grid 11) := box17503_10_gram511_run24Rows.map Grid.ofRows
private theorem box17503_10_gram511_run24_eq : (box17503_10_gram511_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a285)) = box17503_10_gram511_run24 := by decide +kernel

private def box17503_10_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram511_run24.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285))).map Grid.toRows)
private def box17503_10_gram511_run32 : Option (Grid 11) := box17503_10_gram511_run32Rows.map Grid.ofRows
private theorem box17503_10_gram511_run32_eq : (box17503_10_gram511_run24.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a2857285)) = box17503_10_gram511_run32 := by decide +kernel

private def box17503_10_gram511_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram511_run32.bind (run row17503Orientation.signs 3 0x219772969276))).map Grid.toRows)
private def box17503_10_gram511_run40 : Option (Grid 11) := box17503_10_gram511_run40Rows.map Grid.ofRows
private theorem box17503_10_gram511_run40_eq : (box17503_10_gram511_run32.bind (run row17503Orientation.signs 3 0x219772969276)) = box17503_10_gram511_run40 := by decide +kernel

private theorem box17503_10_gram511_run : box17503_10_gram507_right.bind (run row17503Orientation.signs 43 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a0879183708387a175a174a193817451a25175a854a851a8918487a384a1a381a081) = box17503_10_gram511_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a0879183708387a175a174a193817451a25175a854a851a8918487a384a1a381a081 box17503_10_gram511_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a0879183708387a175a174a193817451a251 box17503_10_gram511_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a087 box17503_10_gram511_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a285 box17503_10_gram511_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21977296927697a491a492a1a92121a09276a2857285 box17503_10_gram511_run32_eq (box17503_10_gram511_run40_eq)))))

def box17503_10_gram511 : Tree 11 := .close 43 0x21977296927697a491a492a1a92121a09276a2857285a974978182a0a2859183938182a0a2859184918374a1938182a071a884a7a0879183708387a175a174a193817451a25175a854a851a8918487a384a1a381a081
private theorem box17503_10_gram511_checked : box17503_10_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram507_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram511_run (by decide +kernel)

def box17503_10_gram507 : Tree 11 := .split 4 0x9183a083a381a371 8 10 (-61167687849078) box17503_10_gram508 box17503_10_gram511
private theorem box17503_10_gram507_checked : box17503_10_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram506_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram507_run box17503_10_gram507_left_eq box17503_10_gram507_right_eq box17503_10_gram508_checked box17503_10_gram511_checked

private def box17503_10_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram506_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_10_gram512_run0 : Option (Grid 11) := box17503_10_gram512_run0Rows.map Grid.ofRows
private theorem box17503_10_gram512_run0_eq : (box17503_10_gram506_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_10_gram512_run0 := by decide +kernel

private theorem box17503_10_gram512_run : box17503_10_gram506_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_10_gram512_run0 :=
  box17503_10_gram512_run0_eq

private def box17503_10_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram512_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram512_left : Option (Grid 11) := box17503_10_gram512_leftRows.map Grid.ofRows
private theorem box17503_10_gram512_left_eq : splitChild? row17503Orientation.signs box17503_10_gram512_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram512_left := by decide +kernel

private def box17503_10_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram512_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram512_right : Option (Grid 11) := box17503_10_gram512_rightRows.map Grid.ofRows
private theorem box17503_10_gram512_right_eq : splitChild? row17503Orientation.signs box17503_10_gram512_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram512_right := by decide +kernel

private def box17503_10_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram512_left.bind (run row17503Orientation.signs 8 0x75a8a0879183708387a187a5938475a14381a25151a884a1))).map Grid.toRows)
private def box17503_10_gram513_run0 : Option (Grid 11) := box17503_10_gram513_run0Rows.map Grid.ofRows
private theorem box17503_10_gram513_run0_eq : (box17503_10_gram512_left.bind (run row17503Orientation.signs 8 0x75a8a0879183708387a187a5938475a14381a25151a884a1)) = box17503_10_gram513_run0 := by decide +kernel

private def box17503_10_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram513_run0.bind (run row17503Orientation.signs 4 0x75a8a08791837083))).map Grid.toRows)
private def box17503_10_gram513_run8 : Option (Grid 11) := box17503_10_gram513_run8Rows.map Grid.ofRows
private theorem box17503_10_gram513_run8_eq : (box17503_10_gram513_run0.bind (run row17503Orientation.signs 4 0x75a8a08791837083)) = box17503_10_gram513_run8 := by decide +kernel

private theorem box17503_10_gram513_run : box17503_10_gram512_left.bind (run row17503Orientation.signs 12 0x75a8a0879183708387a187a5938475a14381a25151a884a1) = box17503_10_gram513_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x75a8a0879183708387a187a5938475a14381a25151a884a1 box17503_10_gram513_run0_eq (box17503_10_gram513_run8_eq)

private def box17503_10_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram513_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram513_left : Option (Grid 11) := box17503_10_gram513_leftRows.map Grid.ofRows
private theorem box17503_10_gram513_left_eq : splitChild? row17503Orientation.signs box17503_10_gram513_run8 0 0 1 8 (186794272551659) false = box17503_10_gram513_left := by decide +kernel

private def box17503_10_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram513_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram513_right : Option (Grid 11) := box17503_10_gram513_rightRows.map Grid.ofRows
private theorem box17503_10_gram513_right_eq : splitChild? row17503Orientation.signs box17503_10_gram513_run8 0 0 1 8 (186794272551659) true = box17503_10_gram513_right := by decide +kernel

private def box17503_10_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram513_left.bind (run row17503Orientation.signs 8 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a25172519031215075a853a851a870a850a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram514_run0 : Option (Grid 11) := box17503_10_gram514_run0Rows.map Grid.ofRows
private theorem box17503_10_gram514_run0_eq : (box17503_10_gram513_left.bind (run row17503Orientation.signs 8 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a25172519031215075a853a851a870a850a8a0879184918387a184a1a3819381a0818031)) = box17503_10_gram514_run0 := by decide +kernel

private def box17503_10_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram514_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a25172519031215075a853a851a870a850a8a087))).map Grid.toRows)
private def box17503_10_gram514_run8 : Option (Grid 11) := box17503_10_gram514_run8Rows.map Grid.ofRows
private theorem box17503_10_gram514_run8_eq : (box17503_10_gram514_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a25172519031215075a853a851a870a850a8a087)) = box17503_10_gram514_run8 := by decide +kernel

private def box17503_10_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram514_run8.bind (run row17503Orientation.signs 8 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a2517251))).map Grid.toRows)
private def box17503_10_gram514_run16 : Option (Grid 11) := box17503_10_gram514_run16Rows.map Grid.ofRows
private theorem box17503_10_gram514_run16_eq : (box17503_10_gram514_run8.bind (run row17503Orientation.signs 8 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a2517251)) = box17503_10_gram514_run16 := by decide +kernel

private def box17503_10_gram514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram514_run16.bind (run row17503Orientation.signs 8 0x4098905292a1a251a94121a0a087927697859183))).map Grid.toRows)
private def box17503_10_gram514_run24 : Option (Grid 11) := box17503_10_gram514_run24Rows.map Grid.ofRows
private theorem box17503_10_gram514_run24_eq : (box17503_10_gram514_run16.bind (run row17503Orientation.signs 8 0x4098905292a1a251a94121a0a087927697859183)) = box17503_10_gram514_run24 := by decide +kernel

private def box17503_10_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram514_run24.bind (run row17503Orientation.signs 2 0x40989052))).map Grid.toRows)
private def box17503_10_gram514_run32 : Option (Grid 11) := box17503_10_gram514_run32Rows.map Grid.ofRows
private theorem box17503_10_gram514_run32_eq : (box17503_10_gram514_run24.bind (run row17503Orientation.signs 2 0x40989052)) = box17503_10_gram514_run32 := by decide +kernel

private theorem box17503_10_gram514_run : box17503_10_gram513_left.bind (run row17503Orientation.signs 34 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a25172519031215075a853a851a870a850a8a0879184918387a184a1a3819381a0818031) = box17503_10_gram514_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a25172519031215075a853a851a870a850a8a0879184918387a184a1a3819381a0818031 box17503_10_gram514_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a25172519031215075a853a851a870a850a8a087 box17503_10_gram514_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a2517251 box17503_10_gram514_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4098905292a1a251a94121a0a087927697859183 box17503_10_gram514_run24_eq (box17503_10_gram514_run32_eq))))

def box17503_10_gram514 : Tree 11 := .close 34 0x4098905292a1a251a94121a0a087927697859183954375a154a1938143814081a25172519031215075a853a851a870a850a8a0879184918387a184a1a3819381a0818031
private theorem box17503_10_gram514_checked : box17503_10_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram513_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram514_run (by decide +kernel)

private def box17503_10_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram513_right.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a285918382a0a285938475a154a14381903182a051a850a89384918484a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram515_run0 : Option (Grid 11) := box17503_10_gram515_run0Rows.map Grid.ofRows
private theorem box17503_10_gram515_run0_eq : (box17503_10_gram513_right.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a285918382a0a285938475a154a14381903182a051a850a89384918484a140a1a0818031)) = box17503_10_gram515_run0 := by decide +kernel

private def box17503_10_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram515_run0.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a285918382a0a285938475a154a14381903182a0))).map Grid.toRows)
private def box17503_10_gram515_run8 : Option (Grid 11) := box17503_10_gram515_run8Rows.map Grid.ofRows
private theorem box17503_10_gram515_run8_eq : (box17503_10_gram515_run0.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a285918382a0a285938475a154a14381903182a0)) = box17503_10_gram515_run8 := by decide +kernel

private def box17503_10_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram515_run8.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a2859183))).map Grid.toRows)
private def box17503_10_gram515_run16 : Option (Grid 11) := box17503_10_gram515_run16Rows.map Grid.ofRows
private theorem box17503_10_gram515_run16_eq : (box17503_10_gram515_run8.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a2859183)) = box17503_10_gram515_run16 := by decide +kernel

private def box17503_10_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram515_run16.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285))).map Grid.toRows)
private def box17503_10_gram515_run24 : Option (Grid 11) := box17503_10_gram515_run24Rows.map Grid.ofRows
private theorem box17503_10_gram515_run24_eq : (box17503_10_gram515_run16.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285)) = box17503_10_gram515_run24 := by decide +kernel

private def box17503_10_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram515_run24.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a2859285))).map Grid.toRows)
private def box17503_10_gram515_run32 : Option (Grid 11) := box17503_10_gram515_run32Rows.map Grid.ofRows
private theorem box17503_10_gram515_run32_eq : (box17503_10_gram515_run24.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a2859285)) = box17503_10_gram515_run32 := by decide +kernel

private def box17503_10_gram515_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram515_run32.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1))).map Grid.toRows)
private def box17503_10_gram515_run40 : Option (Grid 11) := box17503_10_gram515_run40Rows.map Grid.ofRows
private theorem box17503_10_gram515_run40_eq : (box17503_10_gram515_run32.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1)) = box17503_10_gram515_run40 := by decide +kernel

private def box17503_10_gram515_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram515_run40.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285))).map Grid.toRows)
private def box17503_10_gram515_run48 : Option (Grid 11) := box17503_10_gram515_run48Rows.map Grid.ofRows
private theorem box17503_10_gram515_run48_eq : (box17503_10_gram515_run40.bind (run row17503Orientation.signs 8 0x809490a2905240a1a041a94040989276978592859084905295719285)) = box17503_10_gram515_run48 := by decide +kernel

private def box17503_10_gram515_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram515_run48.bind (run row17503Orientation.signs 6 0x809490a2905240a1a041a940))).map Grid.toRows)
private def box17503_10_gram515_run56 : Option (Grid 11) := box17503_10_gram515_run56Rows.map Grid.ofRows
private theorem box17503_10_gram515_run56_eq : (box17503_10_gram515_run48.bind (run row17503Orientation.signs 6 0x809490a2905240a1a041a940)) = box17503_10_gram515_run56 := by decide +kernel

private theorem box17503_10_gram515_run : box17503_10_gram513_right.bind (run row17503Orientation.signs 62 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a285918382a0a285938475a154a14381903182a051a850a89384918484a140a1a0818031) = box17503_10_gram515_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a285918382a0a285938475a154a14381903182a051a850a89384918484a140a1a0818031 box17503_10_gram515_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a285918382a0a285938475a154a14381903182a0 box17503_10_gram515_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a2859183 box17503_10_gram515_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285 box17503_10_gram515_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a2859285 box17503_10_gram515_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1 box17503_10_gram515_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905240a1a041a94040989276978592859084905295719285 box17503_10_gram515_run48_eq (box17503_10_gram515_run56_eq)))))))

def box17503_10_gram515 : Tree 11 := .close 62 0x809490a2905240a1a041a94040989276978592859084905295719285976295717296927692859543976292a1725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a0a285a94182a0a285918382a0a285938475a154a14381903182a051a850a89384918484a140a1a0818031
private theorem box17503_10_gram515_checked : box17503_10_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram513_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram515_run (by decide +kernel)

def box17503_10_gram513 : Tree 11 := .split 12 0x75a8a0879183708387a187a5938475a14381a25151a884a1 1 8 (186794272551659) box17503_10_gram514 box17503_10_gram515
private theorem box17503_10_gram513_checked : box17503_10_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram512_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram513_run box17503_10_gram513_left_eq box17503_10_gram513_right_eq box17503_10_gram514_checked box17503_10_gram515_checked

private def box17503_10_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram512_right.bind (run row17503Orientation.signs 8 0xa0879183708387a1745187a575a154a151a8918484a1))).map Grid.toRows)
private def box17503_10_gram516_run0 : Option (Grid 11) := box17503_10_gram516_run0Rows.map Grid.ofRows
private theorem box17503_10_gram516_run0_eq : (box17503_10_gram512_right.bind (run row17503Orientation.signs 8 0xa0879183708387a1745187a575a154a151a8918484a1)) = box17503_10_gram516_run0 := by decide +kernel

private def box17503_10_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram516_run0.bind (run row17503Orientation.signs 3 0xa08791837083))).map Grid.toRows)
private def box17503_10_gram516_run8 : Option (Grid 11) := box17503_10_gram516_run8Rows.map Grid.ofRows
private theorem box17503_10_gram516_run8_eq : (box17503_10_gram516_run0.bind (run row17503Orientation.signs 3 0xa08791837083)) = box17503_10_gram516_run8 := by decide +kernel

private theorem box17503_10_gram516_run : box17503_10_gram512_right.bind (run row17503Orientation.signs 11 0xa0879183708387a1745187a575a154a151a8918484a1) = box17503_10_gram516_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa0879183708387a1745187a575a154a151a8918484a1 box17503_10_gram516_run0_eq (box17503_10_gram516_run8_eq)

private def box17503_10_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram516_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram516_left : Option (Grid 11) := box17503_10_gram516_leftRows.map Grid.ofRows
private theorem box17503_10_gram516_left_eq : splitChild? row17503Orientation.signs box17503_10_gram516_run8 0 0 1 8 (186794272551659) false = box17503_10_gram516_left := by decide +kernel

private def box17503_10_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram516_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram516_right : Option (Grid 11) := box17503_10_gram516_rightRows.map Grid.ofRows
private theorem box17503_10_gram516_right_eq : splitChild? row17503Orientation.signs box17503_10_gram516_run8 0 0 1 8 (186794272551659) true = box17503_10_gram516_right := by decide +kernel

private def box17503_10_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram516_left.bind (run row17503Orientation.signs 8 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_10_gram517_run0 : Option (Grid 11) := box17503_10_gram517_run0Rows.map Grid.ofRows
private theorem box17503_10_gram517_run0_eq : (box17503_10_gram516_left.bind (run row17503Orientation.signs 8 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031)) = box17503_10_gram517_run0 := by decide +kernel

private def box17503_10_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram517_run0.bind (run row17503Orientation.signs 8 0x512021a99276a97474a19781a2517251215075a871a851a850a8))).map Grid.toRows)
private def box17503_10_gram517_run8 : Option (Grid 11) := box17503_10_gram517_run8Rows.map Grid.ofRows
private theorem box17503_10_gram517_run8_eq : (box17503_10_gram517_run0.bind (run row17503Orientation.signs 8 0x512021a99276a97474a19781a2517251215075a871a851a850a8)) = box17503_10_gram517_run8 := by decide +kernel

private def box17503_10_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram517_run8.bind (run row17503Orientation.signs 5 0x512021a99276a97474a1))).map Grid.toRows)
private def box17503_10_gram517_run16 : Option (Grid 11) := box17503_10_gram517_run16Rows.map Grid.ofRows
private theorem box17503_10_gram517_run16_eq : (box17503_10_gram517_run8.bind (run row17503Orientation.signs 5 0x512021a99276a97474a1)) = box17503_10_gram517_run16 := by decide +kernel

private theorem box17503_10_gram517_run : box17503_10_gram516_left.bind (run row17503Orientation.signs 21 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031) = box17503_10_gram517_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031 box17503_10_gram517_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a99276a97474a19781a2517251215075a871a851a850a8 box17503_10_gram517_run8_eq (box17503_10_gram517_run16_eq))

def box17503_10_gram517 : Tree 11 := .close 21 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_10_gram517_checked : box17503_10_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram516_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram517_run (by decide +kernel)

private def box17503_10_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram516_right.bind (run row17503Orientation.signs 8 0x8094905292769285954397a1978193817251a94182a0918354a193814381a2519031215053a851a850a89184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram518_run0 : Option (Grid 11) := box17503_10_gram518_run0Rows.map Grid.ofRows
private theorem box17503_10_gram518_run0_eq : (box17503_10_gram516_right.bind (run row17503Orientation.signs 8 0x8094905292769285954397a1978193817251a94182a0918354a193814381a2519031215053a851a850a89184918384a140a1a3819381a0818031)) = box17503_10_gram518_run0 := by decide +kernel

private def box17503_10_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram518_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954397a1978193817251a94182a0918354a193814381a2519031215053a851a850a8))).map Grid.toRows)
private def box17503_10_gram518_run8 : Option (Grid 11) := box17503_10_gram518_run8Rows.map Grid.ofRows
private theorem box17503_10_gram518_run8_eq : (box17503_10_gram518_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954397a1978193817251a94182a0918354a193814381a2519031215053a851a850a8)) = box17503_10_gram518_run8 := by decide +kernel

private def box17503_10_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram518_run8.bind (run row17503Orientation.signs 8 0x8094905292769285954397a1978193817251a94182a0918354a1))).map Grid.toRows)
private def box17503_10_gram518_run16 : Option (Grid 11) := box17503_10_gram518_run16Rows.map Grid.ofRows
private theorem box17503_10_gram518_run16_eq : (box17503_10_gram518_run8.bind (run row17503Orientation.signs 8 0x8094905292769285954397a1978193817251a94182a0918354a1)) = box17503_10_gram518_run16 := by decide +kernel

private def box17503_10_gram518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram518_run16.bind (run row17503Orientation.signs 5 0x80949052927692859543))).map Grid.toRows)
private def box17503_10_gram518_run24 : Option (Grid 11) := box17503_10_gram518_run24Rows.map Grid.ofRows
private theorem box17503_10_gram518_run24_eq : (box17503_10_gram518_run16.bind (run row17503Orientation.signs 5 0x80949052927692859543)) = box17503_10_gram518_run24 := by decide +kernel

private theorem box17503_10_gram518_run : box17503_10_gram516_right.bind (run row17503Orientation.signs 29 0x8094905292769285954397a1978193817251a94182a0918354a193814381a2519031215053a851a850a89184918384a140a1a3819381a0818031) = box17503_10_gram518_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905292769285954397a1978193817251a94182a0918354a193814381a2519031215053a851a850a89184918384a140a1a3819381a0818031 box17503_10_gram518_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292769285954397a1978193817251a94182a0918354a193814381a2519031215053a851a850a8 box17503_10_gram518_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292769285954397a1978193817251a94182a0918354a1 box17503_10_gram518_run16_eq (box17503_10_gram518_run24_eq)))

def box17503_10_gram518 : Tree 11 := .close 29 0x8094905292769285954397a1978193817251a94182a0918354a193814381a2519031215053a851a850a89184918384a140a1a3819381a0818031
private theorem box17503_10_gram518_checked : box17503_10_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram516_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram518_run (by decide +kernel)

def box17503_10_gram516 : Tree 11 := .split 11 0xa0879183708387a1745187a575a154a151a8918484a1 1 8 (186794272551659) box17503_10_gram517 box17503_10_gram518
private theorem box17503_10_gram516_checked : box17503_10_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram512_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram516_run box17503_10_gram516_left_eq box17503_10_gram516_right_eq box17503_10_gram517_checked box17503_10_gram518_checked

def box17503_10_gram512 : Tree 11 := .split 1 0x51a4 8 10 (-61167687849078) box17503_10_gram513 box17503_10_gram516
private theorem box17503_10_gram512_checked : box17503_10_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram506_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram512_run box17503_10_gram512_left_eq box17503_10_gram512_right_eq box17503_10_gram513_checked box17503_10_gram516_checked

def box17503_10_gram506 : Tree 11 := .split 2 0x84318031 1 10 (86218335450390) box17503_10_gram507 box17503_10_gram512
private theorem box17503_10_gram506_checked : box17503_10_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram504_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram506_run box17503_10_gram506_left_eq box17503_10_gram506_right_eq box17503_10_gram507_checked box17503_10_gram512_checked

def box17503_10_gram504 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram505 box17503_10_gram506
theorem box17503_10_gram504_checked : box17503_10_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram476_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram504_run box17503_10_gram504_left_eq box17503_10_gram504_right_eq box17503_10_gram505_checked box17503_10_gram506_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
