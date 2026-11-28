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
private theorem box17503_10_gram477_run : box17503_10_gram476_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram476_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram476_left

private def box17503_10_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram476_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram477_left : Option (Grid 11) := box17503_10_gram477_leftRows.map Grid.ofRows
private theorem box17503_10_gram477_left_eq : splitChild? row17503Orientation.signs box17503_10_gram476_left 0 0 1 8 (174642295447019) false = box17503_10_gram477_left := by decide +kernel

private def box17503_10_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram476_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram477_right : Option (Grid 11) := box17503_10_gram477_rightRows.map Grid.ofRows
private theorem box17503_10_gram477_right_eq : splitChild? row17503Orientation.signs box17503_10_gram476_left 0 0 1 8 (174642295447019) true = box17503_10_gram477_right := by decide +kernel

private def box17503_10_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram477_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_10_gram478_run0 : Option (Grid 11) := box17503_10_gram478_run0Rows.map Grid.ofRows
private theorem box17503_10_gram478_run0_eq : (box17503_10_gram477_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_10_gram478_run0 := by decide +kernel

private theorem box17503_10_gram478_run : box17503_10_gram477_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_10_gram478_run0 :=
  box17503_10_gram478_run0_eq

private def box17503_10_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram478_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram478_left : Option (Grid 11) := box17503_10_gram478_leftRows.map Grid.ofRows
private theorem box17503_10_gram478_left_eq : splitChild? row17503Orientation.signs box17503_10_gram478_run0 0 0 1 10 (86218335450390) false = box17503_10_gram478_left := by decide +kernel

private def box17503_10_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram478_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram478_right : Option (Grid 11) := box17503_10_gram478_rightRows.map Grid.ofRows
private theorem box17503_10_gram478_right_eq : splitChild? row17503Orientation.signs box17503_10_gram478_run0 0 0 1 10 (86218335450390) true = box17503_10_gram478_right := by decide +kernel

private def box17503_10_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram478_left.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381a25151a85187a087918387a175a175a851a870a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_10_gram479_run0 : Option (Grid 11) := box17503_10_gram479_run0Rows.map Grid.ofRows
private theorem box17503_10_gram479_run0_eq : (box17503_10_gram478_left.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381a25151a85187a087918387a175a175a851a870a8918487a384a1a381a081a371)) = box17503_10_gram479_run0 := by decide +kernel

private def box17503_10_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram479_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381a25151a85187a087918387a175a175a8))).map Grid.toRows)
private def box17503_10_gram479_run8 : Option (Grid 11) := box17503_10_gram479_run8Rows.map Grid.ofRows
private theorem box17503_10_gram479_run8_eq : (box17503_10_gram479_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381a25151a85187a087918387a175a175a8)) = box17503_10_gram479_run8 := by decide +kernel

private def box17503_10_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram479_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381))).map Grid.toRows)
private def box17503_10_gram479_run16 : Option (Grid 11) := box17503_10_gram479_run16Rows.map Grid.ofRows
private theorem box17503_10_gram479_run16_eq : (box17503_10_gram479_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381)) = box17503_10_gram479_run16 := by decide +kernel

private def box17503_10_gram479_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram479_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a193819041))).map Grid.toRows)
private def box17503_10_gram479_run24 : Option (Grid 11) := box17503_10_gram479_run24Rows.map Grid.ofRows
private theorem box17503_10_gram479_run24_eq : (box17503_10_gram479_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a193819041)) = box17503_10_gram479_run24 := by decide +kernel

private def box17503_10_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram479_run24.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0))).map Grid.toRows)
private def box17503_10_gram479_run32 : Option (Grid 11) := box17503_10_gram479_run32Rows.map Grid.ofRows
private theorem box17503_10_gram479_run32_eq : (box17503_10_gram479_run24.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0)) = box17503_10_gram479_run32 := by decide +kernel

private def box17503_10_gram479_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram479_run32.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a0))).map Grid.toRows)
private def box17503_10_gram479_run40 : Option (Grid 11) := box17503_10_gram479_run40Rows.map Grid.ofRows
private theorem box17503_10_gram479_run40_eq : (box17503_10_gram479_run32.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a17251a92121a0)) = box17503_10_gram479_run40 := by decide +kernel

private def box17503_10_gram479_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram479_run40.bind (run row17503Orientation.signs 2 0x927697a4))).map Grid.toRows)
private def box17503_10_gram479_run48 : Option (Grid 11) := box17503_10_gram479_run48Rows.map Grid.ofRows
private theorem box17503_10_gram479_run48_eq : (box17503_10_gram479_run40.bind (run row17503Orientation.signs 2 0x927697a4)) = box17503_10_gram479_run48 := by decide +kernel

private theorem box17503_10_gram479_run : box17503_10_gram478_left.bind (run row17503Orientation.signs 50 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381a25151a85187a087918387a175a175a851a870a8918487a384a1a381a081a371) = box17503_10_gram479_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381a25151a85187a087918387a175a175a851a870a8918487a384a1a381a081a371 box17503_10_gram479_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381a25151a85187a087918387a175a175a8 box17503_10_gram479_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381 box17503_10_gram479_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a193819041 box17503_10_gram479_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0 box17503_10_gram479_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a492a4a974976292a142a17251a92121a0 box17503_10_gram479_run40_eq (box17503_10_gram479_run48_eq))))))

def box17503_10_gram479 : Tree 11 := .close 50 0x927697a492a4a974976292a142a17251a92121a042969276a285728575a19781425182a0a9805187a285918375a154a19381904182a05187918375a174a140a174819381a25151a85187a087918387a175a175a851a870a8918487a384a1a381a081a371
private theorem box17503_10_gram479_checked : box17503_10_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram478_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram479_run (by decide +kernel)

private def box17503_10_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram478_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_10_gram480_run0 : Option (Grid 11) := box17503_10_gram480_run0Rows.map Grid.ofRows
private theorem box17503_10_gram480_run0_eq : (box17503_10_gram478_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_10_gram480_run0 := by decide +kernel

private theorem box17503_10_gram480_run : box17503_10_gram478_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_10_gram480_run0 :=
  box17503_10_gram480_run0_eq

private def box17503_10_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram480_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram480_left : Option (Grid 11) := box17503_10_gram480_leftRows.map Grid.ofRows
private theorem box17503_10_gram480_left_eq : splitChild? row17503Orientation.signs box17503_10_gram480_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram480_left := by decide +kernel

private def box17503_10_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram480_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram480_right : Option (Grid 11) := box17503_10_gram480_rightRows.map Grid.ofRows
private theorem box17503_10_gram480_right_eq : splitChild? row17503Orientation.signs box17503_10_gram480_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram480_right := by decide +kernel

private def box17503_10_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram480_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285918382a0a08782a5938487a154a14381a25153a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram481_run0 : Option (Grid 11) := box17503_10_gram481_run0Rows.map Grid.ofRows
private theorem box17503_10_gram481_run0_eq : (box17503_10_gram480_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285918382a0a08782a5938487a154a14381a25153a851a8918487a384a1a381a081)) = box17503_10_gram481_run0 := by decide +kernel

private def box17503_10_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram481_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285918382a0a08782a5938487a154a14381))).map Grid.toRows)
private def box17503_10_gram481_run8 : Option (Grid 11) := box17503_10_gram481_run8Rows.map Grid.ofRows
private theorem box17503_10_gram481_run8_eq : (box17503_10_gram481_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285918382a0a08782a5938487a154a14381)) = box17503_10_gram481_run8 := by decide +kernel

private def box17503_10_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram481_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_10_gram481_run16 : Option (Grid 11) := box17503_10_gram481_run16Rows.map Grid.ofRows
private theorem box17503_10_gram481_run16_eq : (box17503_10_gram481_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_10_gram481_run16 := by decide +kernel

private def box17503_10_gram481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram481_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram481_run24 : Option (Grid 11) := box17503_10_gram481_run24Rows.map Grid.ofRows
private theorem box17503_10_gram481_run24_eq : (box17503_10_gram481_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram481_run24 := by decide +kernel

private theorem box17503_10_gram481_run : box17503_10_gram480_left.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a28582a0a28582a0a285918382a0a08782a5938487a154a14381a25153a851a8918487a384a1a381a081) = box17503_10_gram481_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a285918382a0a08782a5938487a154a14381a25153a851a8918487a384a1a381a081 box17503_10_gram481_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a285918382a0a08782a5938487a154a14381 box17503_10_gram481_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_10_gram481_run16_eq (box17503_10_gram481_run24_eq)))

private def box17503_10_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram481_run24 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram481_left : Option (Grid 11) := box17503_10_gram481_leftRows.map Grid.ofRows
private theorem box17503_10_gram481_left_eq : splitChild? row17503Orientation.signs box17503_10_gram481_run24 0 0 1 8 (162490318342379) false = box17503_10_gram481_left := by decide +kernel

private def box17503_10_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram481_run24 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram481_right : Option (Grid 11) := box17503_10_gram481_rightRows.map Grid.ofRows
private theorem box17503_10_gram481_right_eq : splitChild? row17503Orientation.signs box17503_10_gram481_run24 0 0 1 8 (162490318342379) true = box17503_10_gram481_right := by decide +kernel

private def box17503_10_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram481_left.bind (run row17503Orientation.signs 8 0xa981a92121a021a99276a285918484a172a1a9819781a081803182a021a0))).map Grid.toRows)
private def box17503_10_gram482_run0 : Option (Grid 11) := box17503_10_gram482_run0Rows.map Grid.ofRows
private theorem box17503_10_gram482_run0_eq : (box17503_10_gram481_left.bind (run row17503Orientation.signs 8 0xa981a92121a021a99276a285918484a172a1a9819781a081803182a021a0)) = box17503_10_gram482_run0 := by decide +kernel

private def box17503_10_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram482_run0.bind (run row17503Orientation.signs 7 0xa981a92121a021a99276a2859184))).map Grid.toRows)
private def box17503_10_gram482_run8 : Option (Grid 11) := box17503_10_gram482_run8Rows.map Grid.ofRows
private theorem box17503_10_gram482_run8_eq : (box17503_10_gram482_run0.bind (run row17503Orientation.signs 7 0xa981a92121a021a99276a2859184)) = box17503_10_gram482_run8 := by decide +kernel

private theorem box17503_10_gram482_run : box17503_10_gram481_left.bind (run row17503Orientation.signs 15 0xa981a92121a021a99276a285918484a172a1a9819781a081803182a021a0) = box17503_10_gram482_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa981a92121a021a99276a285918484a172a1a9819781a081803182a021a0 box17503_10_gram482_run0_eq (box17503_10_gram482_run8_eq)

def box17503_10_gram482 : Tree 11 := .close 15 0xa981a92121a021a99276a285918484a172a1a9819781a081803182a021a0
private theorem box17503_10_gram482_checked : box17503_10_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram481_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram482_run (by decide +kernel)

private def box17503_10_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram481_right.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a92121a050a892769184954384a172a140a14381a081803121a0))).map Grid.toRows)
private def box17503_10_gram483_run0 : Option (Grid 11) := box17503_10_gram483_run0Rows.map Grid.ofRows
private theorem box17503_10_gram483_run0_eq : (box17503_10_gram481_right.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a92121a050a892769184954384a172a140a14381a081803121a0)) = box17503_10_gram483_run0 := by decide +kernel

private def box17503_10_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram483_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a92121a050a892769184))).map Grid.toRows)
private def box17503_10_gram483_run8 : Option (Grid 11) := box17503_10_gram483_run8Rows.map Grid.ofRows
private theorem box17503_10_gram483_run8_eq : (box17503_10_gram483_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a92121a050a892769184)) = box17503_10_gram483_run8 := by decide +kernel

private def box17503_10_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram483_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_10_gram483_run16 : Option (Grid 11) := box17503_10_gram483_run16Rows.map Grid.ofRows
private theorem box17503_10_gram483_run16_eq : (box17503_10_gram483_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_10_gram483_run16 := by decide +kernel

private theorem box17503_10_gram483_run : box17503_10_gram481_right.bind (run row17503Orientation.signs 18 0x8094905292a1a9819031a92121a050a892769184954384a172a140a14381a081803121a0) = box17503_10_gram483_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905292a1a9819031a92121a050a892769184954384a172a140a14381a081803121a0 box17503_10_gram483_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1a9819031a92121a050a892769184 box17503_10_gram483_run8_eq (box17503_10_gram483_run16_eq))

def box17503_10_gram483 : Tree 11 := .close 18 0x8094905292a1a9819031a92121a050a892769184954384a172a140a14381a081803121a0
private theorem box17503_10_gram483_checked : box17503_10_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram481_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram483_run (by decide +kernel)

def box17503_10_gram481 : Tree 11 := .split 25 0xa28582a0a28582a0a28582a0a28582a0a285918382a0a08782a5938487a154a14381a25153a851a8918487a384a1a381a081 1 8 (162490318342379) box17503_10_gram482 box17503_10_gram483
private theorem box17503_10_gram481_checked : box17503_10_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram480_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram481_run box17503_10_gram481_left_eq box17503_10_gram481_right_eq box17503_10_gram482_checked box17503_10_gram483_checked

private def box17503_10_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram480_right.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381745182a070a8a087918387a175a154a1a25151a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram484_run0 : Option (Grid 11) := box17503_10_gram484_run0Rows.map Grid.ofRows
private theorem box17503_10_gram484_run0_eq : (box17503_10_gram480_right.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381745182a070a8a087918387a175a154a1a25151a8a984918487a384a1a381a081)) = box17503_10_gram484_run0 := by decide +kernel

private def box17503_10_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram484_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381745182a070a8a087918387a175a154a1))).map Grid.toRows)
private def box17503_10_gram484_run8 : Option (Grid 11) := box17503_10_gram484_run8Rows.map Grid.ofRows
private theorem box17503_10_gram484_run8_eq : (box17503_10_gram484_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381745182a070a8a087918387a175a154a1)) = box17503_10_gram484_run8 := by decide +kernel

private def box17503_10_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram484_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381))).map Grid.toRows)
private def box17503_10_gram484_run16 : Option (Grid 11) := box17503_10_gram484_run16Rows.map Grid.ofRows
private theorem box17503_10_gram484_run16_eq : (box17503_10_gram484_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381)) = box17503_10_gram484_run16 := by decide +kernel

private def box17503_10_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram484_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a09276a2859781))).map Grid.toRows)
private def box17503_10_gram484_run24 : Option (Grid 11) := box17503_10_gram484_run24Rows.map Grid.ofRows
private theorem box17503_10_gram484_run24_eq : (box17503_10_gram484_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a172a1a92121a09276a2859781)) = box17503_10_gram484_run24 := by decide +kernel

private def box17503_10_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram484_run24.bind (run row17503Orientation.signs 2 0x927697a4))).map Grid.toRows)
private def box17503_10_gram484_run32 : Option (Grid 11) := box17503_10_gram484_run32Rows.map Grid.ofRows
private theorem box17503_10_gram484_run32_eq : (box17503_10_gram484_run24.bind (run row17503Orientation.signs 2 0x927697a4)) = box17503_10_gram484_run32 := by decide +kernel

private theorem box17503_10_gram484_run : box17503_10_gram480_right.bind (run row17503Orientation.signs 34 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381745182a070a8a087918387a175a154a1a25151a8a984918487a384a1a381a081) = box17503_10_gram484_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381745182a070a8a087918387a175a154a1a25151a8a984918487a384a1a381a081 box17503_10_gram484_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381745182a070a8a087918387a175a154a1 box17503_10_gram484_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381 box17503_10_gram484_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a4976292a172a1a92121a09276a2859781 box17503_10_gram484_run24_eq (box17503_10_gram484_run32_eq))))

def box17503_10_gram484 : Tree 11 := .close 34 0x927697a4976292a172a1a92121a09276a2859781725182a021a0a087a285918374a19381745182a070a8a087918387a175a154a1a25151a8a984918487a384a1a381a081
private theorem box17503_10_gram484_checked : box17503_10_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram480_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram484_run (by decide +kernel)

def box17503_10_gram480 : Tree 11 := .split 2 0x51a4a371 8 10 (-86218335450391) box17503_10_gram481 box17503_10_gram484
private theorem box17503_10_gram480_checked : box17503_10_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram478_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram480_run box17503_10_gram480_left_eq box17503_10_gram480_right_eq box17503_10_gram481_checked box17503_10_gram484_checked

def box17503_10_gram478 : Tree 11 := .split 3 0xa083a3818031 1 10 (86218335450390) box17503_10_gram479 box17503_10_gram480
private theorem box17503_10_gram478_checked : box17503_10_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram477_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram478_run box17503_10_gram478_left_eq box17503_10_gram478_right_eq box17503_10_gram479_checked box17503_10_gram480_checked

private def box17503_10_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram477_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_10_gram485_run0 : Option (Grid 11) := box17503_10_gram485_run0Rows.map Grid.ofRows
private theorem box17503_10_gram485_run0_eq : (box17503_10_gram477_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram485_run0 := by decide +kernel

private theorem box17503_10_gram485_run : box17503_10_gram477_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram485_run0 :=
  box17503_10_gram485_run0_eq

private def box17503_10_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram485_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram485_left : Option (Grid 11) := box17503_10_gram485_leftRows.map Grid.ofRows
private theorem box17503_10_gram485_left_eq : splitChild? row17503Orientation.signs box17503_10_gram485_run0 0 0 1 10 (86218335450390) false = box17503_10_gram485_left := by decide +kernel

private def box17503_10_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram485_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram485_right : Option (Grid 11) := box17503_10_gram485_rightRows.map Grid.ofRows
private theorem box17503_10_gram485_right_eq : splitChild? row17503Orientation.signs box17503_10_gram485_run0 0 0 1 10 (86218335450390) true = box17503_10_gram485_right := by decide +kernel

private theorem box17503_10_gram486_run : box17503_10_gram485_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram485_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram485_left

private def box17503_10_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram485_left 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram486_left : Option (Grid 11) := box17503_10_gram486_leftRows.map Grid.ofRows
private theorem box17503_10_gram486_left_eq : splitChild? row17503Orientation.signs box17503_10_gram485_left 0 0 8 10 (-86218335450391) false = box17503_10_gram486_left := by decide +kernel

private def box17503_10_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram485_left 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram486_right : Option (Grid 11) := box17503_10_gram486_rightRows.map Grid.ofRows
private theorem box17503_10_gram486_right_eq : splitChild? row17503Orientation.signs box17503_10_gram485_left 0 0 8 10 (-86218335450391) true = box17503_10_gram486_right := by decide +kernel

private def box17503_10_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram486_left.bind (run row17503Orientation.signs 3 0xa08384a1a381))).map Grid.toRows)
private def box17503_10_gram487_run0 : Option (Grid 11) := box17503_10_gram487_run0Rows.map Grid.ofRows
private theorem box17503_10_gram487_run0_eq : (box17503_10_gram486_left.bind (run row17503Orientation.signs 3 0xa08384a1a381)) = box17503_10_gram487_run0 := by decide +kernel

private theorem box17503_10_gram487_run : box17503_10_gram486_left.bind (run row17503Orientation.signs 3 0xa08384a1a381) = box17503_10_gram487_run0 :=
  box17503_10_gram487_run0_eq

private def box17503_10_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram487_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram487_left : Option (Grid 11) := box17503_10_gram487_leftRows.map Grid.ofRows
private theorem box17503_10_gram487_left_eq : splitChild? row17503Orientation.signs box17503_10_gram487_run0 0 0 1 8 (186794272551659) false = box17503_10_gram487_left := by decide +kernel

private def box17503_10_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram487_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram487_right : Option (Grid 11) := box17503_10_gram487_rightRows.map Grid.ofRows
private theorem box17503_10_gram487_right_eq : splitChild? row17503Orientation.signs box17503_10_gram487_run0 0 0 1 8 (186794272551659) true = box17503_10_gram487_right := by decide +kernel

private def box17503_10_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram487_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a175a154a172a1a9814381a25153a851a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram488_run0 : Option (Grid 11) := box17503_10_gram488_run0Rows.map Grid.ofRows
private theorem box17503_10_gram488_run0_eq : (box17503_10_gram487_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a175a154a172a1a9814381a25153a851a89384918487a384a1a3814381a0818031)) = box17503_10_gram488_run0 := by decide +kernel

private def box17503_10_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram488_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a175a154a172a1a9814381a25153a851a8))).map Grid.toRows)
private def box17503_10_gram488_run8 : Option (Grid 11) := box17503_10_gram488_run8Rows.map Grid.ofRows
private theorem box17503_10_gram488_run8_eq : (box17503_10_gram488_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a175a154a172a1a9814381a25153a851a8)) = box17503_10_gram488_run8 := by decide +kernel

private def box17503_10_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram488_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a1))).map Grid.toRows)
private def box17503_10_gram488_run16 : Option (Grid 11) := box17503_10_gram488_run16Rows.map Grid.ofRows
private theorem box17503_10_gram488_run16_eq : (box17503_10_gram488_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a1)) = box17503_10_gram488_run16 := by decide +kernel

private def box17503_10_gram488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram488_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a1a251))).map Grid.toRows)
private def box17503_10_gram488_run24 : Option (Grid 11) := box17503_10_gram488_run24Rows.map Grid.ofRows
private theorem box17503_10_gram488_run24_eq : (box17503_10_gram488_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a192a1a251)) = box17503_10_gram488_run24 := by decide +kernel

private def box17503_10_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram488_run24.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_10_gram488_run32 : Option (Grid 11) := box17503_10_gram488_run32Rows.map Grid.ofRows
private theorem box17503_10_gram488_run32_eq : (box17503_10_gram488_run24.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_10_gram488_run32 := by decide +kernel

private theorem box17503_10_gram488_run : box17503_10_gram487_left.bind (run row17503Orientation.signs 35 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a175a154a172a1a9814381a25153a851a89384918487a384a1a3814381a0818031) = box17503_10_gram488_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a175a154a172a1a9814381a25153a851a89384918487a384a1a3814381a0818031 box17503_10_gram488_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a175a154a172a1a9814381a25153a851a8 box17503_10_gram488_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a1 box17503_10_gram488_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a28592859543976297a192a1a251 box17503_10_gram488_run24_eq (box17503_10_gram488_run32_eq))))

def box17503_10_gram488 : Tree 11 := .close 35 0x21a7219772969276a28592859543976297a192a1a251725182a021a0927697859384954387a175a154a172a1a9814381a25153a851a89384918487a384a1a3814381a0818031
private theorem box17503_10_gram488_checked : box17503_10_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram487_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram488_run (by decide +kernel)

private def box17503_10_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram487_right.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram489_run0 : Option (Grid 11) := box17503_10_gram489_run0Rows.map Grid.ofRows
private theorem box17503_10_gram489_run0_eq : (box17503_10_gram487_right.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a8918484a140a1a0818031)) = box17503_10_gram489_run0 := by decide +kernel

private def box17503_10_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram489_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a251725142a021a0938497a175a14381a251a9412150))).map Grid.toRows)
private def box17503_10_gram489_run8 : Option (Grid 11) := box17503_10_gram489_run8Rows.map Grid.ofRows
private theorem box17503_10_gram489_run8_eq : (box17503_10_gram489_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a251725142a021a0938497a175a14381a251a9412150)) = box17503_10_gram489_run8 := by decide +kernel

private def box17503_10_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram489_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a251725142a0))).map Grid.toRows)
private def box17503_10_gram489_run16 : Option (Grid 11) := box17503_10_gram489_run16Rows.map Grid.ofRows
private theorem box17503_10_gram489_run16_eq : (box17503_10_gram489_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a251725142a0)) = box17503_10_gram489_run16 := by decide +kernel

private def box17503_10_gram489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram489_run16.bind (run row17503Orientation.signs 3 0x439292a142a1))).map Grid.toRows)
private def box17503_10_gram489_run24 : Option (Grid 11) := box17503_10_gram489_run24Rows.map Grid.ofRows
private theorem box17503_10_gram489_run24_eq : (box17503_10_gram489_run16.bind (run row17503Orientation.signs 3 0x439292a142a1)) = box17503_10_gram489_run24 := by decide +kernel

private theorem box17503_10_gram489_run : box17503_10_gram487_right.bind (run row17503Orientation.signs 27 0x439292a142a1a25121a0321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a8918484a140a1a0818031) = box17503_10_gram489_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x439292a142a1a25121a0321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a8918484a140a1a0818031 box17503_10_gram489_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x439292a142a1a25121a0321021a99276a251725142a021a0938497a175a14381a251a9412150 box17503_10_gram489_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x439292a142a1a25121a0321021a99276a251725142a0 box17503_10_gram489_run16_eq (box17503_10_gram489_run24_eq)))

def box17503_10_gram489 : Tree 11 := .close 27 0x439292a142a1a25121a0321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a8918484a140a1a0818031
private theorem box17503_10_gram489_checked : box17503_10_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram487_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram489_run (by decide +kernel)

def box17503_10_gram487 : Tree 11 := .split 3 0xa08384a1a381 1 8 (186794272551659) box17503_10_gram488 box17503_10_gram489
private theorem box17503_10_gram487_checked : box17503_10_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram486_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram487_run box17503_10_gram487_left_eq box17503_10_gram487_right_eq box17503_10_gram488_checked box17503_10_gram489_checked

private def box17503_10_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram486_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a083a381))).map Grid.toRows)
private def box17503_10_gram490_run0 : Option (Grid 11) := box17503_10_gram490_run0Rows.map Grid.ofRows
private theorem box17503_10_gram490_run0_eq : (box17503_10_gram486_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a083a381)) = box17503_10_gram490_run0 := by decide +kernel

private def box17503_10_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram490_run0.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_10_gram490_run8 : Option (Grid 11) := box17503_10_gram490_run8Rows.map Grid.ofRows
private theorem box17503_10_gram490_run8_eq : (box17503_10_gram490_run0.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_10_gram490_run8 := by decide +kernel

private theorem box17503_10_gram490_run : box17503_10_gram486_right.bind (run row17503Orientation.signs 9 0x87a187a575a1a25151a8518353a8a083a381) = box17503_10_gram490_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a187a575a1a25151a8518353a8a083a381 box17503_10_gram490_run0_eq (box17503_10_gram490_run8_eq)

private def box17503_10_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram490_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram490_left : Option (Grid 11) := box17503_10_gram490_leftRows.map Grid.ofRows
private theorem box17503_10_gram490_left_eq : splitChild? row17503Orientation.signs box17503_10_gram490_run8 0 0 1 8 (186794272551659) false = box17503_10_gram490_left := by decide +kernel

private def box17503_10_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram490_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram490_right : Option (Grid 11) := box17503_10_gram490_rightRows.map Grid.ofRows
private theorem box17503_10_gram490_right_eq : splitChild? row17503Orientation.signs box17503_10_gram490_run8 0 0 1 8 (186794272551659) true = box17503_10_gram490_right := by decide +kernel

private def box17503_10_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram490_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a9819781a2517251215051a850a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_10_gram491_run0 : Option (Grid 11) := box17503_10_gram491_run0Rows.map Grid.ofRows
private theorem box17503_10_gram491_run0_eq : (box17503_10_gram490_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a9819781a2517251215051a850a8918487a184a1a0818031)) = box17503_10_gram491_run0 := by decide +kernel

private def box17503_10_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram491_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a9819781a2517251))).map Grid.toRows)
private def box17503_10_gram491_run8 : Option (Grid 11) := box17503_10_gram491_run8Rows.map Grid.ofRows
private theorem box17503_10_gram491_run8_eq : (box17503_10_gram491_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a9819781a2517251)) = box17503_10_gram491_run8 := by decide +kernel

private theorem box17503_10_gram491_run : box17503_10_gram490_left.bind (run row17503Orientation.signs 16 0x512021a9927697a1a9819781a2517251215051a850a8918487a184a1a0818031) = box17503_10_gram491_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a9927697a1a9819781a2517251215051a850a8918487a184a1a0818031 box17503_10_gram491_run0_eq (box17503_10_gram491_run8_eq)

def box17503_10_gram491 : Tree 11 := .close 16 0x512021a9927697a1a9819781a2517251215051a850a8918487a184a1a0818031
private theorem box17503_10_gram491_checked : box17503_10_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram490_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram491_run (by decide +kernel)

private def box17503_10_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram490_right.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0729692769785a285928591839543725182a021a0a285938475a154a1438182a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram492_run0 : Option (Grid 11) := box17503_10_gram492_run0Rows.map Grid.ofRows
private theorem box17503_10_gram492_run0_eq : (box17503_10_gram490_right.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0729692769785a285928591839543725182a021a0a285938475a154a1438182a053a851a8918484a1a381a0818031)) = box17503_10_gram492_run0 := by decide +kernel

private def box17503_10_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram492_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0729692769785a285928591839543725182a021a0a285938475a154a14381))).map Grid.toRows)
private def box17503_10_gram492_run8 : Option (Grid 11) := box17503_10_gram492_run8Rows.map Grid.ofRows
private theorem box17503_10_gram492_run8_eq : (box17503_10_gram492_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0729692769785a285928591839543725182a021a0a285938475a154a14381)) = box17503_10_gram492_run8 := by decide +kernel

private def box17503_10_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram492_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0729692769785a285928591839543))).map Grid.toRows)
private def box17503_10_gram492_run16 : Option (Grid 11) := box17503_10_gram492_run16Rows.map Grid.ofRows
private theorem box17503_10_gram492_run16_eq : (box17503_10_gram492_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0729692769785a285928591839543)) = box17503_10_gram492_run16 := by decide +kernel

private def box17503_10_gram492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram492_run16.bind (run row17503Orientation.signs 6 0x976297a192a17251a941a921))).map Grid.toRows)
private def box17503_10_gram492_run24 : Option (Grid 11) := box17503_10_gram492_run24Rows.map Grid.ofRows
private theorem box17503_10_gram492_run24_eq : (box17503_10_gram492_run16.bind (run row17503Orientation.signs 6 0x976297a192a17251a941a921)) = box17503_10_gram492_run24 := by decide +kernel

private theorem box17503_10_gram492_run : box17503_10_gram490_right.bind (run row17503Orientation.signs 30 0x976297a192a17251a941a92121a0729692769785a285928591839543725182a021a0a285938475a154a1438182a053a851a8918484a1a381a0818031) = box17503_10_gram492_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x976297a192a17251a941a92121a0729692769785a285928591839543725182a021a0a285938475a154a1438182a053a851a8918484a1a381a0818031 box17503_10_gram492_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x976297a192a17251a941a92121a0729692769785a285928591839543725182a021a0a285938475a154a14381 box17503_10_gram492_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a17251a941a92121a0729692769785a285928591839543 box17503_10_gram492_run16_eq (box17503_10_gram492_run24_eq)))

def box17503_10_gram492 : Tree 11 := .close 30 0x976297a192a17251a941a92121a0729692769785a285928591839543725182a021a0a285938475a154a1438182a053a851a8918484a1a381a0818031
private theorem box17503_10_gram492_checked : box17503_10_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram490_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram492_run (by decide +kernel)

def box17503_10_gram490 : Tree 11 := .split 9 0x87a187a575a1a25151a8518353a8a083a381 1 8 (186794272551659) box17503_10_gram491 box17503_10_gram492
private theorem box17503_10_gram490_checked : box17503_10_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram486_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram490_run box17503_10_gram490_left_eq box17503_10_gram490_right_eq box17503_10_gram491_checked box17503_10_gram492_checked

def box17503_10_gram486 : Tree 11 := .split 0 0x0 8 10 (-86218335450391) box17503_10_gram487 box17503_10_gram490
private theorem box17503_10_gram486_checked : box17503_10_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram485_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram486_run box17503_10_gram486_left_eq box17503_10_gram486_right_eq box17503_10_gram487_checked box17503_10_gram490_checked

private def box17503_10_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram485_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_10_gram493_run0 : Option (Grid 11) := box17503_10_gram493_run0Rows.map Grid.ofRows
private theorem box17503_10_gram493_run0_eq : (box17503_10_gram485_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_10_gram493_run0 := by decide +kernel

private theorem box17503_10_gram493_run : box17503_10_gram485_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_10_gram493_run0 :=
  box17503_10_gram493_run0_eq

private def box17503_10_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram493_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram493_left : Option (Grid 11) := box17503_10_gram493_leftRows.map Grid.ofRows
private theorem box17503_10_gram493_left_eq : splitChild? row17503Orientation.signs box17503_10_gram493_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram493_left := by decide +kernel

private def box17503_10_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram493_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram493_right : Option (Grid 11) := box17503_10_gram493_rightRows.map Grid.ofRows
private theorem box17503_10_gram493_right_eq : splitChild? row17503Orientation.signs box17503_10_gram493_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram493_right := by decide +kernel

private def box17503_10_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram493_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_10_gram494_run0 : Option (Grid 11) := box17503_10_gram494_run0Rows.map Grid.ofRows
private theorem box17503_10_gram494_run0_eq : (box17503_10_gram493_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_10_gram494_run0 := by decide +kernel

private theorem box17503_10_gram494_run : box17503_10_gram493_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_10_gram494_run0 :=
  box17503_10_gram494_run0_eq

private def box17503_10_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram494_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram494_left : Option (Grid 11) := box17503_10_gram494_leftRows.map Grid.ofRows
private theorem box17503_10_gram494_left_eq : splitChild? row17503Orientation.signs box17503_10_gram494_run0 0 0 1 8 (186794272551659) false = box17503_10_gram494_left := by decide +kernel

private def box17503_10_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram494_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram494_right : Option (Grid 11) := box17503_10_gram494_rightRows.map Grid.ofRows
private theorem box17503_10_gram494_right_eq : splitChild? row17503Orientation.signs box17503_10_gram494_run0 0 0 1 8 (186794272551659) true = box17503_10_gram494_right := by decide +kernel

private def box17503_10_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram494_left.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a285725182a021a0a980a28582a0908475a1a251903151a89384918484a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram495_run0 : Option (Grid 11) := box17503_10_gram495_run0Rows.map Grid.ofRows
private theorem box17503_10_gram495_run0_eq : (box17503_10_gram494_left.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a285725182a021a0a980a28582a0908475a1a251903151a89384918484a140a1a0818031)) = box17503_10_gram495_run0 := by decide +kernel

private def box17503_10_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram495_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a285725182a021a0a980a28582a0908475a1a251))).map Grid.toRows)
private def box17503_10_gram495_run8 : Option (Grid 11) := box17503_10_gram495_run8Rows.map Grid.ofRows
private theorem box17503_10_gram495_run8_eq : (box17503_10_gram495_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a285725182a021a0a980a28582a0908475a1a251)) = box17503_10_gram495_run8 := by decide +kernel

private def box17503_10_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram495_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a2857251))).map Grid.toRows)
private def box17503_10_gram495_run16 : Option (Grid 11) := box17503_10_gram495_run16Rows.map Grid.ofRows
private theorem box17503_10_gram495_run16_eq : (box17503_10_gram495_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a94191a221a09276a2857251)) = box17503_10_gram495_run16 := by decide +kernel

private def box17503_10_gram495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram495_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_10_gram495_run24 : Option (Grid 11) := box17503_10_gram495_run24Rows.map Grid.ofRows
private theorem box17503_10_gram495_run24_eq : (box17503_10_gram495_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_10_gram495_run24 := by decide +kernel

private theorem box17503_10_gram495_run : box17503_10_gram494_left.bind (run row17503Orientation.signs 25 0x927697a192a1a94191a221a09276a285725182a021a0a980a28582a0908475a1a251903151a89384918484a140a1a0818031) = box17503_10_gram495_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x927697a192a1a94191a221a09276a285725182a021a0a980a28582a0908475a1a251903151a89384918484a140a1a0818031 box17503_10_gram495_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x927697a192a1a94191a221a09276a285725182a021a0a980a28582a0908475a1a251 box17503_10_gram495_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a94191a221a09276a2857251 box17503_10_gram495_run16_eq (box17503_10_gram495_run24_eq)))

def box17503_10_gram495 : Tree 11 := .close 25 0x927697a192a1a94191a221a09276a285725182a021a0a980a28582a0908475a1a251903151a89384918484a140a1a0818031
private theorem box17503_10_gram495_checked : box17503_10_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram494_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram495_run (by decide +kernel)

private def box17503_10_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram494_right.bind (run row17503Orientation.signs 2 0x91a88031))).map Grid.toRows)
private def box17503_10_gram496_run0 : Option (Grid 11) := box17503_10_gram496_run0Rows.map Grid.ofRows
private theorem box17503_10_gram496_run0_eq : (box17503_10_gram494_right.bind (run row17503Orientation.signs 2 0x91a88031)) = box17503_10_gram496_run0 := by decide +kernel

private theorem box17503_10_gram496_run : box17503_10_gram494_right.bind (run row17503Orientation.signs 2 0x91a88031) = box17503_10_gram496_run0 :=
  box17503_10_gram496_run0_eq

private def box17503_10_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram496_run0 0 0 1 10 (92480997350718) false).map Grid.toRows)
private def box17503_10_gram496_left : Option (Grid 11) := box17503_10_gram496_leftRows.map Grid.ofRows
private theorem box17503_10_gram496_left_eq : splitChild? row17503Orientation.signs box17503_10_gram496_run0 0 0 1 10 (92480997350718) false = box17503_10_gram496_left := by decide +kernel

private def box17503_10_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram496_run0 0 0 1 10 (92480997350718) true).map Grid.toRows)
private def box17503_10_gram496_right : Option (Grid 11) := box17503_10_gram496_rightRows.map Grid.ofRows
private theorem box17503_10_gram496_right_eq : splitChild? row17503Orientation.signs box17503_10_gram496_run0 0 0 1 10 (92480997350718) true = box17503_10_gram496_right := by decide +kernel

private def box17503_10_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram496_left.bind (run row17503Orientation.signs 8 0x429882a77296927692a142a1a251725142a021a0729682a597a187a175a192a1a251a941215051a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram497_run0 : Option (Grid 11) := box17503_10_gram497_run0Rows.map Grid.ofRows
private theorem box17503_10_gram497_run0_eq : (box17503_10_gram496_left.bind (run row17503Orientation.signs 8 0x429882a77296927692a142a1a251725142a021a0729682a597a187a175a192a1a251a941215051a850a8918487a384a1a381a081)) = box17503_10_gram497_run0 := by decide +kernel

private def box17503_10_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram497_run0.bind (run row17503Orientation.signs 8 0x429882a77296927692a142a1a251725142a021a0729682a597a187a175a192a1a251a941))).map Grid.toRows)
private def box17503_10_gram497_run8 : Option (Grid 11) := box17503_10_gram497_run8Rows.map Grid.ofRows
private theorem box17503_10_gram497_run8_eq : (box17503_10_gram497_run0.bind (run row17503Orientation.signs 8 0x429882a77296927692a142a1a251725142a021a0729682a597a187a175a192a1a251a941)) = box17503_10_gram497_run8 := by decide +kernel

private def box17503_10_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram497_run8.bind (run row17503Orientation.signs 8 0x429882a77296927692a142a1a251725142a021a0))).map Grid.toRows)
private def box17503_10_gram497_run16 : Option (Grid 11) := box17503_10_gram497_run16Rows.map Grid.ofRows
private theorem box17503_10_gram497_run16_eq : (box17503_10_gram497_run8.bind (run row17503Orientation.signs 8 0x429882a77296927692a142a1a251725142a021a0)) = box17503_10_gram497_run16 := by decide +kernel

private def box17503_10_gram497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram497_run16.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_10_gram497_run24 : Option (Grid 11) := box17503_10_gram497_run24Rows.map Grid.ofRows
private theorem box17503_10_gram497_run24_eq : (box17503_10_gram497_run16.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_10_gram497_run24 := by decide +kernel

private theorem box17503_10_gram497_run : box17503_10_gram496_left.bind (run row17503Orientation.signs 26 0x429882a77296927692a142a1a251725142a021a0729682a597a187a175a192a1a251a941215051a850a8918487a384a1a381a081) = box17503_10_gram497_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x429882a77296927692a142a1a251725142a021a0729682a597a187a175a192a1a251a941215051a850a8918487a384a1a381a081 box17503_10_gram497_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x429882a77296927692a142a1a251725142a021a0729682a597a187a175a192a1a251a941 box17503_10_gram497_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a77296927692a142a1a251725142a021a0 box17503_10_gram497_run16_eq (box17503_10_gram497_run24_eq)))

def box17503_10_gram497 : Tree 11 := .close 26 0x429882a77296927692a142a1a251725142a021a0729682a597a187a175a192a1a251a941215051a850a8918487a384a1a381a081
private theorem box17503_10_gram497_checked : box17503_10_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram496_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram497_run (by decide +kernel)

private def box17503_10_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram496_right.bind (run row17503Orientation.signs 8 0x934242a1a25121a05120a210321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a851a4918484a1a081))).map Grid.toRows)
private def box17503_10_gram498_run0 : Option (Grid 11) := box17503_10_gram498_run0Rows.map Grid.ofRows
private theorem box17503_10_gram498_run0_eq : (box17503_10_gram496_right.bind (run row17503Orientation.signs 8 0x934242a1a25121a05120a210321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a851a4918484a1a081)) = box17503_10_gram498_run0 := by decide +kernel

private def box17503_10_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram498_run0.bind (run row17503Orientation.signs 8 0x934242a1a25121a05120a210321021a99276a251725142a021a0938497a175a14381a251a941))).map Grid.toRows)
private def box17503_10_gram498_run8 : Option (Grid 11) := box17503_10_gram498_run8Rows.map Grid.ofRows
private theorem box17503_10_gram498_run8_eq : (box17503_10_gram498_run0.bind (run row17503Orientation.signs 8 0x934242a1a25121a05120a210321021a99276a251725142a021a0938497a175a14381a251a941)) = box17503_10_gram498_run8 := by decide +kernel

private def box17503_10_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram498_run8.bind (run row17503Orientation.signs 8 0x934242a1a25121a05120a210321021a99276a2517251))).map Grid.toRows)
private def box17503_10_gram498_run16 : Option (Grid 11) := box17503_10_gram498_run16Rows.map Grid.ofRows
private theorem box17503_10_gram498_run16_eq : (box17503_10_gram498_run8.bind (run row17503Orientation.signs 8 0x934242a1a25121a05120a210321021a99276a2517251)) = box17503_10_gram498_run16 := by decide +kernel

private def box17503_10_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram498_run16.bind (run row17503Orientation.signs 3 0x934242a1a251))).map Grid.toRows)
private def box17503_10_gram498_run24 : Option (Grid 11) := box17503_10_gram498_run24Rows.map Grid.ofRows
private theorem box17503_10_gram498_run24_eq : (box17503_10_gram498_run16.bind (run row17503Orientation.signs 3 0x934242a1a251)) = box17503_10_gram498_run24 := by decide +kernel

private theorem box17503_10_gram498_run : box17503_10_gram496_right.bind (run row17503Orientation.signs 27 0x934242a1a25121a05120a210321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a851a4918484a1a081) = box17503_10_gram498_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x934242a1a25121a05120a210321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a851a4918484a1a081 box17503_10_gram498_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x934242a1a25121a05120a210321021a99276a251725142a021a0938497a175a14381a251a941 box17503_10_gram498_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x934242a1a25121a05120a210321021a99276a2517251 box17503_10_gram498_run16_eq (box17503_10_gram498_run24_eq)))

def box17503_10_gram498 : Tree 11 := .close 27 0x934242a1a25121a05120a210321021a99276a251725142a021a0938497a175a14381a251a941215091a851a850a851a4918484a1a081
private theorem box17503_10_gram498_checked : box17503_10_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram496_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram498_run (by decide +kernel)

def box17503_10_gram496 : Tree 11 := .split 2 0x91a88031 1 10 (92480997350718) box17503_10_gram497 box17503_10_gram498
private theorem box17503_10_gram496_checked : box17503_10_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram494_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram496_run box17503_10_gram496_left_eq box17503_10_gram496_right_eq box17503_10_gram497_checked box17503_10_gram498_checked

def box17503_10_gram494 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (186794272551659) box17503_10_gram495 box17503_10_gram496
private theorem box17503_10_gram494_checked : box17503_10_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram493_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram494_run box17503_10_gram494_left_eq box17503_10_gram494_right_eq box17503_10_gram495_checked box17503_10_gram496_checked

private def box17503_10_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram493_right.bind (run row17503Orientation.signs 7 0x74a1745175a154a151a8a083a381))).map Grid.toRows)
private def box17503_10_gram499_run0 : Option (Grid 11) := box17503_10_gram499_run0Rows.map Grid.ofRows
private theorem box17503_10_gram499_run0_eq : (box17503_10_gram493_right.bind (run row17503Orientation.signs 7 0x74a1745175a154a151a8a083a381)) = box17503_10_gram499_run0 := by decide +kernel

private theorem box17503_10_gram499_run : box17503_10_gram493_right.bind (run row17503Orientation.signs 7 0x74a1745175a154a151a8a083a381) = box17503_10_gram499_run0 :=
  box17503_10_gram499_run0_eq

private def box17503_10_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram499_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram499_left : Option (Grid 11) := box17503_10_gram499_leftRows.map Grid.ofRows
private theorem box17503_10_gram499_left_eq : splitChild? row17503Orientation.signs box17503_10_gram499_run0 0 0 1 8 (186794272551659) false = box17503_10_gram499_left := by decide +kernel

private def box17503_10_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram499_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram499_right : Option (Grid 11) := box17503_10_gram499_rightRows.map Grid.ofRows
private theorem box17503_10_gram499_right_eq : splitChild? row17503Orientation.signs box17503_10_gram499_run0 0 0 1 8 (186794272551659) true = box17503_10_gram499_right := by decide +kernel

private def box17503_10_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram499_left.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a154a1a98143814081a2519031215053a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_10_gram500_run0 : Option (Grid 11) := box17503_10_gram500_run0Rows.map Grid.ofRows
private theorem box17503_10_gram500_run0_eq : (box17503_10_gram499_left.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a154a1a98143814081a2519031215053a851a850a89384918484a14381a0818031)) = box17503_10_gram500_run0 := by decide +kernel

private def box17503_10_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram500_run0.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a154a1a98143814081a2519031215053a8))).map Grid.toRows)
private def box17503_10_gram500_run8 : Option (Grid 11) := box17503_10_gram500_run8Rows.map Grid.ofRows
private theorem box17503_10_gram500_run8_eq : (box17503_10_gram500_run0.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a154a1a98143814081a2519031215053a8)) = box17503_10_gram500_run8 := by decide +kernel

private def box17503_10_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram500_run8.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a1))).map Grid.toRows)
private def box17503_10_gram500_run16 : Option (Grid 11) := box17503_10_gram500_run16Rows.map Grid.ofRows
private theorem box17503_10_gram500_run16_eq : (box17503_10_gram500_run8.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a1)) = box17503_10_gram500_run16 := by decide +kernel

private def box17503_10_gram500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram500_run16.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a0))).map Grid.toRows)
private def box17503_10_gram500_run24 : Option (Grid 11) := box17503_10_gram500_run24Rows.map Grid.ofRows
private theorem box17503_10_gram500_run24_eq : (box17503_10_gram500_run16.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a0)) = box17503_10_gram500_run24 := by decide +kernel

private def box17503_10_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram500_run24.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a84298))).map Grid.toRows)
private def box17503_10_gram500_run32 : Option (Grid 11) := box17503_10_gram500_run32Rows.map Grid.ofRows
private theorem box17503_10_gram500_run32_eq : (box17503_10_gram500_run24.bind (run row17503Orientation.signs 8 0x9276928597a48294954342a182a021a0a92053a84298)) = box17503_10_gram500_run32 := by decide +kernel

private def box17503_10_gram500_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram500_run32.bind (run row17503Orientation.signs 3 0x9276928597a4))).map Grid.toRows)
private def box17503_10_gram500_run40 : Option (Grid 11) := box17503_10_gram500_run40Rows.map Grid.ofRows
private theorem box17503_10_gram500_run40_eq : (box17503_10_gram500_run32.bind (run row17503Orientation.signs 3 0x9276928597a4)) = box17503_10_gram500_run40 := by decide +kernel

private theorem box17503_10_gram500_run : box17503_10_gram499_left.bind (run row17503Orientation.signs 43 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a154a1a98143814081a2519031215053a851a850a89384918484a14381a0818031) = box17503_10_gram500_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a154a1a98143814081a2519031215053a851a850a89384918484a14381a0818031 box17503_10_gram500_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a154a1a98143814081a2519031215053a8 box17503_10_gram500_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a1 box17503_10_gram500_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a0 box17503_10_gram500_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9276928597a48294954342a182a021a0a92053a84298 box17503_10_gram500_run32_eq (box17503_10_gram500_run40_eq)))))

def box17503_10_gram500 : Tree 11 := .close 43 0x9276928597a48294954342a182a021a0a92053a842989276a285905292a172514251a32182a021a0a28582a0938490849183954375a154a1a98143814081a2519031215053a851a850a89384918484a14381a0818031
private theorem box17503_10_gram500_checked : box17503_10_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram499_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram500_run (by decide +kernel)

private def box17503_10_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram499_right.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a25121a075a1a25191a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_10_gram501_run0 : Option (Grid 11) := box17503_10_gram501_run0Rows.map Grid.ofRows
private theorem box17503_10_gram501_run0_eq : (box17503_10_gram499_right.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a25121a075a1a25191a851a8918484a1a0818031)) = box17503_10_gram501_run0 := by decide +kernel

private def box17503_10_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram501_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a25121a0))).map Grid.toRows)
private def box17503_10_gram501_run8 : Option (Grid 11) := box17503_10_gram501_run8Rows.map Grid.ofRows
private theorem box17503_10_gram501_run8_eq : (box17503_10_gram501_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a25121a0)) = box17503_10_gram501_run8 := by decide +kernel

private theorem box17503_10_gram501_run : box17503_10_gram499_right.bind (run row17503Orientation.signs 16 0x725121a0a28582a0a28582a0a25121a075a1a25191a851a8918484a1a0818031) = box17503_10_gram501_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x725121a0a28582a0a28582a0a25121a075a1a25191a851a8918484a1a0818031 box17503_10_gram501_run0_eq (box17503_10_gram501_run8_eq)

private def box17503_10_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram501_run8 0 0 1 10 (92480997350718) false).map Grid.toRows)
private def box17503_10_gram501_left : Option (Grid 11) := box17503_10_gram501_leftRows.map Grid.ofRows
private theorem box17503_10_gram501_left_eq : splitChild? row17503Orientation.signs box17503_10_gram501_run8 0 0 1 10 (92480997350718) false = box17503_10_gram501_left := by decide +kernel

private def box17503_10_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram501_run8 0 0 1 10 (92480997350718) true).map Grid.toRows)
private def box17503_10_gram501_right : Option (Grid 11) := box17503_10_gram501_rightRows.map Grid.ofRows
private theorem box17503_10_gram501_right_eq : splitChild? row17503Orientation.signs box17503_10_gram501_run8 0 0 1 10 (92480997350718) true = box17503_10_gram501_right := by decide +kernel

private def box17503_10_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram501_left.bind (run row17503Orientation.signs 7 0xa21021a99276918497a184a1a941))).map Grid.toRows)
private def box17503_10_gram502_run0 : Option (Grid 11) := box17503_10_gram502_run0Rows.map Grid.ofRows
private theorem box17503_10_gram502_run0_eq : (box17503_10_gram501_left.bind (run row17503Orientation.signs 7 0xa21021a99276918497a184a1a941)) = box17503_10_gram502_run0 := by decide +kernel

private theorem box17503_10_gram502_run : box17503_10_gram501_left.bind (run row17503Orientation.signs 7 0xa21021a99276918497a184a1a941) = box17503_10_gram502_run0 :=
  box17503_10_gram502_run0_eq

def box17503_10_gram502 : Tree 11 := .close 7 0xa21021a99276918497a184a1a941
private theorem box17503_10_gram502_checked : box17503_10_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram501_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram502_run (by decide +kernel)

private def box17503_10_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram501_right.bind (run row17503Orientation.signs 8 0x512021a951a850a89276918497a184a1a081a941))).map Grid.toRows)
private def box17503_10_gram503_run0 : Option (Grid 11) := box17503_10_gram503_run0Rows.map Grid.ofRows
private theorem box17503_10_gram503_run0_eq : (box17503_10_gram501_right.bind (run row17503Orientation.signs 8 0x512021a951a850a89276918497a184a1a081a941)) = box17503_10_gram503_run0 := by decide +kernel

private def box17503_10_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram503_run0.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_10_gram503_run8 : Option (Grid 11) := box17503_10_gram503_run8Rows.map Grid.ofRows
private theorem box17503_10_gram503_run8_eq : (box17503_10_gram503_run0.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_10_gram503_run8 := by decide +kernel

private theorem box17503_10_gram503_run : box17503_10_gram501_right.bind (run row17503Orientation.signs 10 0x512021a951a850a89276918497a184a1a081a941) = box17503_10_gram503_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512021a951a850a89276918497a184a1a081a941 box17503_10_gram503_run0_eq (box17503_10_gram503_run8_eq)

def box17503_10_gram503 : Tree 11 := .close 10 0x512021a951a850a89276918497a184a1a081a941
private theorem box17503_10_gram503_checked : box17503_10_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram501_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram503_run (by decide +kernel)

def box17503_10_gram501 : Tree 11 := .split 16 0x725121a0a28582a0a28582a0a25121a075a1a25191a851a8918484a1a0818031 1 10 (92480997350718) box17503_10_gram502 box17503_10_gram503
private theorem box17503_10_gram501_checked : box17503_10_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram499_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram501_run box17503_10_gram501_left_eq box17503_10_gram501_right_eq box17503_10_gram502_checked box17503_10_gram503_checked

def box17503_10_gram499 : Tree 11 := .split 7 0x74a1745175a154a151a8a083a381 1 8 (186794272551659) box17503_10_gram500 box17503_10_gram501
private theorem box17503_10_gram499_checked : box17503_10_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram493_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram499_run box17503_10_gram499_left_eq box17503_10_gram499_right_eq box17503_10_gram500_checked box17503_10_gram501_checked

def box17503_10_gram493 : Tree 11 := .split 1 0x51a4 8 10 (-86218335450391) box17503_10_gram494 box17503_10_gram499
private theorem box17503_10_gram493_checked : box17503_10_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram485_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram493_run box17503_10_gram493_left_eq box17503_10_gram493_right_eq box17503_10_gram494_checked box17503_10_gram499_checked

def box17503_10_gram485 : Tree 11 := .split 1 0x8431 1 10 (86218335450390) box17503_10_gram486 box17503_10_gram493
private theorem box17503_10_gram485_checked : box17503_10_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram477_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram485_run box17503_10_gram485_left_eq box17503_10_gram485_right_eq box17503_10_gram486_checked box17503_10_gram493_checked

def box17503_10_gram477 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram478 box17503_10_gram485
theorem box17503_10_gram477_checked : box17503_10_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram476_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram477_run box17503_10_gram477_left_eq box17503_10_gram477_right_eq box17503_10_gram478_checked box17503_10_gram485_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
