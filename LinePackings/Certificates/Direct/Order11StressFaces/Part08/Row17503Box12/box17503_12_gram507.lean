module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram507_run : box17503_12_gram506_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram506_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram506_left

private def box17503_12_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram506_left 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram507_left : Option (Grid 11) := box17503_12_gram507_leftRows.map Grid.ofRows
private theorem box17503_12_gram507_left_eq : splitChild? row17503Orientation.signs box17503_12_gram506_left 0 0 8 10 (-75534551577466) false = box17503_12_gram507_left := by decide +kernel

private def box17503_12_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram506_left 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram507_right : Option (Grid 11) := box17503_12_gram507_rightRows.map Grid.ofRows
private theorem box17503_12_gram507_right_eq : splitChild? row17503Orientation.signs box17503_12_gram506_left 0 0 8 10 (-75534551577466) true = box17503_12_gram507_right := by decide +kernel

private theorem box17503_12_gram508_run : box17503_12_gram507_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram507_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram507_left

private def box17503_12_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram507_left 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram508_left : Option (Grid 11) := box17503_12_gram508_leftRows.map Grid.ofRows
private theorem box17503_12_gram508_left_eq : splitChild? row17503Orientation.signs box17503_12_gram507_left 0 0 1 8 (175674654394200) false = box17503_12_gram508_left := by decide +kernel

private def box17503_12_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram507_left 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram508_right : Option (Grid 11) := box17503_12_gram508_rightRows.map Grid.ofRows
private theorem box17503_12_gram508_right_eq : splitChild? row17503Orientation.signs box17503_12_gram507_left 0 0 1 8 (175674654394200) true = box17503_12_gram508_right := by decide +kernel

private def box17503_12_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram508_left.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a140a1938182a0a08787a575a1a25151a870a85183a08153a887a3a083a3818031))).map Grid.toRows)
private def box17503_12_gram509_run0 : Option (Grid 11) := box17503_12_gram509_run0Rows.map Grid.ofRows
private theorem box17503_12_gram509_run0_eq : (box17503_12_gram508_left.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a140a1938182a0a08787a575a1a25151a870a85183a08153a887a3a083a3818031)) = box17503_12_gram509_run0 := by decide +kernel

private def box17503_12_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram509_run0.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a140a1938182a0a08787a575a1a25151a8))).map Grid.toRows)
private def box17503_12_gram509_run8 : Option (Grid 11) := box17503_12_gram509_run8Rows.map Grid.ofRows
private theorem box17503_12_gram509_run8_eq : (box17503_12_gram509_run0.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a140a1938182a0a08787a575a1a25151a8)) = box17503_12_gram509_run8 := by decide +kernel

private def box17503_12_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram509_run8.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a1))).map Grid.toRows)
private def box17503_12_gram509_run16 : Option (Grid 11) := box17503_12_gram509_run16Rows.map Grid.ofRows
private theorem box17503_12_gram509_run16_eq : (box17503_12_gram509_run8.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a1)) = box17503_12_gram509_run16 := by decide +kernel

private def box17503_12_gram509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram509_run16.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a197817481))).map Grid.toRows)
private def box17503_12_gram509_run24 : Option (Grid 11) := box17503_12_gram509_run24Rows.map Grid.ofRows
private theorem box17503_12_gram509_run24_eq : (box17503_12_gram509_run16.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a197817481)) = box17503_12_gram509_run24 := by decide +kernel

private def box17503_12_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram509_run24.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a051875087))).map Grid.toRows)
private def box17503_12_gram509_run32 : Option (Grid 11) := box17503_12_gram509_run32Rows.map Grid.ofRows
private theorem box17503_12_gram509_run32_eq : (box17503_12_gram509_run24.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a051875087)) = box17503_12_gram509_run32 := by decide +kernel

private def box17503_12_gram509_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram509_run32.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a285))).map Grid.toRows)
private def box17503_12_gram509_run40 : Option (Grid 11) := box17503_12_gram509_run40Rows.map Grid.ofRows
private theorem box17503_12_gram509_run40_eq : (box17503_12_gram509_run32.bind (run row17503Orientation.signs 8 0x729697a492a442a1a25172514251a92121a0a98042969276a285)) = box17503_12_gram509_run40 := by decide +kernel

private def box17503_12_gram509_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram509_run40.bind (run row17503Orientation.signs 5 0x729697a492a442a1a251))).map Grid.toRows)
private def box17503_12_gram509_run48 : Option (Grid 11) := box17503_12_gram509_run48Rows.map Grid.ofRows
private theorem box17503_12_gram509_run48_eq : (box17503_12_gram509_run40.bind (run row17503Orientation.signs 5 0x729697a492a442a1a251)) = box17503_12_gram509_run48 := by decide +kernel

private theorem box17503_12_gram509_run : box17503_12_gram508_left.bind (run row17503Orientation.signs 53 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a140a1938182a0a08787a575a1a25151a870a85183a08153a887a3a083a3818031) = box17503_12_gram509_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a140a1938182a0a08787a575a1a25151a870a85183a08153a887a3a083a3818031 box17503_12_gram509_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a140a1938182a0a08787a575a1a25151a8 box17503_12_gram509_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a1 box17503_12_gram509_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a197817481 box17503_12_gram509_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a051875087 box17503_12_gram509_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x729697a492a442a1a25172514251a92121a0a98042969276a285 box17503_12_gram509_run40_eq (box17503_12_gram509_run48_eq))))))

def box17503_12_gram509 : Tree 11 := .close 53 0x729697a492a442a1a25172514251a92121a0a98042969276a2857285905275a154a1904182a0518750879276a285728550a275a174a19781748184a082a05187a087a2859183708387a140a1938182a0a08787a575a1a25151a870a85183a08153a887a3a083a3818031
private theorem box17503_12_gram509_checked : box17503_12_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram508_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram509_run (by decide +kernel)

private def box17503_12_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram508_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031))).map Grid.toRows)
private def box17503_12_gram510_run0 : Option (Grid 11) := box17503_12_gram510_run0Rows.map Grid.ofRows
private theorem box17503_12_gram510_run0_eq : (box17503_12_gram508_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031)) = box17503_12_gram510_run0 := by decide +kernel

private theorem box17503_12_gram510_run : box17503_12_gram508_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031) = box17503_12_gram510_run0 :=
  box17503_12_gram510_run0_eq

private def box17503_12_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram510_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram510_left : Option (Grid 11) := box17503_12_gram510_leftRows.map Grid.ofRows
private theorem box17503_12_gram510_left_eq : splitChild? row17503Orientation.signs box17503_12_gram510_run0 0 0 1 10 (63107408756382) false = box17503_12_gram510_left := by decide +kernel

private def box17503_12_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram510_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram510_right : Option (Grid 11) := box17503_12_gram510_rightRows.map Grid.ofRows
private theorem box17503_12_gram510_right_eq : splitChild? row17503Orientation.signs box17503_12_gram510_run0 0 0 1 10 (63107408756382) true = box17503_12_gram510_right := by decide +kernel

private def box17503_12_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram510_left.bind (run row17503Orientation.signs 5 0x518353a8a381a371a041))).map Grid.toRows)
private def box17503_12_gram511_run0 : Option (Grid 11) := box17503_12_gram511_run0Rows.map Grid.ofRows
private theorem box17503_12_gram511_run0_eq : (box17503_12_gram510_left.bind (run row17503Orientation.signs 5 0x518353a8a381a371a041)) = box17503_12_gram511_run0 := by decide +kernel

private theorem box17503_12_gram511_run : box17503_12_gram510_left.bind (run row17503Orientation.signs 5 0x518353a8a381a371a041) = box17503_12_gram511_run0 :=
  box17503_12_gram511_run0_eq

private def box17503_12_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram511_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram511_left : Option (Grid 11) := box17503_12_gram511_leftRows.map Grid.ofRows
private theorem box17503_12_gram511_left_eq : splitChild? row17503Orientation.signs box17503_12_gram511_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram511_left := by decide +kernel

private def box17503_12_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram511_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram511_right : Option (Grid 11) := box17503_12_gram511_rightRows.map Grid.ofRows
private theorem box17503_12_gram511_right_eq : splitChild? row17503Orientation.signs box17503_12_gram511_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram511_right := by decide +kernel

private def box17503_12_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram511_left.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a05187a087708387a19183875375a154a1a25151a893845183438153a884a1a081))).map Grid.toRows)
private def box17503_12_gram512_run0 : Option (Grid 11) := box17503_12_gram512_run0Rows.map Grid.ofRows
private theorem box17503_12_gram512_run0_eq : (box17503_12_gram511_left.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a05187a087708387a19183875375a154a1a25151a893845183438153a884a1a081)) = box17503_12_gram512_run0 := by decide +kernel

private def box17503_12_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram512_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a05187a087708387a19183875375a154a1))).map Grid.toRows)
private def box17503_12_gram512_run8 : Option (Grid 11) := box17503_12_gram512_run8Rows.map Grid.ofRows
private theorem box17503_12_gram512_run8_eq : (box17503_12_gram512_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a05187a087708387a19183875375a154a1)) = box17503_12_gram512_run8 := by decide +kernel

private def box17503_12_gram512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram512_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_12_gram512_run16 : Option (Grid 11) := box17503_12_gram512_run16Rows.map Grid.ofRows
private theorem box17503_12_gram512_run16_eq : (box17503_12_gram512_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0)) = box17503_12_gram512_run16 := by decide +kernel

private def box17503_12_gram512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram512_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0))).map Grid.toRows)
private def box17503_12_gram512_run24 : Option (Grid 11) := box17503_12_gram512_run24Rows.map Grid.ofRows
private theorem box17503_12_gram512_run24_eq : (box17503_12_gram512_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a0a28582a0)) = box17503_12_gram512_run24 := by decide +kernel

private theorem box17503_12_gram512_run : box17503_12_gram511_left.bind (run row17503Orientation.signs 32 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a05187a087708387a19183875375a154a1a25151a893845183438153a884a1a081) = box17503_12_gram512_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a05187a087708387a19183875375a154a1a25151a893845183438153a884a1a081 box17503_12_gram512_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a05187a087708387a19183875375a154a1 box17503_12_gram512_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a0 box17503_12_gram512_run16_eq (box17503_12_gram512_run24_eq)))

private def box17503_12_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram512_run24 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram512_left : Option (Grid 11) := box17503_12_gram512_leftRows.map Grid.ofRows
private theorem box17503_12_gram512_left_eq : splitChild? row17503Orientation.signs box17503_12_gram512_run24 0 0 1 8 (187740317091245) false = box17503_12_gram512_left := by decide +kernel

private def box17503_12_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram512_run24 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram512_right : Option (Grid 11) := box17503_12_gram512_rightRows.map Grid.ofRows
private theorem box17503_12_gram512_right_eq : splitChild? row17503Orientation.signs box17503_12_gram512_run24 0 0 1 8 (187740317091245) true = box17503_12_gram512_right := by decide +kernel

private def box17503_12_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram512_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a251a92121a051a8a0879276a285918487a184a182a19781a0817251803121a0))).map Grid.toRows)
private def box17503_12_gram513_run0 : Option (Grid 11) := box17503_12_gram513_run0Rows.map Grid.ofRows
private theorem box17503_12_gram513_run0_eq : (box17503_12_gram512_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a251a92121a051a8a0879276a285918487a184a182a19781a0817251803121a0)) = box17503_12_gram513_run0 := by decide +kernel

private def box17503_12_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram513_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a251a92121a051a8a0879276a2859184))).map Grid.toRows)
private def box17503_12_gram513_run8 : Option (Grid 11) := box17503_12_gram513_run8Rows.map Grid.ofRows
private theorem box17503_12_gram513_run8_eq : (box17503_12_gram513_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a251a92121a051a8a0879276a2859184)) = box17503_12_gram513_run8 := by decide +kernel

private def box17503_12_gram513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram513_run8.bind (run row17503Orientation.signs 5 0x976297a192a172a1a981))).map Grid.toRows)
private def box17503_12_gram513_run16 : Option (Grid 11) := box17503_12_gram513_run16Rows.map Grid.ofRows
private theorem box17503_12_gram513_run16_eq : (box17503_12_gram513_run8.bind (run row17503Orientation.signs 5 0x976297a192a172a1a981)) = box17503_12_gram513_run16 := by decide +kernel

private theorem box17503_12_gram513_run : box17503_12_gram512_left.bind (run row17503Orientation.signs 21 0x976297a192a172a1a981a251a92121a051a8a0879276a285918487a184a182a19781a0817251803121a0) = box17503_12_gram513_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a981a251a92121a051a8a0879276a285918487a184a182a19781a0817251803121a0 box17503_12_gram513_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a981a251a92121a051a8a0879276a2859184 box17503_12_gram513_run8_eq (box17503_12_gram513_run16_eq))

def box17503_12_gram513 : Tree 11 := .close 21 0x976297a192a172a1a981a251a92121a051a8a0879276a285918487a184a182a19781a0817251803121a0
private theorem box17503_12_gram513_checked : box17503_12_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram512_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram513_run (by decide +kernel)

private def box17503_12_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram512_right.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a1a98197814381a251725121a0321051a8a2859384918484a14381a081803182a021a0))).map Grid.toRows)
private def box17503_12_gram514_run0 : Option (Grid 11) := box17503_12_gram514_run0Rows.map Grid.ofRows
private theorem box17503_12_gram514_run0_eq : (box17503_12_gram512_right.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a1a98197814381a251725121a0321051a8a2859384918484a14381a081803182a021a0)) = box17503_12_gram514_run0 := by decide +kernel

private def box17503_12_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram514_run0.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a1a98197814381a251725121a0321051a8a285))).map Grid.toRows)
private def box17503_12_gram514_run8 : Option (Grid 11) := box17503_12_gram514_run8Rows.map Grid.ofRows
private theorem box17503_12_gram514_run8_eq : (box17503_12_gram514_run0.bind (run row17503Orientation.signs 8 0x92769243976297a192a142a1a98197814381a251725121a0321051a8a285)) = box17503_12_gram514_run8 := by decide +kernel

private def box17503_12_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram514_run8.bind (run row17503Orientation.signs 7 0x92769243976297a192a142a1a981))).map Grid.toRows)
private def box17503_12_gram514_run16 : Option (Grid 11) := box17503_12_gram514_run16Rows.map Grid.ofRows
private theorem box17503_12_gram514_run16_eq : (box17503_12_gram514_run8.bind (run row17503Orientation.signs 7 0x92769243976297a192a142a1a981)) = box17503_12_gram514_run16 := by decide +kernel

private theorem box17503_12_gram514_run : box17503_12_gram512_right.bind (run row17503Orientation.signs 23 0x92769243976297a192a142a1a98197814381a251725121a0321051a8a2859384918484a14381a081803182a021a0) = box17503_12_gram514_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x92769243976297a192a142a1a98197814381a251725121a0321051a8a2859384918484a14381a081803182a021a0 box17503_12_gram514_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x92769243976297a192a142a1a98197814381a251725121a0321051a8a285 box17503_12_gram514_run8_eq (box17503_12_gram514_run16_eq))

def box17503_12_gram514 : Tree 11 := .close 23 0x92769243976297a192a142a1a98197814381a251725121a0321051a8a2859384918484a14381a081803182a021a0
private theorem box17503_12_gram514_checked : box17503_12_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram512_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram514_run (by decide +kernel)

def box17503_12_gram512 : Tree 11 := .split 32 0xa28582a0a285425182a021a0a28582a0a25121a0a25121a0a25121a0a25121a05187a087708387a19183875375a154a1a25151a893845183438153a884a1a081 1 8 (187740317091245) box17503_12_gram513 box17503_12_gram514
private theorem box17503_12_gram512_checked : box17503_12_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram511_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram512_run box17503_12_gram512_left_eq box17503_12_gram512_right_eq box17503_12_gram513_checked box17503_12_gram514_checked

private def box17503_12_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram511_right.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram515_run0 : Option (Grid 11) := box17503_12_gram515_run0Rows.map Grid.ofRows
private theorem box17503_12_gram515_run0_eq : (box17503_12_gram511_right.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081)) = box17503_12_gram515_run0 := by decide +kernel

private def box17503_12_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram515_run0.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a871a85187a0879384708387a175a154a1))).map Grid.toRows)
private def box17503_12_gram515_run8 : Option (Grid 11) := box17503_12_gram515_run8Rows.map Grid.ofRows
private theorem box17503_12_gram515_run8_eq : (box17503_12_gram515_run0.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a871a85187a0879384708387a175a154a1)) = box17503_12_gram515_run8 := by decide +kernel

private def box17503_12_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram515_run8.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a8))).map Grid.toRows)
private def box17503_12_gram515_run16 : Option (Grid 11) := box17503_12_gram515_run16Rows.map Grid.ofRows
private theorem box17503_12_gram515_run16_eq : (box17503_12_gram515_run8.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a8)) = box17503_12_gram515_run16 := by decide +kernel

private def box17503_12_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram515_run16.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a1))).map Grid.toRows)
private def box17503_12_gram515_run24 : Option (Grid 11) := box17503_12_gram515_run24Rows.map Grid.ofRows
private theorem box17503_12_gram515_run24_eq : (box17503_12_gram515_run16.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a1)) = box17503_12_gram515_run24 := by decide +kernel

private def box17503_12_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram515_run24.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a0))).map Grid.toRows)
private def box17503_12_gram515_run32 : Option (Grid 11) := box17503_12_gram515_run32Rows.map Grid.ofRows
private theorem box17503_12_gram515_run32_eq : (box17503_12_gram515_run24.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a0)) = box17503_12_gram515_run32 := by decide +kernel

private def box17503_12_gram515_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram515_run32.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a1))).map Grid.toRows)
private def box17503_12_gram515_run40 : Option (Grid 11) := box17503_12_gram515_run40Rows.map Grid.ofRows
private theorem box17503_12_gram515_run40_eq : (box17503_12_gram515_run32.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a1)) = box17503_12_gram515_run40 := by decide +kernel

private def box17503_12_gram515_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram515_run40.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210))).map Grid.toRows)
private def box17503_12_gram515_run48 : Option (Grid 11) := box17503_12_gram515_run48Rows.map Grid.ofRows
private theorem box17503_12_gram515_run48_eq : (box17503_12_gram515_run40.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210)) = box17503_12_gram515_run48 := by decide +kernel

private def box17503_12_gram515_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram515_run48.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285))).map Grid.toRows)
private def box17503_12_gram515_run56 : Option (Grid 11) := box17503_12_gram515_run56Rows.map Grid.ofRows
private theorem box17503_12_gram515_run56_eq : (box17503_12_gram515_run48.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285)) = box17503_12_gram515_run56 := by decide +kernel

private def box17503_12_gram515_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram515_run56.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381))).map Grid.toRows)
private def box17503_12_gram515_run64 : Option (Grid 11) := box17503_12_gram515_run64Rows.map Grid.ofRows
private theorem box17503_12_gram515_run64_eq : (box17503_12_gram515_run56.bind (run row17503Orientation.signs 8 0x907390a270929762a94292a172a142a190a1a98197819381)) = box17503_12_gram515_run64 := by decide +kernel

private def box17503_12_gram515_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram515_run64.bind (run row17503Orientation.signs 4 0x907390a270929762))).map Grid.toRows)
private def box17503_12_gram515_run72 : Option (Grid 11) := box17503_12_gram515_run72Rows.map Grid.ofRows
private theorem box17503_12_gram515_run72_eq : (box17503_12_gram515_run64.bind (run row17503Orientation.signs 4 0x907390a270929762)) = box17503_12_gram515_run72 := by decide +kernel

private theorem box17503_12_gram515_run : box17503_12_gram511_right.bind (run row17503Orientation.signs 76 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081) = box17503_12_gram515_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081 box17503_12_gram515_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a871a85187a0879384708387a175a154a1 box17503_12_gram515_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a8 box17503_12_gram515_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a1 box17503_12_gram515_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a0 box17503_12_gram515_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a1 box17503_12_gram515_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210 box17503_12_gram515_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285 box17503_12_gram515_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x907390a270929762a94292a172a142a190a1a98197819381 box17503_12_gram515_run64_eq (box17503_12_gram515_run72_eq)))))))))

def box17503_12_gram515 : Tree 11 := .close 76 0x907390a270929762a94292a172a142a190a1a98197819381a941a041403121a0439842989276a285829491839243934242a1a25172513210429851879276976282a021a0924392a142a1a251725121a0321075a1a25121a05187a28575a182a0a9805187a28575a14251904182a0918340a1a25121a075a871a85187a0879384708387a175a154a14381a25151a8918487a384a1a381a081
private theorem box17503_12_gram515_checked : box17503_12_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram511_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram515_run (by decide +kernel)

def box17503_12_gram511 : Tree 11 := .split 5 0x518353a8a381a371a041 8 10 (-87961694398549) box17503_12_gram512 box17503_12_gram515
private theorem box17503_12_gram511_checked : box17503_12_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram510_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram511_run box17503_12_gram511_left_eq box17503_12_gram511_right_eq box17503_12_gram512_checked box17503_12_gram515_checked

private def box17503_12_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram510_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_12_gram516_run0 : Option (Grid 11) := box17503_12_gram516_run0Rows.map Grid.ofRows
private theorem box17503_12_gram516_run0_eq : (box17503_12_gram510_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_12_gram516_run0 := by decide +kernel

private theorem box17503_12_gram516_run : box17503_12_gram510_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_12_gram516_run0 :=
  box17503_12_gram516_run0_eq

private def box17503_12_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram516_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram516_left : Option (Grid 11) := box17503_12_gram516_leftRows.map Grid.ofRows
private theorem box17503_12_gram516_left_eq : splitChild? row17503Orientation.signs box17503_12_gram516_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram516_left := by decide +kernel

private def box17503_12_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram516_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram516_right : Option (Grid 11) := box17503_12_gram516_rightRows.map Grid.ofRows
private theorem box17503_12_gram516_right_eq : splitChild? row17503Orientation.signs box17503_12_gram516_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram516_right := by decide +kernel

private def box17503_12_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram516_left.bind (run row17503Orientation.signs 8 0xa087708387a187a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_12_gram517_run0 : Option (Grid 11) := box17503_12_gram517_run0Rows.map Grid.ofRows
private theorem box17503_12_gram517_run0_eq : (box17503_12_gram516_left.bind (run row17503Orientation.signs 8 0xa087708387a187a575a1a25151a8518353a8a381)) = box17503_12_gram517_run0 := by decide +kernel

private def box17503_12_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram517_run0.bind (run row17503Orientation.signs 2 0xa0877083))).map Grid.toRows)
private def box17503_12_gram517_run8 : Option (Grid 11) := box17503_12_gram517_run8Rows.map Grid.ofRows
private theorem box17503_12_gram517_run8_eq : (box17503_12_gram517_run0.bind (run row17503Orientation.signs 2 0xa0877083)) = box17503_12_gram517_run8 := by decide +kernel

private theorem box17503_12_gram517_run : box17503_12_gram516_left.bind (run row17503Orientation.signs 10 0xa087708387a187a575a1a25151a8518353a8a381) = box17503_12_gram517_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa087708387a187a575a1a25151a8518353a8a381 box17503_12_gram517_run0_eq (box17503_12_gram517_run8_eq)

private def box17503_12_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram517_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram517_left : Option (Grid 11) := box17503_12_gram517_leftRows.map Grid.ofRows
private theorem box17503_12_gram517_left_eq : splitChild? row17503Orientation.signs box17503_12_gram517_run8 0 0 1 8 (187740317091245) false = box17503_12_gram517_left := by decide +kernel

private def box17503_12_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram517_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram517_right : Option (Grid 11) := box17503_12_gram517_rightRows.map Grid.ofRows
private theorem box17503_12_gram517_right_eq : splitChild? row17503Orientation.signs box17503_12_gram517_run8 0 0 1 8 (187740317091245) true = box17503_12_gram517_right := by decide +kernel

private def box17503_12_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram517_left.bind (run row17503Orientation.signs 8 0x943292a142a1a291a25142a021a05120321021a99276a285938497a1a9814381725182a0215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram518_run0 : Option (Grid 11) := box17503_12_gram518_run0Rows.map Grid.ofRows
private theorem box17503_12_gram518_run0_eq : (box17503_12_gram517_left.bind (run row17503Orientation.signs 8 0x943292a142a1a291a25142a021a05120321021a99276a285938497a1a9814381725182a0215051a850a8918484a1a0818031)) = box17503_12_gram518_run0 := by decide +kernel

private def box17503_12_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram518_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a291a25142a021a05120321021a99276a285938497a1a98143817251))).map Grid.toRows)
private def box17503_12_gram518_run8 : Option (Grid 11) := box17503_12_gram518_run8Rows.map Grid.ofRows
private theorem box17503_12_gram518_run8_eq : (box17503_12_gram518_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a291a25142a021a05120321021a99276a285938497a1a98143817251)) = box17503_12_gram518_run8 := by decide +kernel

private def box17503_12_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram518_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a291a25142a021a051203210))).map Grid.toRows)
private def box17503_12_gram518_run16 : Option (Grid 11) := box17503_12_gram518_run16Rows.map Grid.ofRows
private theorem box17503_12_gram518_run16_eq : (box17503_12_gram518_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a291a25142a021a051203210)) = box17503_12_gram518_run16 := by decide +kernel

private def box17503_12_gram518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram518_run16.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_12_gram518_run24 : Option (Grid 11) := box17503_12_gram518_run24Rows.map Grid.ofRows
private theorem box17503_12_gram518_run24_eq : (box17503_12_gram518_run16.bind (run row17503Orientation.signs 1 0x9432)) = box17503_12_gram518_run24 := by decide +kernel

private theorem box17503_12_gram518_run : box17503_12_gram517_left.bind (run row17503Orientation.signs 25 0x943292a142a1a291a25142a021a05120321021a99276a285938497a1a9814381725182a0215051a850a8918484a1a0818031) = box17503_12_gram518_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x943292a142a1a291a25142a021a05120321021a99276a285938497a1a9814381725182a0215051a850a8918484a1a0818031 box17503_12_gram518_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x943292a142a1a291a25142a021a05120321021a99276a285938497a1a98143817251 box17503_12_gram518_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x943292a142a1a291a25142a021a051203210 box17503_12_gram518_run16_eq (box17503_12_gram518_run24_eq)))

def box17503_12_gram518 : Tree 11 := .close 25 0x943292a142a1a291a25142a021a05120321021a99276a285938497a1a9814381725182a0215051a850a8918484a1a0818031
private theorem box17503_12_gram518_checked : box17503_12_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram517_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram518_run (by decide +kernel)

private def box17503_12_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram517_right.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084904375a154a190a14381a251a941903121a051a89384918484a140a1a0818031))).map Grid.toRows)
private def box17503_12_gram519_run0 : Option (Grid 11) := box17503_12_gram519_run0Rows.map Grid.ofRows
private theorem box17503_12_gram519_run0_eq : (box17503_12_gram517_right.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084904375a154a190a14381a251a941903121a051a89384918484a140a1a0818031)) = box17503_12_gram519_run0 := by decide +kernel

private def box17503_12_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram519_run0.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084904375a154a190a14381a251a9419031))).map Grid.toRows)
private def box17503_12_gram519_run8 : Option (Grid 11) := box17503_12_gram519_run8Rows.map Grid.ofRows
private theorem box17503_12_gram519_run8_eq : (box17503_12_gram519_run0.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084904375a154a190a14381a251a9419031)) = box17503_12_gram519_run8 := by decide +kernel

private def box17503_12_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram519_run8.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084))).map Grid.toRows)
private def box17503_12_gram519_run16 : Option (Grid 11) := box17503_12_gram519_run16Rows.map Grid.ofRows
private theorem box17503_12_gram519_run16_eq : (box17503_12_gram519_run8.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084)) = box17503_12_gram519_run16 := by decide +kernel

private def box17503_12_gram519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram519_run16.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285))).map Grid.toRows)
private def box17503_12_gram519_run24 : Option (Grid 11) := box17503_12_gram519_run24Rows.map Grid.ofRows
private theorem box17503_12_gram519_run24_eq : (box17503_12_gram519_run16.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285)) = box17503_12_gram519_run24 := by decide +kernel

private def box17503_12_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram519_run24.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a1))).map Grid.toRows)
private def box17503_12_gram519_run32 : Option (Grid 11) := box17503_12_gram519_run32Rows.map Grid.ofRows
private theorem box17503_12_gram519_run32_eq : (box17503_12_gram519_run24.bind (run row17503Orientation.signs 8 0x928582944293954392a19381a94153a842989276a285924391a242a1)) = box17503_12_gram519_run32 := by decide +kernel

private def box17503_12_gram519_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram519_run32.bind (run row17503Orientation.signs 6 0x928582944293954392a19381))).map Grid.toRows)
private def box17503_12_gram519_run40 : Option (Grid 11) := box17503_12_gram519_run40Rows.map Grid.ofRows
private theorem box17503_12_gram519_run40_eq : (box17503_12_gram519_run32.bind (run row17503Orientation.signs 6 0x928582944293954392a19381)) = box17503_12_gram519_run40 := by decide +kernel

private theorem box17503_12_gram519_run : box17503_12_gram517_right.bind (run row17503Orientation.signs 46 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084904375a154a190a14381a251a941903121a051a89384918484a140a1a0818031) = box17503_12_gram519_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084904375a154a190a14381a251a941903121a051a89384918484a140a1a0818031 box17503_12_gram519_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084904375a154a190a14381a251a9419031 box17503_12_gram519_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084 box17503_12_gram519_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285 box17503_12_gram519_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x928582944293954392a19381a94153a842989276a285924391a242a1 box17503_12_gram519_run32_eq (box17503_12_gram519_run40_eq)))))

def box17503_12_gram519 : Tree 11 := .close 46 0x928582944293954392a19381a94153a842989276a285924391a242a17251a32182a021a0a98032109276a285725182a021a0a28582a042a093849084904375a154a190a14381a251a941903121a051a89384918484a140a1a0818031
private theorem box17503_12_gram519_checked : box17503_12_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram517_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram519_run (by decide +kernel)

def box17503_12_gram517 : Tree 11 := .split 10 0xa087708387a187a575a1a25151a8518353a8a381 1 8 (187740317091245) box17503_12_gram518 box17503_12_gram519
private theorem box17503_12_gram517_checked : box17503_12_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram516_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram517_run box17503_12_gram517_left_eq box17503_12_gram517_right_eq box17503_12_gram518_checked box17503_12_gram519_checked

private def box17503_12_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram516_right.bind (run row17503Orientation.signs 8 0xa087708387a187a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_12_gram520_run0 : Option (Grid 11) := box17503_12_gram520_run0Rows.map Grid.ofRows
private theorem box17503_12_gram520_run0_eq : (box17503_12_gram516_right.bind (run row17503Orientation.signs 8 0xa087708387a187a575a1a25151a8518353a8a381)) = box17503_12_gram520_run0 := by decide +kernel

private def box17503_12_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram520_run0.bind (run row17503Orientation.signs 2 0xa0877083))).map Grid.toRows)
private def box17503_12_gram520_run8 : Option (Grid 11) := box17503_12_gram520_run8Rows.map Grid.ofRows
private theorem box17503_12_gram520_run8_eq : (box17503_12_gram520_run0.bind (run row17503Orientation.signs 2 0xa0877083)) = box17503_12_gram520_run8 := by decide +kernel

private theorem box17503_12_gram520_run : box17503_12_gram516_right.bind (run row17503Orientation.signs 10 0xa087708387a187a575a1a25151a8518353a8a381) = box17503_12_gram520_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa087708387a187a575a1a25151a8518353a8a381 box17503_12_gram520_run0_eq (box17503_12_gram520_run8_eq)

private def box17503_12_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram520_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram520_left : Option (Grid 11) := box17503_12_gram520_leftRows.map Grid.ofRows
private theorem box17503_12_gram520_left_eq : splitChild? row17503Orientation.signs box17503_12_gram520_run8 0 0 1 8 (187740317091245) false = box17503_12_gram520_left := by decide +kernel

private def box17503_12_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram520_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram520_right : Option (Grid 11) := box17503_12_gram520_rightRows.map Grid.ofRows
private theorem box17503_12_gram520_right_eq : splitChild? row17503Orientation.signs box17503_12_gram520_run8 0 0 1 8 (187740317091245) true = box17503_12_gram520_right := by decide +kernel

private def box17503_12_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram520_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a175a1a981978182a051a8a087918487a184a1a0818031))).map Grid.toRows)
private def box17503_12_gram521_run0 : Option (Grid 11) := box17503_12_gram521_run0Rows.map Grid.ofRows
private theorem box17503_12_gram521_run0_eq : (box17503_12_gram520_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a175a1a981978182a051a8a087918487a184a1a0818031)) = box17503_12_gram521_run0 := by decide +kernel

private def box17503_12_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram521_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a175a1a9819781))).map Grid.toRows)
private def box17503_12_gram521_run8 : Option (Grid 11) := box17503_12_gram521_run8Rows.map Grid.ofRows
private theorem box17503_12_gram521_run8_eq : (box17503_12_gram521_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a175a1a9819781)) = box17503_12_gram521_run8 := by decide +kernel

private def box17503_12_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram521_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_12_gram521_run16 : Option (Grid 11) := box17503_12_gram521_run16Rows.map Grid.ofRows
private theorem box17503_12_gram521_run16_eq : (box17503_12_gram521_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_12_gram521_run16 := by decide +kernel

private theorem box17503_12_gram521_run : box17503_12_gram520_left.bind (run row17503Orientation.signs 17 0xa21021a99276a285728597a175a1a981978182a051a8a087918487a184a1a0818031) = box17503_12_gram521_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a285728597a175a1a981978182a051a8a087918487a184a1a0818031 box17503_12_gram521_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a285728597a175a1a9819781 box17503_12_gram521_run8_eq (box17503_12_gram521_run16_eq))

def box17503_12_gram521 : Tree 11 := .close 17 0xa21021a99276a285728597a175a1a981978182a051a8a087918487a184a1a0818031
private theorem box17503_12_gram521_checked : box17503_12_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram520_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram521_run (by decide +kernel)

private def box17503_12_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram520_right.bind (run row17503Orientation.signs 8 0x9183934242a121a03240429892769785a28592859543725182a042a021a0a285938454a1438182a053a851a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram522_run0 : Option (Grid 11) := box17503_12_gram522_run0Rows.map Grid.ofRows
private theorem box17503_12_gram522_run0_eq : (box17503_12_gram520_right.bind (run row17503Orientation.signs 8 0x9183934242a121a03240429892769785a28592859543725182a042a021a0a285938454a1438182a053a851a8918484a140a1a381a0818031)) = box17503_12_gram522_run0 := by decide +kernel

private def box17503_12_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram522_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a03240429892769785a28592859543725182a042a021a0a285938454a1438182a0))).map Grid.toRows)
private def box17503_12_gram522_run8 : Option (Grid 11) := box17503_12_gram522_run8Rows.map Grid.ofRows
private theorem box17503_12_gram522_run8_eq : (box17503_12_gram522_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a03240429892769785a28592859543725182a042a021a0a285938454a1438182a0)) = box17503_12_gram522_run8 := by decide +kernel

private def box17503_12_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram522_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a03240429892769785a285928595437251))).map Grid.toRows)
private def box17503_12_gram522_run16 : Option (Grid 11) := box17503_12_gram522_run16Rows.map Grid.ofRows
private theorem box17503_12_gram522_run16_eq : (box17503_12_gram522_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a03240429892769785a285928595437251)) = box17503_12_gram522_run16 := by decide +kernel

private def box17503_12_gram522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram522_run16.bind (run row17503Orientation.signs 4 0x9183934242a121a0))).map Grid.toRows)
private def box17503_12_gram522_run24 : Option (Grid 11) := box17503_12_gram522_run24Rows.map Grid.ofRows
private theorem box17503_12_gram522_run24_eq : (box17503_12_gram522_run16.bind (run row17503Orientation.signs 4 0x9183934242a121a0)) = box17503_12_gram522_run24 := by decide +kernel

private theorem box17503_12_gram522_run : box17503_12_gram520_right.bind (run row17503Orientation.signs 28 0x9183934242a121a03240429892769785a28592859543725182a042a021a0a285938454a1438182a053a851a8918484a140a1a381a0818031) = box17503_12_gram522_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9183934242a121a03240429892769785a28592859543725182a042a021a0a285938454a1438182a053a851a8918484a140a1a381a0818031 box17503_12_gram522_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9183934242a121a03240429892769785a28592859543725182a042a021a0a285938454a1438182a0 box17503_12_gram522_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9183934242a121a03240429892769785a285928595437251 box17503_12_gram522_run16_eq (box17503_12_gram522_run24_eq)))

def box17503_12_gram522 : Tree 11 := .close 28 0x9183934242a121a03240429892769785a28592859543725182a042a021a0a285938454a1438182a053a851a8918484a140a1a381a0818031
private theorem box17503_12_gram522_checked : box17503_12_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram520_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram522_run (by decide +kernel)

def box17503_12_gram520 : Tree 11 := .split 10 0xa087708387a187a575a1a25151a8518353a8a381 1 8 (187740317091245) box17503_12_gram521 box17503_12_gram522
private theorem box17503_12_gram520_checked : box17503_12_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram516_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram520_run box17503_12_gram520_left_eq box17503_12_gram520_right_eq box17503_12_gram521_checked box17503_12_gram522_checked

def box17503_12_gram516 : Tree 11 := .split 1 0xa371 8 10 (-87961694398549) box17503_12_gram517 box17503_12_gram520
private theorem box17503_12_gram516_checked : box17503_12_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram510_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram516_run box17503_12_gram516_left_eq box17503_12_gram516_right_eq box17503_12_gram517_checked box17503_12_gram520_checked

def box17503_12_gram510 : Tree 11 := .split 5 0x4031438184a184318031 1 10 (63107408756382) box17503_12_gram511 box17503_12_gram516
private theorem box17503_12_gram510_checked : box17503_12_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram508_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram510_run box17503_12_gram510_left_eq box17503_12_gram510_right_eq box17503_12_gram511_checked box17503_12_gram516_checked

def box17503_12_gram508 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram509 box17503_12_gram510
private theorem box17503_12_gram508_checked : box17503_12_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram507_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram508_run box17503_12_gram508_left_eq box17503_12_gram508_right_eq box17503_12_gram509_checked box17503_12_gram510_checked

private theorem box17503_12_gram523_run : box17503_12_gram507_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram507_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram507_right

private def box17503_12_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram507_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram523_left : Option (Grid 11) := box17503_12_gram523_leftRows.map Grid.ofRows
private theorem box17503_12_gram523_left_eq : splitChild? row17503Orientation.signs box17503_12_gram507_right 0 0 1 8 (175674654394200) false = box17503_12_gram523_left := by decide +kernel

private def box17503_12_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram507_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram523_right : Option (Grid 11) := box17503_12_gram523_rightRows.map Grid.ofRows
private theorem box17503_12_gram523_right_eq : splitChild? row17503Orientation.signs box17503_12_gram507_right 0 0 1 8 (175674654394200) true = box17503_12_gram523_right := by decide +kernel

private def box17503_12_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram523_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a184a174a197817481a8718270723071a851a881a7a1875183708387a153a887a3a3818031))).map Grid.toRows)
private def box17503_12_gram524_run0 : Option (Grid 11) := box17503_12_gram524_run0Rows.map Grid.ofRows
private theorem box17503_12_gram524_run0_eq : (box17503_12_gram523_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a184a174a197817481a8718270723071a851a881a7a1875183708387a153a887a3a3818031)) = box17503_12_gram524_run0 := by decide +kernel

private def box17503_12_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram524_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a184a174a197817481a8718270723071a851a881a7))).map Grid.toRows)
private def box17503_12_gram524_run8 : Option (Grid 11) := box17503_12_gram524_run8Rows.map Grid.ofRows
private theorem box17503_12_gram524_run8_eq : (box17503_12_gram524_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a184a174a197817481a8718270723071a851a881a7)) = box17503_12_gram524_run8 := by decide +kernel

private def box17503_12_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram524_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a184a174a1))).map Grid.toRows)
private def box17503_12_gram524_run16 : Option (Grid 11) := box17503_12_gram524_run16Rows.map Grid.ofRows
private theorem box17503_12_gram524_run16_eq : (box17503_12_gram524_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a97475a184a174a1)) = box17503_12_gram524_run16 := by decide +kernel

private def box17503_12_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram524_run16.bind (run row17503Orientation.signs 3 0xa21021a9a087))).map Grid.toRows)
private def box17503_12_gram524_run24 : Option (Grid 11) := box17503_12_gram524_run24Rows.map Grid.ofRows
private theorem box17503_12_gram524_run24_eq : (box17503_12_gram524_run16.bind (run row17503Orientation.signs 3 0xa21021a9a087)) = box17503_12_gram524_run24 := by decide +kernel

private theorem box17503_12_gram524_run : box17503_12_gram523_left.bind (run row17503Orientation.signs 27 0xa21021a9a0879276a28572859184a97475a184a174a197817481a8718270723071a851a881a7a1875183708387a153a887a3a3818031) = box17503_12_gram524_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a9a0879276a28572859184a97475a184a174a197817481a8718270723071a851a881a7a1875183708387a153a887a3a3818031 box17503_12_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a9a0879276a28572859184a97475a184a174a197817481a8718270723071a851a881a7 box17503_12_gram524_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a9a0879276a28572859184a97475a184a174a1 box17503_12_gram524_run16_eq (box17503_12_gram524_run24_eq)))

def box17503_12_gram524 : Tree 11 := .close 27 0xa21021a9a0879276a28572859184a97475a184a174a197817481a8718270723071a851a881a7a1875183708387a153a887a3a3818031
private theorem box17503_12_gram524_checked : box17503_12_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram523_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram524_run (by decide +kernel)

private def box17503_12_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram523_right.bind (run row17503Orientation.signs 4 0xa083a38184318031))).map Grid.toRows)
private def box17503_12_gram525_run0 : Option (Grid 11) := box17503_12_gram525_run0Rows.map Grid.ofRows
private theorem box17503_12_gram525_run0_eq : (box17503_12_gram523_right.bind (run row17503Orientation.signs 4 0xa083a38184318031)) = box17503_12_gram525_run0 := by decide +kernel

private theorem box17503_12_gram525_run : box17503_12_gram523_right.bind (run row17503Orientation.signs 4 0xa083a38184318031) = box17503_12_gram525_run0 :=
  box17503_12_gram525_run0_eq

private def box17503_12_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram525_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram525_left : Option (Grid 11) := box17503_12_gram525_leftRows.map Grid.ofRows
private theorem box17503_12_gram525_left_eq : splitChild? row17503Orientation.signs box17503_12_gram525_run0 0 0 1 10 (63107408756382) false = box17503_12_gram525_left := by decide +kernel

private def box17503_12_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram525_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram525_right : Option (Grid 11) := box17503_12_gram525_rightRows.map Grid.ofRows
private theorem box17503_12_gram525_right_eq : splitChild? row17503Orientation.signs box17503_12_gram525_run0 0 0 1 10 (63107408756382) true = box17503_12_gram525_right := by decide +kernel

private def box17503_12_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram525_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a17481a371a25175a871a851a893845183708387a1438153a8918487a384a1a381))).map Grid.toRows)
private def box17503_12_gram526_run0 : Option (Grid 11) := box17503_12_gram526_run0Rows.map Grid.ofRows
private theorem box17503_12_gram526_run0_eq : (box17503_12_gram525_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a17481a371a25175a871a851a893845183708387a1438153a8918487a384a1a381)) = box17503_12_gram526_run0 := by decide +kernel

private def box17503_12_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram526_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a17481a371a25175a871a851a893845183))).map Grid.toRows)
private def box17503_12_gram526_run8 : Option (Grid 11) := box17503_12_gram526_run8Rows.map Grid.ofRows
private theorem box17503_12_gram526_run8_eq : (box17503_12_gram526_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a17481a371a25175a871a851a893845183)) = box17503_12_gram526_run8 := by decide +kernel

private def box17503_12_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram526_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a1))).map Grid.toRows)
private def box17503_12_gram526_run16 : Option (Grid 11) := box17503_12_gram526_run16Rows.map Grid.ofRows
private theorem box17503_12_gram526_run16_eq : (box17503_12_gram526_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a1)) = box17503_12_gram526_run16 := by decide +kernel

private def box17503_12_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram526_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a0))).map Grid.toRows)
private def box17503_12_gram526_run24 : Option (Grid 11) := box17503_12_gram526_run24Rows.map Grid.ofRows
private theorem box17503_12_gram526_run24_eq : (box17503_12_gram526_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a0)) = box17503_12_gram526_run24 := by decide +kernel

private def box17503_12_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram526_run24.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087))).map Grid.toRows)
private def box17503_12_gram526_run32 : Option (Grid 11) := box17503_12_gram526_run32Rows.map Grid.ofRows
private theorem box17503_12_gram526_run32_eq : (box17503_12_gram526_run24.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087)) = box17503_12_gram526_run32 := by decide +kernel

private def box17503_12_gram526_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram526_run32.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974))).map Grid.toRows)
private def box17503_12_gram526_run40 : Option (Grid 11) := box17503_12_gram526_run40Rows.map Grid.ofRows
private theorem box17503_12_gram526_run40_eq : (box17503_12_gram526_run32.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974)) = box17503_12_gram526_run40 := by decide +kernel

private theorem box17503_12_gram526_run : box17503_12_gram525_left.bind (run row17503Orientation.signs 48 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a17481a371a25175a871a851a893845183708387a1438153a8918487a384a1a381) = box17503_12_gram526_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a17481a371a25175a871a851a893845183708387a1438153a8918487a384a1a381 box17503_12_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a17481a371a25175a871a851a893845183 box17503_12_gram526_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a1 box17503_12_gram526_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a0 box17503_12_gram526_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087 box17503_12_gram526_run32_eq (box17503_12_gram526_run40_eq)))))

def box17503_12_gram526 : Tree 11 := .close 48 0xa52121a05120a21021a992767285a974976292a1a251725182a021a051875087927672859184a97475a19781a25182a021a084a75187a0879183a08375a174a17481a371a25175a871a851a893845183708387a1438153a8918487a384a1a381
private theorem box17503_12_gram526_checked : box17503_12_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram525_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram526_run (by decide +kernel)

private def box17503_12_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram525_right.bind (run row17503Orientation.signs 6 0x5183438153a884a1a381a371))).map Grid.toRows)
private def box17503_12_gram527_run0 : Option (Grid 11) := box17503_12_gram527_run0Rows.map Grid.ofRows
private theorem box17503_12_gram527_run0_eq : (box17503_12_gram525_right.bind (run row17503Orientation.signs 6 0x5183438153a884a1a381a371)) = box17503_12_gram527_run0 := by decide +kernel

private theorem box17503_12_gram527_run : box17503_12_gram525_right.bind (run row17503Orientation.signs 6 0x5183438153a884a1a381a371) = box17503_12_gram527_run0 :=
  box17503_12_gram527_run0_eq

private def box17503_12_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram527_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram527_left : Option (Grid 11) := box17503_12_gram527_leftRows.map Grid.ofRows
private theorem box17503_12_gram527_left_eq : splitChild? row17503Orientation.signs box17503_12_gram527_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram527_left := by decide +kernel

private def box17503_12_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram527_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram527_right : Option (Grid 11) := box17503_12_gram527_rightRows.map Grid.ofRows
private theorem box17503_12_gram527_right_eq : splitChild? row17503Orientation.signs box17503_12_gram527_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram527_right := by decide +kernel

private def box17503_12_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram527_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a1745175a871a8a0879384708387a175a154a14381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram528_run0 : Option (Grid 11) := box17503_12_gram528_run0Rows.map Grid.ofRows
private theorem box17503_12_gram528_run0_eq : (box17503_12_gram527_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a1745175a871a8a0879384708387a175a154a14381a25151a8918487a384a1a381a081)) = box17503_12_gram528_run0 := by decide +kernel

private def box17503_12_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram528_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a1745175a871a8a0879384708387a175a154a1))).map Grid.toRows)
private def box17503_12_gram528_run8 : Option (Grid 11) := box17503_12_gram528_run8Rows.map Grid.ofRows
private theorem box17503_12_gram528_run8_eq : (box17503_12_gram528_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a1745175a871a8a0879384708387a175a154a1)) = box17503_12_gram528_run8 := by decide +kernel

private def box17503_12_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram528_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a17451))).map Grid.toRows)
private def box17503_12_gram528_run16 : Option (Grid 11) := box17503_12_gram528_run16Rows.map Grid.ofRows
private theorem box17503_12_gram528_run16_eq : (box17503_12_gram528_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a17451)) = box17503_12_gram528_run16 := by decide +kernel

private def box17503_12_gram528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram528_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram528_run24 : Option (Grid 11) := box17503_12_gram528_run24Rows.map Grid.ofRows
private theorem box17503_12_gram528_run24_eq : (box17503_12_gram528_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_12_gram528_run24 := by decide +kernel

private theorem box17503_12_gram528_run : box17503_12_gram527_left.bind (run row17503Orientation.signs 29 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a1745175a871a8a0879384708387a175a154a14381a25151a8918487a384a1a381a081) = box17503_12_gram528_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a1745175a871a8a0879384708387a175a154a14381a25151a8918487a384a1a381a081 box17503_12_gram528_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a1745175a871a8a0879384708387a175a154a1 box17503_12_gram528_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a17451 box17503_12_gram528_run16_eq (box17503_12_gram528_run24_eq)))

private def box17503_12_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram528_run24 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram528_left : Option (Grid 11) := box17503_12_gram528_leftRows.map Grid.ofRows
private theorem box17503_12_gram528_left_eq : splitChild? row17503Orientation.signs box17503_12_gram528_run24 0 0 1 8 (187740317091245) false = box17503_12_gram528_left := by decide +kernel

private def box17503_12_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram528_run24 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram528_right : Option (Grid 11) := box17503_12_gram528_rightRows.map Grid.ofRows
private theorem box17503_12_gram528_right_eq : splitChild? row17503Orientation.signs box17503_12_gram528_run24 0 0 1 8 (187740317091245) true = box17503_12_gram528_right := by decide +kernel

private def box17503_12_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram528_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a974708387a184a1978182a0))).map Grid.toRows)
private def box17503_12_gram529_run0 : Option (Grid 11) := box17503_12_gram529_run0Rows.map Grid.ofRows
private theorem box17503_12_gram529_run0_eq : (box17503_12_gram528_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a28572859184a974708387a184a1978182a0)) = box17503_12_gram529_run0 := by decide +kernel

private def box17503_12_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram529_run0.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285))).map Grid.toRows)
private def box17503_12_gram529_run8 : Option (Grid 11) := box17503_12_gram529_run8Rows.map Grid.ofRows
private theorem box17503_12_gram529_run8_eq : (box17503_12_gram529_run0.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285)) = box17503_12_gram529_run8 := by decide +kernel

private theorem box17503_12_gram529_run : box17503_12_gram528_left.bind (run row17503Orientation.signs 13 0xa21021a9a0879276a28572859184a974708387a184a1978182a0) = box17503_12_gram529_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a9a0879276a28572859184a974708387a184a1978182a0 box17503_12_gram529_run0_eq (box17503_12_gram529_run8_eq)

def box17503_12_gram529 : Tree 11 := .close 13 0xa21021a9a0879276a28572859184a974708387a184a1978182a0
private theorem box17503_12_gram529_checked : box17503_12_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram528_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram529_run (by decide +kernel)

private def box17503_12_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram528_right.bind (run row17503Orientation.signs 8 0x72969785954375a154a192a1a9814381a251725121a053a851a8a28593849184918384a1a3814381a0818031a32182a021a0))).map Grid.toRows)
private def box17503_12_gram530_run0 : Option (Grid 11) := box17503_12_gram530_run0Rows.map Grid.ofRows
private theorem box17503_12_gram530_run0_eq : (box17503_12_gram528_right.bind (run row17503Orientation.signs 8 0x72969785954375a154a192a1a9814381a251725121a053a851a8a28593849184918384a1a3814381a0818031a32182a021a0)) = box17503_12_gram530_run0 := by decide +kernel

private def box17503_12_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram530_run0.bind (run row17503Orientation.signs 8 0x72969785954375a154a192a1a9814381a251725121a053a851a8a285938491849183))).map Grid.toRows)
private def box17503_12_gram530_run8 : Option (Grid 11) := box17503_12_gram530_run8Rows.map Grid.ofRows
private theorem box17503_12_gram530_run8_eq : (box17503_12_gram530_run0.bind (run row17503Orientation.signs 8 0x72969785954375a154a192a1a9814381a251725121a053a851a8a285938491849183)) = box17503_12_gram530_run8 := by decide +kernel

private def box17503_12_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram530_run8.bind (run row17503Orientation.signs 8 0x72969785954375a154a192a1a9814381a251))).map Grid.toRows)
private def box17503_12_gram530_run16 : Option (Grid 11) := box17503_12_gram530_run16Rows.map Grid.ofRows
private theorem box17503_12_gram530_run16_eq : (box17503_12_gram530_run8.bind (run row17503Orientation.signs 8 0x72969785954375a154a192a1a9814381a251)) = box17503_12_gram530_run16 := by decide +kernel

private def box17503_12_gram530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram530_run16.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_12_gram530_run24 : Option (Grid 11) := box17503_12_gram530_run24Rows.map Grid.ofRows
private theorem box17503_12_gram530_run24_eq : (box17503_12_gram530_run16.bind (run row17503Orientation.signs 1 0x7296)) = box17503_12_gram530_run24 := by decide +kernel

private theorem box17503_12_gram530_run : box17503_12_gram528_right.bind (run row17503Orientation.signs 25 0x72969785954375a154a192a1a9814381a251725121a053a851a8a28593849184918384a1a3814381a0818031a32182a021a0) = box17503_12_gram530_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x72969785954375a154a192a1a9814381a251725121a053a851a8a28593849184918384a1a3814381a0818031a32182a021a0 box17503_12_gram530_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x72969785954375a154a192a1a9814381a251725121a053a851a8a285938491849183 box17503_12_gram530_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x72969785954375a154a192a1a9814381a251 box17503_12_gram530_run16_eq (box17503_12_gram530_run24_eq)))

def box17503_12_gram530 : Tree 11 := .close 25 0x72969785954375a154a192a1a9814381a251725121a053a851a8a28593849184918384a1a3814381a0818031a32182a021a0
private theorem box17503_12_gram530_checked : box17503_12_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram528_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram530_run (by decide +kernel)

def box17503_12_gram528 : Tree 11 := .split 29 0xa28582a0a28582a0a28582a0a25121a0a25121a0918374a1745175a871a8a0879384708387a175a154a14381a25151a8918487a384a1a381a081 1 8 (187740317091245) box17503_12_gram529 box17503_12_gram530
private theorem box17503_12_gram528_checked : box17503_12_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram527_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram528_run box17503_12_gram528_left_eq box17503_12_gram528_right_eq box17503_12_gram529_checked box17503_12_gram530_checked

private def box17503_12_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram527_right.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram531_run0 : Option (Grid 11) := box17503_12_gram531_run0Rows.map Grid.ofRows
private theorem box17503_12_gram531_run0_eq : (box17503_12_gram527_right.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081)) = box17503_12_gram531_run0 := by decide +kernel

private def box17503_12_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram531_run0.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a8))).map Grid.toRows)
private def box17503_12_gram531_run8 : Option (Grid 11) := box17503_12_gram531_run8Rows.map Grid.ofRows
private theorem box17503_12_gram531_run8_eq : (box17503_12_gram531_run0.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a8)) = box17503_12_gram531_run8 := by decide +kernel

private def box17503_12_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram531_run8.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183))).map Grid.toRows)
private def box17503_12_gram531_run16 : Option (Grid 11) := box17503_12_gram531_run16Rows.map Grid.ofRows
private theorem box17503_12_gram531_run16_eq : (box17503_12_gram531_run8.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183)) = box17503_12_gram531_run16 := by decide +kernel

private def box17503_12_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram531_run16.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a2517031))).map Grid.toRows)
private def box17503_12_gram531_run24 : Option (Grid 11) := box17503_12_gram531_run24Rows.map Grid.ofRows
private theorem box17503_12_gram531_run24_eq : (box17503_12_gram531_run16.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a2517031)) = box17503_12_gram531_run24 := by decide +kernel

private def box17503_12_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram531_run24.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184))).map Grid.toRows)
private def box17503_12_gram531_run32 : Option (Grid 11) := box17503_12_gram531_run32Rows.map Grid.ofRows
private theorem box17503_12_gram531_run32_eq : (box17503_12_gram531_run24.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184)) = box17503_12_gram531_run32 := by decide +kernel

private def box17503_12_gram531_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram531_run32.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251))).map Grid.toRows)
private def box17503_12_gram531_run40 : Option (Grid 11) := box17503_12_gram531_run40Rows.map Grid.ofRows
private theorem box17503_12_gram531_run40_eq : (box17503_12_gram531_run32.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251)) = box17503_12_gram531_run40 := by decide +kernel

private def box17503_12_gram531_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram531_run40.bind (run row17503Orientation.signs 7 0xa941a92121a021a99276a2857285))).map Grid.toRows)
private def box17503_12_gram531_run48 : Option (Grid 11) := box17503_12_gram531_run48Rows.map Grid.ofRows
private theorem box17503_12_gram531_run48_eq : (box17503_12_gram531_run40.bind (run row17503Orientation.signs 7 0xa941a92121a021a99276a2857285)) = box17503_12_gram531_run48 := by decide +kernel

private theorem box17503_12_gram531_run : box17503_12_gram527_right.bind (run row17503Orientation.signs 55 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081) = box17503_12_gram531_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081 box17503_12_gram531_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a8 box17503_12_gram531_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183 box17503_12_gram531_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a2517031 box17503_12_gram531_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184 box17503_12_gram531_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251 box17503_12_gram531_run40_eq (box17503_12_gram531_run48_eq))))))

def box17503_12_gram531 : Tree 11 := .close 55 0xa941a92121a021a99276a285728597a4a97491a2976275a192a1a2517251a92182a021a05187a087927672859184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081
private theorem box17503_12_gram531_checked : box17503_12_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram527_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram531_run (by decide +kernel)

def box17503_12_gram527 : Tree 11 := .split 6 0x5183438153a884a1a381a371 8 10 (-63107408756384) box17503_12_gram528 box17503_12_gram531
private theorem box17503_12_gram527_checked : box17503_12_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram525_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram527_run box17503_12_gram527_left_eq box17503_12_gram527_right_eq box17503_12_gram528_checked box17503_12_gram531_checked

def box17503_12_gram525 : Tree 11 := .split 4 0xa083a38184318031 1 10 (63107408756382) box17503_12_gram526 box17503_12_gram527
private theorem box17503_12_gram525_checked : box17503_12_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram523_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram525_run box17503_12_gram525_left_eq box17503_12_gram525_right_eq box17503_12_gram526_checked box17503_12_gram527_checked

def box17503_12_gram523 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram524 box17503_12_gram525
private theorem box17503_12_gram523_checked : box17503_12_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram507_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram523_run box17503_12_gram523_left_eq box17503_12_gram523_right_eq box17503_12_gram524_checked box17503_12_gram525_checked

def box17503_12_gram507 : Tree 11 := .split 0 0x0 8 10 (-75534551577466) box17503_12_gram508 box17503_12_gram523
theorem box17503_12_gram507_checked : box17503_12_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram506_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram507_run box17503_12_gram507_left_eq box17503_12_gram507_right_eq box17503_12_gram508_checked box17503_12_gram523_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
