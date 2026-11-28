module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram934_run : box17503_5_gram933_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram933_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram933_left

private def box17503_5_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram933_left 0 0 8 10 (-18046266511060) false).map Grid.toRows)
private def box17503_5_gram934_left : Option (Grid 11) := box17503_5_gram934_leftRows.map Grid.ofRows
private theorem box17503_5_gram934_left_eq : splitChild? row17503Orientation.signs box17503_5_gram933_left 0 0 8 10 (-18046266511060) false = box17503_5_gram934_left := by decide +kernel

private def box17503_5_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram933_left 0 0 8 10 (-18046266511060) true).map Grid.toRows)
private def box17503_5_gram934_right : Option (Grid 11) := box17503_5_gram934_rightRows.map Grid.ofRows
private theorem box17503_5_gram934_right_eq : splitChild? row17503Orientation.signs box17503_5_gram933_left 0 0 8 10 (-18046266511060) true = box17503_5_gram934_right := by decide +kernel

private theorem box17503_5_gram935_run : box17503_5_gram934_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram934_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram934_left

private def box17503_5_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram934_left 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram935_left : Option (Grid 11) := box17503_5_gram935_leftRows.map Grid.ofRows
private theorem box17503_5_gram935_left_eq : splitChild? row17503Orientation.signs box17503_5_gram934_left 0 0 1 8 (172069478299726) false = box17503_5_gram935_left := by decide +kernel

private def box17503_5_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram934_left 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram935_right : Option (Grid 11) := box17503_5_gram935_rightRows.map Grid.ofRows
private theorem box17503_5_gram935_right_eq : splitChild? row17503Orientation.signs box17503_5_gram934_left 0 0 1 8 (172069478299726) true = box17503_5_gram935_right := by decide +kernel

private def box17503_5_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram935_left.bind (run row17503Orientation.signs 8 0x91835183a081903153a89184a08384a1a38193818031))).map Grid.toRows)
private def box17503_5_gram936_run0 : Option (Grid 11) := box17503_5_gram936_run0Rows.map Grid.ofRows
private theorem box17503_5_gram936_run0_eq : (box17503_5_gram935_left.bind (run row17503Orientation.signs 8 0x91835183a081903153a89184a08384a1a38193818031)) = box17503_5_gram936_run0 := by decide +kernel

private def box17503_5_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram936_run0.bind (run row17503Orientation.signs 3 0x91835183a081))).map Grid.toRows)
private def box17503_5_gram936_run8 : Option (Grid 11) := box17503_5_gram936_run8Rows.map Grid.ofRows
private theorem box17503_5_gram936_run8_eq : (box17503_5_gram936_run0.bind (run row17503Orientation.signs 3 0x91835183a081)) = box17503_5_gram936_run8 := by decide +kernel

private theorem box17503_5_gram936_run : box17503_5_gram935_left.bind (run row17503Orientation.signs 11 0x91835183a081903153a89184a08384a1a38193818031) = box17503_5_gram936_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91835183a081903153a89184a08384a1a38193818031 box17503_5_gram936_run0_eq (box17503_5_gram936_run8_eq)

private def box17503_5_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram936_run8 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram936_left : Option (Grid 11) := box17503_5_gram936_leftRows.map Grid.ofRows
private theorem box17503_5_gram936_left_eq : splitChild? row17503Orientation.signs box17503_5_gram936_run8 0 0 1 10 (107421595418691) false = box17503_5_gram936_left := by decide +kernel

private def box17503_5_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram936_run8 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram936_right : Option (Grid 11) := box17503_5_gram936_rightRows.map Grid.ofRows
private theorem box17503_5_gram936_right_eq : splitChild? row17503Orientation.signs box17503_5_gram936_run8 0 0 1 10 (107421595418691) true = box17503_5_gram936_right := by decide +kernel

private def box17503_5_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram936_left.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a174a193817451a25175a871a851a86194918487a384a154a140a1a381a081a371))).map Grid.toRows)
private def box17503_5_gram937_run0 : Option (Grid 11) := box17503_5_gram937_run0Rows.map Grid.ofRows
private theorem box17503_5_gram937_run0_eq : (box17503_5_gram936_left.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a174a193817451a25175a871a851a86194918487a384a154a140a1a381a081a371)) = box17503_5_gram937_run0 := by decide +kernel

private def box17503_5_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram937_run0.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a174a193817451a25175a871a851a86194))).map Grid.toRows)
private def box17503_5_gram937_run8 : Option (Grid 11) := box17503_5_gram937_run8Rows.map Grid.ofRows
private theorem box17503_5_gram937_run8_eq : (box17503_5_gram937_run0.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a174a193817451a25175a871a851a86194)) = box17503_5_gram937_run8 := by decide +kernel

private def box17503_5_gram937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram937_run8.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a1))).map Grid.toRows)
private def box17503_5_gram937_run16 : Option (Grid 11) := box17503_5_gram937_run16Rows.map Grid.ofRows
private theorem box17503_5_gram937_run16_eq : (box17503_5_gram937_run8.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a1)) = box17503_5_gram937_run16 := by decide +kernel

private def box17503_5_gram937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram937_run16.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087))).map Grid.toRows)
private def box17503_5_gram937_run24 : Option (Grid 11) := box17503_5_gram937_run24Rows.map Grid.ofRows
private theorem box17503_5_gram937_run24_eq : (box17503_5_gram937_run16.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087)) = box17503_5_gram937_run24 := by decide +kernel

private def box17503_5_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram937_run24.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a2517251))).map Grid.toRows)
private def box17503_5_gram937_run32 : Option (Grid 11) := box17503_5_gram937_run32Rows.map Grid.ofRows
private theorem box17503_5_gram937_run32_eq : (box17503_5_gram937_run24.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a192a150a140a19781a0816571a2517251)) = box17503_5_gram937_run32 := by decide +kernel

private def box17503_5_gram937_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram937_run32.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a1))).map Grid.toRows)
private def box17503_5_gram937_run40 : Option (Grid 11) := box17503_5_gram937_run40Rows.map Grid.ofRows
private theorem box17503_5_gram937_run40_eq : (box17503_5_gram937_run32.bind (run row17503Orientation.signs 8 0x907697859084957460739762605275a154a1)) = box17503_5_gram937_run40 := by decide +kernel

private def box17503_5_gram937_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram937_run40.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_5_gram937_run48 : Option (Grid 11) := box17503_5_gram937_run48Rows.map Grid.ofRows
private theorem box17503_5_gram937_run48_eq : (box17503_5_gram937_run40.bind (run row17503Orientation.signs 1 0x9076)) = box17503_5_gram937_run48 := by decide +kernel

private theorem box17503_5_gram937_run : box17503_5_gram936_left.bind (run row17503Orientation.signs 49 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a174a193817451a25175a871a851a86194918487a384a154a140a1a381a081a371) = box17503_5_gram937_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a174a193817451a25175a871a851a86194918487a384a154a140a1a381a081a371 box17503_5_gram937_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a174a193817451a25175a871a851a86194 box17503_5_gram937_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a1 box17503_5_gram937_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087 box17503_5_gram937_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x907697859084957460739762605275a154a192a150a140a19781a0816571a2517251 box17503_5_gram937_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x907697859084957460739762605275a154a1 box17503_5_gram937_run40_eq (box17503_5_gram937_run48_eq))))))

def box17503_5_gram937 : Tree 11 := .close 49 0x907697859084957460739762605275a154a192a150a140a19781a0816571a25172518031703184a021a071a881a75187a087a9749783918371837083817387a175a174a193817451a25175a871a851a86194918487a384a154a140a1a381a081a371
private theorem box17503_5_gram937_checked : box17503_5_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram936_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram937_run (by decide +kernel)

private def box17503_5_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram936_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781745182a071a85187a08787a175a154a1a25151a851a487a384a1a371))).map Grid.toRows)
private def box17503_5_gram938_run0 : Option (Grid 11) := box17503_5_gram938_run0Rows.map Grid.ofRows
private theorem box17503_5_gram938_run0_eq : (box17503_5_gram936_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781745182a071a85187a08787a175a154a1a25151a851a487a384a1a371)) = box17503_5_gram938_run0 := by decide +kernel

private def box17503_5_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram938_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781745182a071a85187a08787a1))).map Grid.toRows)
private def box17503_5_gram938_run8 : Option (Grid 11) := box17503_5_gram938_run8Rows.map Grid.ofRows
private theorem box17503_5_gram938_run8_eq : (box17503_5_gram938_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781745182a071a85187a08787a1)) = box17503_5_gram938_run8 := by decide +kernel

private def box17503_5_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram938_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a1))).map Grid.toRows)
private def box17503_5_gram938_run16 : Option (Grid 11) := box17503_5_gram938_run16Rows.map Grid.ofRows
private theorem box17503_5_gram938_run16_eq : (box17503_5_gram938_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a1)) = box17503_5_gram938_run16 := by decide +kernel

private theorem box17503_5_gram938_run : box17503_5_gram936_right.bind (run row17503Orientation.signs 24 0xa21021a99276a28572859184a97475a174a19781745182a071a85187a08787a175a154a1a25151a851a487a384a1a371) = box17503_5_gram938_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a28572859184a97475a174a19781745182a071a85187a08787a175a154a1a25151a851a487a384a1a371 box17503_5_gram938_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a28572859184a97475a174a19781745182a071a85187a08787a1 box17503_5_gram938_run8_eq (box17503_5_gram938_run16_eq))

def box17503_5_gram938 : Tree 11 := .close 24 0xa21021a99276a28572859184a97475a174a19781745182a071a85187a08787a175a154a1a25151a851a487a384a1a371
private theorem box17503_5_gram938_checked : box17503_5_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram936_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram938_run (by decide +kernel)

def box17503_5_gram936 : Tree 11 := .split 11 0x91835183a081903153a89184a08384a1a38193818031 1 10 (107421595418691) box17503_5_gram937 box17503_5_gram938
private theorem box17503_5_gram936_checked : box17503_5_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram935_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram936_run box17503_5_gram936_left_eq box17503_5_gram936_right_eq box17503_5_gram937_checked box17503_5_gram938_checked

private def box17503_5_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram935_right.bind (run row17503Orientation.signs 7 0x438151a8a08384a1a38184318031))).map Grid.toRows)
private def box17503_5_gram939_run0 : Option (Grid 11) := box17503_5_gram939_run0Rows.map Grid.ofRows
private theorem box17503_5_gram939_run0_eq : (box17503_5_gram935_right.bind (run row17503Orientation.signs 7 0x438151a8a08384a1a38184318031)) = box17503_5_gram939_run0 := by decide +kernel

private theorem box17503_5_gram939_run : box17503_5_gram935_right.bind (run row17503Orientation.signs 7 0x438151a8a08384a1a38184318031) = box17503_5_gram939_run0 :=
  box17503_5_gram939_run0_eq

private def box17503_5_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram939_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram939_left : Option (Grid 11) := box17503_5_gram939_leftRows.map Grid.ofRows
private theorem box17503_5_gram939_left_eq : splitChild? row17503Orientation.signs box17503_5_gram939_run0 0 0 1 10 (107421595418691) false = box17503_5_gram939_left := by decide +kernel

private def box17503_5_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram939_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram939_right : Option (Grid 11) := box17503_5_gram939_rightRows.map Grid.ofRows
private theorem box17503_5_gram939_right_eq : splitChild? row17503Orientation.signs box17503_5_gram939_run0 0 0 1 10 (107421595418691) true = box17503_5_gram939_right := by decide +kernel

private def box17503_5_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram939_left.bind (run row17503Orientation.signs 8 0x6194a97497a164a7a97474a1978171a8a087918387a193817251903171a4918375a174a19381745175a851a8918487a3918384a154a1a381a081a371))).map Grid.toRows)
private def box17503_5_gram940_run0 : Option (Grid 11) := box17503_5_gram940_run0Rows.map Grid.ofRows
private theorem box17503_5_gram940_run0_eq : (box17503_5_gram939_left.bind (run row17503Orientation.signs 8 0x6194a97497a164a7a97474a1978171a8a087918387a193817251903171a4918375a174a19381745175a851a8918487a3918384a154a1a381a081a371)) = box17503_5_gram940_run0 := by decide +kernel

private def box17503_5_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram940_run0.bind (run row17503Orientation.signs 8 0x6194a97497a164a7a97474a1978171a8a087918387a193817251903171a4918375a174a19381745175a851a8))).map Grid.toRows)
private def box17503_5_gram940_run8 : Option (Grid 11) := box17503_5_gram940_run8Rows.map Grid.ofRows
private theorem box17503_5_gram940_run8_eq : (box17503_5_gram940_run0.bind (run row17503Orientation.signs 8 0x6194a97497a164a7a97474a1978171a8a087918387a193817251903171a4918375a174a19381745175a851a8)) = box17503_5_gram940_run8 := by decide +kernel

private def box17503_5_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram940_run8.bind (run row17503Orientation.signs 8 0x6194a97497a164a7a97474a1978171a8a087918387a1938172519031))).map Grid.toRows)
private def box17503_5_gram940_run16 : Option (Grid 11) := box17503_5_gram940_run16Rows.map Grid.ofRows
private theorem box17503_5_gram940_run16_eq : (box17503_5_gram940_run8.bind (run row17503Orientation.signs 8 0x6194a97497a164a7a97474a1978171a8a087918387a1938172519031)) = box17503_5_gram940_run16 := by decide +kernel

private def box17503_5_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram940_run16.bind (run row17503Orientation.signs 6 0x6194a97497a164a7a97474a1))).map Grid.toRows)
private def box17503_5_gram940_run24 : Option (Grid 11) := box17503_5_gram940_run24Rows.map Grid.ofRows
private theorem box17503_5_gram940_run24_eq : (box17503_5_gram940_run16.bind (run row17503Orientation.signs 6 0x6194a97497a164a7a97474a1)) = box17503_5_gram940_run24 := by decide +kernel

private theorem box17503_5_gram940_run : box17503_5_gram939_left.bind (run row17503Orientation.signs 30 0x6194a97497a164a7a97474a1978171a8a087918387a193817251903171a4918375a174a19381745175a851a8918487a3918384a154a1a381a081a371) = box17503_5_gram940_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x6194a97497a164a7a97474a1978171a8a087918387a193817251903171a4918375a174a19381745175a851a8918487a3918384a154a1a381a081a371 box17503_5_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x6194a97497a164a7a97474a1978171a8a087918387a193817251903171a4918375a174a19381745175a851a8 box17503_5_gram940_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x6194a97497a164a7a97474a1978171a8a087918387a1938172519031 box17503_5_gram940_run16_eq (box17503_5_gram940_run24_eq)))

private def box17503_5_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram940_run24 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram940_left : Option (Grid 11) := box17503_5_gram940_leftRows.map Grid.ofRows
private theorem box17503_5_gram940_left_eq : splitChild? row17503Orientation.signs box17503_5_gram940_run24 0 0 8 10 (-30814170640722) false = box17503_5_gram940_left := by decide +kernel

private def box17503_5_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram940_run24 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram940_right : Option (Grid 11) := box17503_5_gram940_rightRows.map Grid.ofRows
private theorem box17503_5_gram940_right_eq : splitChild? row17503Orientation.signs box17503_5_gram940_run24 0 0 8 10 (-30814170640722) true = box17503_5_gram940_right := by decide +kernel

private def box17503_5_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram940_left.bind (run row17503Orientation.signs 8 0x409880949062605240a16571409892769062605297a175a16571725175a851a850a89276a97497a1))).map Grid.toRows)
private def box17503_5_gram941_run0 : Option (Grid 11) := box17503_5_gram941_run0Rows.map Grid.ofRows
private theorem box17503_5_gram941_run0_eq : (box17503_5_gram940_left.bind (run row17503Orientation.signs 8 0x409880949062605240a16571409892769062605297a175a16571725175a851a850a89276a97497a1)) = box17503_5_gram941_run0 := by decide +kernel

private def box17503_5_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram941_run0.bind (run row17503Orientation.signs 8 0x409880949062605240a16571409892769062605297a175a1))).map Grid.toRows)
private def box17503_5_gram941_run8 : Option (Grid 11) := box17503_5_gram941_run8Rows.map Grid.ofRows
private theorem box17503_5_gram941_run8_eq : (box17503_5_gram941_run0.bind (run row17503Orientation.signs 8 0x409880949062605240a16571409892769062605297a175a1)) = box17503_5_gram941_run8 := by decide +kernel

private def box17503_5_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram941_run8.bind (run row17503Orientation.signs 4 0x4098809490626052))).map Grid.toRows)
private def box17503_5_gram941_run16 : Option (Grid 11) := box17503_5_gram941_run16Rows.map Grid.ofRows
private theorem box17503_5_gram941_run16_eq : (box17503_5_gram941_run8.bind (run row17503Orientation.signs 4 0x4098809490626052)) = box17503_5_gram941_run16 := by decide +kernel

private theorem box17503_5_gram941_run : box17503_5_gram940_left.bind (run row17503Orientation.signs 20 0x409880949062605240a16571409892769062605297a175a16571725175a851a850a89276a97497a1) = box17503_5_gram941_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x409880949062605240a16571409892769062605297a175a16571725175a851a850a89276a97497a1 box17503_5_gram941_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x409880949062605240a16571409892769062605297a175a1 box17503_5_gram941_run8_eq (box17503_5_gram941_run16_eq))

def box17503_5_gram941 : Tree 11 := .close 20 0x409880949062605240a16571409892769062605297a175a16571725175a851a850a89276a97497a1
private theorem box17503_5_gram941_checked : box17503_5_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram940_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram941_run (by decide +kernel)

private def box17503_5_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram940_right.bind (run row17503Orientation.signs 8 0x512021a950a8a0879276a974a25172517031215097a875a871a851a850a8a0879184a974708397a187a184a1a081))).map Grid.toRows)
private def box17503_5_gram942_run0 : Option (Grid 11) := box17503_5_gram942_run0Rows.map Grid.ofRows
private theorem box17503_5_gram942_run0_eq : (box17503_5_gram940_right.bind (run row17503Orientation.signs 8 0x512021a950a8a0879276a974a25172517031215097a875a871a851a850a8a0879184a974708397a187a184a1a081)) = box17503_5_gram942_run0 := by decide +kernel

private def box17503_5_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram942_run0.bind (run row17503Orientation.signs 8 0x512021a950a8a0879276a974a25172517031215097a875a871a851a850a8))).map Grid.toRows)
private def box17503_5_gram942_run8 : Option (Grid 11) := box17503_5_gram942_run8Rows.map Grid.ofRows
private theorem box17503_5_gram942_run8_eq : (box17503_5_gram942_run0.bind (run row17503Orientation.signs 8 0x512021a950a8a0879276a974a25172517031215097a875a871a851a850a8)) = box17503_5_gram942_run8 := by decide +kernel

private def box17503_5_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram942_run8.bind (run row17503Orientation.signs 7 0x512021a950a8a0879276a974a251))).map Grid.toRows)
private def box17503_5_gram942_run16 : Option (Grid 11) := box17503_5_gram942_run16Rows.map Grid.ofRows
private theorem box17503_5_gram942_run16_eq : (box17503_5_gram942_run8.bind (run row17503Orientation.signs 7 0x512021a950a8a0879276a974a251)) = box17503_5_gram942_run16 := by decide +kernel

private theorem box17503_5_gram942_run : box17503_5_gram940_right.bind (run row17503Orientation.signs 23 0x512021a950a8a0879276a974a25172517031215097a875a871a851a850a8a0879184a974708397a187a184a1a081) = box17503_5_gram942_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x512021a950a8a0879276a974a25172517031215097a875a871a851a850a8a0879184a974708397a187a184a1a081 box17503_5_gram942_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a950a8a0879276a974a25172517031215097a875a871a851a850a8 box17503_5_gram942_run8_eq (box17503_5_gram942_run16_eq))

def box17503_5_gram942 : Tree 11 := .close 23 0x512021a950a8a0879276a974a25172517031215097a875a871a851a850a8a0879184a974708397a187a184a1a081
private theorem box17503_5_gram942_checked : box17503_5_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram940_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram942_run (by decide +kernel)

def box17503_5_gram940 : Tree 11 := .split 30 0x6194a97497a164a7a97474a1978171a8a087918387a193817251903171a4918375a174a19381745175a851a8918487a3918384a154a1a381a081a371 8 10 (-30814170640722) box17503_5_gram941 box17503_5_gram942
private theorem box17503_5_gram940_checked : box17503_5_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram939_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram940_run box17503_5_gram940_left_eq box17503_5_gram940_right_eq box17503_5_gram941_checked box17503_5_gram942_checked

private def box17503_5_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram939_right.bind (run row17503Orientation.signs 8 0x9183938171a4918393817451903187a5918375a154a1938151a851a49184918384a1))).map Grid.toRows)
private def box17503_5_gram943_run0 : Option (Grid 11) := box17503_5_gram943_run0Rows.map Grid.ofRows
private theorem box17503_5_gram943_run0_eq : (box17503_5_gram939_right.bind (run row17503Orientation.signs 8 0x9183938171a4918393817451903187a5918375a154a1938151a851a49184918384a1)) = box17503_5_gram943_run0 := by decide +kernel

private def box17503_5_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram943_run0.bind (run row17503Orientation.signs 8 0x9183938171a4918393817451903187a59183))).map Grid.toRows)
private def box17503_5_gram943_run8 : Option (Grid 11) := box17503_5_gram943_run8Rows.map Grid.ofRows
private theorem box17503_5_gram943_run8_eq : (box17503_5_gram943_run0.bind (run row17503Orientation.signs 8 0x9183938171a4918393817451903187a59183)) = box17503_5_gram943_run8 := by decide +kernel

private def box17503_5_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram943_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_5_gram943_run16 : Option (Grid 11) := box17503_5_gram943_run16Rows.map Grid.ofRows
private theorem box17503_5_gram943_run16_eq : (box17503_5_gram943_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_5_gram943_run16 := by decide +kernel

private theorem box17503_5_gram943_run : box17503_5_gram939_right.bind (run row17503Orientation.signs 17 0x9183938171a4918393817451903187a5918375a154a1938151a851a49184918384a1) = box17503_5_gram943_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9183938171a4918393817451903187a5918375a154a1938151a851a49184918384a1 box17503_5_gram943_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9183938171a4918393817451903187a59183 box17503_5_gram943_run8_eq (box17503_5_gram943_run16_eq))

private def box17503_5_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram943_run16 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram943_left : Option (Grid 11) := box17503_5_gram943_leftRows.map Grid.ofRows
private theorem box17503_5_gram943_left_eq : splitChild? row17503Orientation.signs box17503_5_gram943_run16 0 0 8 10 (-30814170640722) false = box17503_5_gram943_left := by decide +kernel

private def box17503_5_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram943_run16 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram943_right : Option (Grid 11) := box17503_5_gram943_rightRows.map Grid.ofRows
private theorem box17503_5_gram943_right_eq : splitChild? row17503Orientation.signs box17503_5_gram943_run16 0 0 8 10 (-30814170640722) true = box17503_5_gram943_right := by decide +kernel

private def box17503_5_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram943_left.bind (run row17503Orientation.signs 3 0x75a1a25151a8))).map Grid.toRows)
private def box17503_5_gram944_run0 : Option (Grid 11) := box17503_5_gram944_run0Rows.map Grid.ofRows
private theorem box17503_5_gram944_run0_eq : (box17503_5_gram943_left.bind (run row17503Orientation.signs 3 0x75a1a25151a8)) = box17503_5_gram944_run0 := by decide +kernel

private theorem box17503_5_gram944_run : box17503_5_gram943_left.bind (run row17503Orientation.signs 3 0x75a1a25151a8) = box17503_5_gram944_run0 :=
  box17503_5_gram944_run0_eq

private def box17503_5_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram944_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram944_left : Option (Grid 11) := box17503_5_gram944_leftRows.map Grid.ofRows
private theorem box17503_5_gram944_left_eq : splitChild? row17503Orientation.signs box17503_5_gram944_run0 0 0 1 8 (184433201313025) false = box17503_5_gram944_left := by decide +kernel

private def box17503_5_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram944_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram944_right : Option (Grid 11) := box17503_5_gram944_rightRows.map Grid.ofRows
private theorem box17503_5_gram944_right_eq : splitChild? row17503Orientation.signs box17503_5_gram944_run0 0 0 1 8 (184433201313025) true = box17503_5_gram944_right := by decide +kernel

private def box17503_5_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram944_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215051a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_5_gram945_run0 : Option (Grid 11) := box17503_5_gram945_run0Rows.map Grid.ofRows
private theorem box17503_5_gram945_run0_eq : (box17503_5_gram944_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215051a850a8a0879184918387a184a19381a0818031)) = box17503_5_gram945_run0 := by decide +kernel

private def box17503_5_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram945_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215051a850a8))).map Grid.toRows)
private def box17503_5_gram945_run8 : Option (Grid 11) := box17503_5_gram945_run8Rows.map Grid.ofRows
private theorem box17503_5_gram945_run8_eq : (box17503_5_gram945_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215051a850a8)) = box17503_5_gram945_run8 := by decide +kernel

private def box17503_5_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram945_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762))).map Grid.toRows)
private def box17503_5_gram945_run16 : Option (Grid 11) := box17503_5_gram945_run16Rows.map Grid.ofRows
private theorem box17503_5_gram945_run16_eq : (box17503_5_gram945_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762)) = box17503_5_gram945_run16 := by decide +kernel

private theorem box17503_5_gram945_run : box17503_5_gram944_left.bind (run row17503Orientation.signs 21 0x21a7219772969276976292a19781a2517251a941215051a850a8a0879184918387a184a19381a0818031) = box17503_5_gram945_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276976292a19781a2517251a941215051a850a8a0879184918387a184a19381a0818031 box17503_5_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276976292a19781a2517251a941215051a850a8 box17503_5_gram945_run8_eq (box17503_5_gram945_run16_eq))

def box17503_5_gram945 : Tree 11 := .close 21 0x21a7219772969276976292a19781a2517251a941215051a850a8a0879184918387a184a19381a0818031
private theorem box17503_5_gram945_checked : box17503_5_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram944_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram945_run (by decide +kernel)

private def box17503_5_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram944_right.bind (run row17503Orientation.signs 8 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a193817251a94182a0215053a851a850a843989184918384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram946_run0 : Option (Grid 11) := box17503_5_gram946_run0Rows.map Grid.ofRows
private theorem box17503_5_gram946_run0_eq : (box17503_5_gram944_right.bind (run row17503Orientation.signs 8 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a193817251a94182a0215053a851a850a843989184918384a1a38193814381a0818031)) = box17503_5_gram946_run0 := by decide +kernel

private def box17503_5_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram946_run0.bind (run row17503Orientation.signs 8 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a193817251a94182a0215053a851a850a84398))).map Grid.toRows)
private def box17503_5_gram946_run8 : Option (Grid 11) := box17503_5_gram946_run8Rows.map Grid.ofRows
private theorem box17503_5_gram946_run8_eq : (box17503_5_gram946_run0.bind (run row17503Orientation.signs 8 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a193817251a94182a0215053a851a850a84398)) = box17503_5_gram946_run8 := by decide +kernel

private def box17503_5_gram946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram946_run8.bind (run row17503Orientation.signs 8 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a19381))).map Grid.toRows)
private def box17503_5_gram946_run16 : Option (Grid 11) := box17503_5_gram946_run16Rows.map Grid.ofRows
private theorem box17503_5_gram946_run16_eq : (box17503_5_gram946_run8.bind (run row17503Orientation.signs 8 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a19381)) = box17503_5_gram946_run16 := by decide +kernel

private def box17503_5_gram946_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram946_run16.bind (run row17503Orientation.signs 8 0x934242a1a291a271a2514251a9412130321021a993a842987296))).map Grid.toRows)
private def box17503_5_gram946_run24 : Option (Grid 11) := box17503_5_gram946_run24Rows.map Grid.ofRows
private theorem box17503_5_gram946_run24_eq : (box17503_5_gram946_run16.bind (run row17503Orientation.signs 8 0x934242a1a291a271a2514251a9412130321021a993a842987296)) = box17503_5_gram946_run24 := by decide +kernel

private def box17503_5_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram946_run24.bind (run row17503Orientation.signs 5 0x934242a1a291a271a251))).map Grid.toRows)
private def box17503_5_gram946_run32 : Option (Grid 11) := box17503_5_gram946_run32Rows.map Grid.ofRows
private theorem box17503_5_gram946_run32_eq : (box17503_5_gram946_run24.bind (run row17503Orientation.signs 5 0x934242a1a291a271a251)) = box17503_5_gram946_run32 := by decide +kernel

private theorem box17503_5_gram946_run : box17503_5_gram944_right.bind (run row17503Orientation.signs 37 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a193817251a94182a0215053a851a850a843989184918384a1a38193814381a0818031) = box17503_5_gram946_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a193817251a94182a0215053a851a850a843989184918384a1a38193814381a0818031 box17503_5_gram946_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a193817251a94182a0215053a851a850a84398 box17503_5_gram946_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a19381 box17503_5_gram946_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x934242a1a291a271a2514251a9412130321021a993a842987296 box17503_5_gram946_run24_eq (box17503_5_gram946_run32_eq))))

def box17503_5_gram946 : Tree 11 := .close 37 0x934242a1a291a271a2514251a9412130321021a993a8429872969276a28592859183954397a154a193817251a94182a0215053a851a850a843989184918384a1a38193814381a0818031
private theorem box17503_5_gram946_checked : box17503_5_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram944_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram946_run (by decide +kernel)

def box17503_5_gram944 : Tree 11 := .split 3 0x75a1a25151a8 1 8 (184433201313025) box17503_5_gram945 box17503_5_gram946
private theorem box17503_5_gram944_checked : box17503_5_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram943_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram944_run box17503_5_gram944_left_eq box17503_5_gram944_right_eq box17503_5_gram945_checked box17503_5_gram946_checked

private def box17503_5_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram943_right.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8918375a154a140a19381a371a251a94171a851a850a8a087918487a184a1a081))).map Grid.toRows)
private def box17503_5_gram947_run0 : Option (Grid 11) := box17503_5_gram947_run0Rows.map Grid.ofRows
private theorem box17503_5_gram947_run0_eq : (box17503_5_gram943_right.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8918375a154a140a19381a371a251a94171a851a850a8a087918487a184a1a081)) = box17503_5_gram947_run0 := by decide +kernel

private def box17503_5_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram947_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8918375a154a140a19381a371a251a941))).map Grid.toRows)
private def box17503_5_gram947_run8 : Option (Grid 11) := box17503_5_gram947_run8Rows.map Grid.ofRows
private theorem box17503_5_gram947_run8_eq : (box17503_5_gram947_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8918375a154a140a19381a371a251a941)) = box17503_5_gram947_run8 := by decide +kernel

private def box17503_5_gram947_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram947_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8))).map Grid.toRows)
private def box17503_5_gram947_run16 : Option (Grid 11) := box17503_5_gram947_run16Rows.map Grid.ofRows
private theorem box17503_5_gram947_run16_eq : (box17503_5_gram947_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8)) = box17503_5_gram947_run16 := by decide +kernel

private def box17503_5_gram947_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram947_run16.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94192769183))).map Grid.toRows)
private def box17503_5_gram947_run24 : Option (Grid 11) := box17503_5_gram947_run24Rows.map Grid.ofRows
private theorem box17503_5_gram947_run24_eq : (box17503_5_gram947_run16.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94192769183)) = box17503_5_gram947_run24 := by decide +kernel

private theorem box17503_5_gram947_run : box17503_5_gram943_right.bind (run row17503Orientation.signs 32 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8918375a154a140a19381a371a251a94171a851a850a8a087918487a184a1a081) = box17503_5_gram947_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8918375a154a140a19381a371a251a94171a851a850a8a087918487a184a1a081 box17503_5_gram947_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8918375a154a140a19381a371a251a941 box17503_5_gram947_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8 box17503_5_gram947_run16_eq (box17503_5_gram947_run24_eq)))

def box17503_5_gram947 : Tree 11 := .close 32 0x843043104098905292a1a94192769183954397a897a197817251a94193a853a8918375a154a140a19381a371a251a94171a851a850a8a087918487a184a1a081
private theorem box17503_5_gram947_checked : box17503_5_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram943_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram947_run (by decide +kernel)

def box17503_5_gram943 : Tree 11 := .split 17 0x9183938171a4918393817451903187a5918375a154a1938151a851a49184918384a1 8 10 (-30814170640722) box17503_5_gram944 box17503_5_gram947
private theorem box17503_5_gram943_checked : box17503_5_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram939_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram943_run box17503_5_gram943_left_eq box17503_5_gram943_right_eq box17503_5_gram944_checked box17503_5_gram947_checked

def box17503_5_gram939 : Tree 11 := .split 7 0x438151a8a08384a1a38184318031 1 10 (107421595418691) box17503_5_gram940 box17503_5_gram943
private theorem box17503_5_gram939_checked : box17503_5_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram935_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram939_run box17503_5_gram939_left_eq box17503_5_gram939_right_eq box17503_5_gram940_checked box17503_5_gram943_checked

def box17503_5_gram935 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram936 box17503_5_gram939
private theorem box17503_5_gram935_checked : box17503_5_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram934_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram935_run box17503_5_gram935_left_eq box17503_5_gram935_right_eq box17503_5_gram936_checked box17503_5_gram939_checked

private def box17503_5_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram934_right.bind (run row17503Orientation.signs 5 0xa38784a587a354a151a8))).map Grid.toRows)
private def box17503_5_gram948_run0 : Option (Grid 11) := box17503_5_gram948_run0Rows.map Grid.ofRows
private theorem box17503_5_gram948_run0_eq : (box17503_5_gram934_right.bind (run row17503Orientation.signs 5 0xa38784a587a354a151a8)) = box17503_5_gram948_run0 := by decide +kernel

private theorem box17503_5_gram948_run : box17503_5_gram934_right.bind (run row17503Orientation.signs 5 0xa38784a587a354a151a8) = box17503_5_gram948_run0 :=
  box17503_5_gram948_run0_eq

private def box17503_5_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram948_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram948_left : Option (Grid 11) := box17503_5_gram948_leftRows.map Grid.ofRows
private theorem box17503_5_gram948_left_eq : splitChild? row17503Orientation.signs box17503_5_gram948_run0 0 0 1 8 (172069478299726) false = box17503_5_gram948_left := by decide +kernel

private def box17503_5_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram948_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram948_right : Option (Grid 11) := box17503_5_gram948_rightRows.map Grid.ofRows
private theorem box17503_5_gram948_right_eq : splitChild? row17503Orientation.signs box17503_5_gram948_run0 0 0 1 8 (172069478299726) true = box17503_5_gram948_right := by decide +kernel

private def box17503_5_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram948_left.bind (run row17503Orientation.signs 8 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a08791837183518370838173807387a1938153a871a8918487a3918384a1a38193818031))).map Grid.toRows)
private def box17503_5_gram949_run0 : Option (Grid 11) := box17503_5_gram949_run0Rows.map Grid.ofRows
private theorem box17503_5_gram949_run0_eq : (box17503_5_gram948_left.bind (run row17503Orientation.signs 8 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a08791837183518370838173807387a1938153a871a8918487a3918384a1a38193818031)) = box17503_5_gram949_run0 := by decide +kernel

private def box17503_5_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram949_run0.bind (run row17503Orientation.signs 8 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a08791837183518370838173807387a1938153a8))).map Grid.toRows)
private def box17503_5_gram949_run8 : Option (Grid 11) := box17503_5_gram949_run8Rows.map Grid.ofRows
private theorem box17503_5_gram949_run8_eq : (box17503_5_gram949_run0.bind (run row17503Orientation.signs 8 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a08791837183518370838173807387a1938153a8)) = box17503_5_gram949_run8 := by decide +kernel

private def box17503_5_gram949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram949_run8.bind (run row17503Orientation.signs 8 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a0879183))).map Grid.toRows)
private def box17503_5_gram949_run16 : Option (Grid 11) := box17503_5_gram949_run16Rows.map Grid.ofRows
private theorem box17503_5_gram949_run16_eq : (box17503_5_gram949_run8.bind (run row17503Orientation.signs 8 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a0879183)) = box17503_5_gram949_run16 := by decide +kernel

private def box17503_5_gram949_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram949_run16.bind (run row17503Orientation.signs 8 0x907690a46073976240a1a9819781a0817251a9419231))).map Grid.toRows)
private def box17503_5_gram949_run24 : Option (Grid 11) := box17503_5_gram949_run24Rows.map Grid.ofRows
private theorem box17503_5_gram949_run24_eq : (box17503_5_gram949_run16.bind (run row17503Orientation.signs 8 0x907690a46073976240a1a9819781a0817251a9419231)) = box17503_5_gram949_run24 := by decide +kernel

private def box17503_5_gram949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram949_run24.bind (run row17503Orientation.signs 3 0x907690a46073))).map Grid.toRows)
private def box17503_5_gram949_run32 : Option (Grid 11) := box17503_5_gram949_run32Rows.map Grid.ofRows
private theorem box17503_5_gram949_run32_eq : (box17503_5_gram949_run24.bind (run row17503Orientation.signs 3 0x907690a46073)) = box17503_5_gram949_run32 := by decide +kernel

private theorem box17503_5_gram949_run : box17503_5_gram948_left.bind (run row17503Orientation.signs 35 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a08791837183518370838173807387a1938153a871a8918487a3918384a1a38193818031) = box17503_5_gram949_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a08791837183518370838173807387a1938153a871a8918487a3918384a1a38193818031 box17503_5_gram949_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a08791837183518370838173807387a1938153a8 box17503_5_gram949_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a0879183 box17503_5_gram949_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x907690a46073976240a1a9819781a0817251a9419231 box17503_5_gram949_run24_eq (box17503_5_gram949_run32_eq))))

def box17503_5_gram949 : Tree 11 := .close 35 0x907690a46073976240a1a9819781a0817251a941923132702170723075a86387a187a08791837183518370838173807387a1938153a871a8918487a3918384a1a38193818031
private theorem box17503_5_gram949_checked : box17503_5_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram948_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram949_run (by decide +kernel)

private def box17503_5_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram948_right.bind (run row17503Orientation.signs 8 0x918374819381918393819041918487a3918384a1a38184318031))).map Grid.toRows)
private def box17503_5_gram950_run0 : Option (Grid 11) := box17503_5_gram950_run0Rows.map Grid.ofRows
private theorem box17503_5_gram950_run0_eq : (box17503_5_gram948_right.bind (run row17503Orientation.signs 8 0x918374819381918393819041918487a3918384a1a38184318031)) = box17503_5_gram950_run0 := by decide +kernel

private def box17503_5_gram950_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram950_run0.bind (run row17503Orientation.signs 5 0x91837481938191839381))).map Grid.toRows)
private def box17503_5_gram950_run8 : Option (Grid 11) := box17503_5_gram950_run8Rows.map Grid.ofRows
private theorem box17503_5_gram950_run8_eq : (box17503_5_gram950_run0.bind (run row17503Orientation.signs 5 0x91837481938191839381)) = box17503_5_gram950_run8 := by decide +kernel

private theorem box17503_5_gram950_run : box17503_5_gram948_right.bind (run row17503Orientation.signs 13 0x918374819381918393819041918487a3918384a1a38184318031) = box17503_5_gram950_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x918374819381918393819041918487a3918384a1a38184318031 box17503_5_gram950_run0_eq (box17503_5_gram950_run8_eq)

private def box17503_5_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram950_run8 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram950_left : Option (Grid 11) := box17503_5_gram950_leftRows.map Grid.ofRows
private theorem box17503_5_gram950_left_eq : splitChild? row17503Orientation.signs box17503_5_gram950_run8 0 0 8 10 (-5278362381398) false = box17503_5_gram950_left := by decide +kernel

private def box17503_5_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram950_run8 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram950_right : Option (Grid 11) := box17503_5_gram950_rightRows.map Grid.ofRows
private theorem box17503_5_gram950_right_eq : splitChild? row17503Orientation.signs box17503_5_gram950_run8 0 0 8 10 (-5278362381398) true = box17503_5_gram950_right := by decide +kernel

private def box17503_5_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram950_left.bind (run row17503Orientation.signs 8 0x93a8a9419183745154a893a851a8a387a2859381a941))).map Grid.toRows)
private def box17503_5_gram951_run0 : Option (Grid 11) := box17503_5_gram951_run0Rows.map Grid.ofRows
private theorem box17503_5_gram951_run0_eq : (box17503_5_gram950_left.bind (run row17503Orientation.signs 8 0x93a8a9419183745154a893a851a8a387a2859381a941)) = box17503_5_gram951_run0 := by decide +kernel

private def box17503_5_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram951_run0.bind (run row17503Orientation.signs 3 0x93a8a9419183))).map Grid.toRows)
private def box17503_5_gram951_run8 : Option (Grid 11) := box17503_5_gram951_run8Rows.map Grid.ofRows
private theorem box17503_5_gram951_run8_eq : (box17503_5_gram951_run0.bind (run row17503Orientation.signs 3 0x93a8a9419183)) = box17503_5_gram951_run8 := by decide +kernel

private theorem box17503_5_gram951_run : box17503_5_gram950_left.bind (run row17503Orientation.signs 11 0x93a8a9419183745154a893a851a8a387a2859381a941) = box17503_5_gram951_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a9419183745154a893a851a8a387a2859381a941 box17503_5_gram951_run0_eq (box17503_5_gram951_run8_eq)

private def box17503_5_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram951_run8 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram951_left : Option (Grid 11) := box17503_5_gram951_leftRows.map Grid.ofRows
private theorem box17503_5_gram951_left_eq : splitChild? row17503Orientation.signs box17503_5_gram951_run8 0 0 1 10 (107421595418691) false = box17503_5_gram951_left := by decide +kernel

private def box17503_5_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram951_run8 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram951_right : Option (Grid 11) := box17503_5_gram951_rightRows.map Grid.ofRows
private theorem box17503_5_gram951_right_eq : splitChild? row17503Orientation.signs box17503_5_gram951_run8 0 0 1 10 (107421595418691) true = box17503_5_gram951_right := by decide +kernel

private def box17503_5_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram951_left.bind (run row17503Orientation.signs 8 0x927697a4a98374a192a1a371a2517251a941215075a893a891a871a851a850a881a7a387a187a08791837183708387a1a941))).map Grid.toRows)
private def box17503_5_gram952_run0 : Option (Grid 11) := box17503_5_gram952_run0Rows.map Grid.ofRows
private theorem box17503_5_gram952_run0_eq : (box17503_5_gram951_left.bind (run row17503Orientation.signs 8 0x927697a4a98374a192a1a371a2517251a941215075a893a891a871a851a850a881a7a387a187a08791837183708387a1a941)) = box17503_5_gram952_run0 := by decide +kernel

private def box17503_5_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram952_run0.bind (run row17503Orientation.signs 8 0x927697a4a98374a192a1a371a2517251a941215075a893a891a871a851a850a881a7))).map Grid.toRows)
private def box17503_5_gram952_run8 : Option (Grid 11) := box17503_5_gram952_run8Rows.map Grid.ofRows
private theorem box17503_5_gram952_run8_eq : (box17503_5_gram952_run0.bind (run row17503Orientation.signs 8 0x927697a4a98374a192a1a371a2517251a941215075a893a891a871a851a850a881a7)) = box17503_5_gram952_run8 := by decide +kernel

private def box17503_5_gram952_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram952_run8.bind (run row17503Orientation.signs 8 0x927697a4a98374a192a1a371a2517251a941))).map Grid.toRows)
private def box17503_5_gram952_run16 : Option (Grid 11) := box17503_5_gram952_run16Rows.map Grid.ofRows
private theorem box17503_5_gram952_run16_eq : (box17503_5_gram952_run8.bind (run row17503Orientation.signs 8 0x927697a4a98374a192a1a371a2517251a941)) = box17503_5_gram952_run16 := by decide +kernel

private def box17503_5_gram952_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram952_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_5_gram952_run24 : Option (Grid 11) := box17503_5_gram952_run24Rows.map Grid.ofRows
private theorem box17503_5_gram952_run24_eq : (box17503_5_gram952_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_5_gram952_run24 := by decide +kernel

private theorem box17503_5_gram952_run : box17503_5_gram951_left.bind (run row17503Orientation.signs 25 0x927697a4a98374a192a1a371a2517251a941215075a893a891a871a851a850a881a7a387a187a08791837183708387a1a941) = box17503_5_gram952_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x927697a4a98374a192a1a371a2517251a941215075a893a891a871a851a850a881a7a387a187a08791837183708387a1a941 box17503_5_gram952_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x927697a4a98374a192a1a371a2517251a941215075a893a891a871a851a850a881a7 box17503_5_gram952_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a4a98374a192a1a371a2517251a941 box17503_5_gram952_run16_eq (box17503_5_gram952_run24_eq)))

def box17503_5_gram952 : Tree 11 := .close 25 0x927697a4a98374a192a1a371a2517251a941215075a893a891a871a851a850a881a7a387a187a08791837183708387a1a941
private theorem box17503_5_gram952_checked : box17503_5_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram951_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram952_run (by decide +kernel)

private def box17503_5_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram951_right.bind (run row17503Orientation.signs 8 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8a38772969783918387a192a1a251a94193a891a851a851a487a39183a381a941))).map Grid.toRows)
private def box17503_5_gram953_run0 : Option (Grid 11) := box17503_5_gram953_run0Rows.map Grid.ofRows
private theorem box17503_5_gram953_run0_eq : (box17503_5_gram951_right.bind (run row17503Orientation.signs 8 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8a38772969783918387a192a1a251a94193a891a851a851a487a39183a381a941)) = box17503_5_gram953_run0 := by decide +kernel

private def box17503_5_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram953_run0.bind (run row17503Orientation.signs 8 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8a38772969783918387a192a1a251a941))).map Grid.toRows)
private def box17503_5_gram953_run8 : Option (Grid 11) := box17503_5_gram953_run8Rows.map Grid.ofRows
private theorem box17503_5_gram953_run8_eq : (box17503_5_gram953_run0.bind (run row17503Orientation.signs 8 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8a38772969783918387a192a1a251a941)) = box17503_5_gram953_run8 := by decide +kernel

private def box17503_5_gram953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram953_run8.bind (run row17503Orientation.signs 8 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8))).map Grid.toRows)
private def box17503_5_gram953_run16 : Option (Grid 11) := box17503_5_gram953_run16Rows.map Grid.ofRows
private theorem box17503_5_gram953_run16_eq : (box17503_5_gram953_run8.bind (run row17503Orientation.signs 8 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8)) = box17503_5_gram953_run16 := by decide +kernel

private def box17503_5_gram953_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram953_run16.bind (run row17503Orientation.signs 8 0x906292312130321090a860a8a697219772969276a983a083a371))).map Grid.toRows)
private def box17503_5_gram953_run24 : Option (Grid 11) := box17503_5_gram953_run24Rows.map Grid.ofRows
private theorem box17503_5_gram953_run24_eq : (box17503_5_gram953_run16.bind (run row17503Orientation.signs 8 0x906292312130321090a860a8a697219772969276a983a083a371)) = box17503_5_gram953_run24 := by decide +kernel

private def box17503_5_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram953_run24.bind (run row17503Orientation.signs 5 0x906292312130321090a8))).map Grid.toRows)
private def box17503_5_gram953_run32 : Option (Grid 11) := box17503_5_gram953_run32Rows.map Grid.ofRows
private theorem box17503_5_gram953_run32_eq : (box17503_5_gram953_run24.bind (run row17503Orientation.signs 5 0x906292312130321090a8)) = box17503_5_gram953_run32 := by decide +kernel

private theorem box17503_5_gram953_run : box17503_5_gram951_right.bind (run row17503Orientation.signs 37 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8a38772969783918387a192a1a251a94193a891a851a851a487a39183a381a941) = box17503_5_gram953_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8a38772969783918387a192a1a251a94193a891a851a851a487a39183a381a941 box17503_5_gram953_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8a38772969783918387a192a1a251a941 box17503_5_gram953_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8 box17503_5_gram953_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x906292312130321090a860a8a697219772969276a983a083a371 box17503_5_gram953_run24_eq (box17503_5_gram953_run32_eq))))

def box17503_5_gram953 : Tree 11 := .close 37 0x906292312130321090a860a8a697219772969276a983a083a37192717251a94197a875a893a891a871a8a38772969783918387a192a1a251a94193a891a851a851a487a39183a381a941
private theorem box17503_5_gram953_checked : box17503_5_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram951_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram953_run (by decide +kernel)

def box17503_5_gram951 : Tree 11 := .split 11 0x93a8a9419183745154a893a851a8a387a2859381a941 1 10 (107421595418691) box17503_5_gram952 box17503_5_gram953
private theorem box17503_5_gram951_checked : box17503_5_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram950_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram951_run box17503_5_gram951_left_eq box17503_5_gram951_right_eq box17503_5_gram952_checked box17503_5_gram953_checked

private def box17503_5_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram950_right.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8a387a187708387a1a981a94187a39183745154a893a8a387918484a1a381a941))).map Grid.toRows)
private def box17503_5_gram954_run0 : Option (Grid 11) := box17503_5_gram954_run0Rows.map Grid.ofRows
private theorem box17503_5_gram954_run0_eq : (box17503_5_gram950_right.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8a387a187708387a1a981a94187a39183745154a893a8a387918484a1a381a941)) = box17503_5_gram954_run0 := by decide +kernel

private def box17503_5_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram954_run0.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8a387a187708387a1a981a94187a39183))).map Grid.toRows)
private def box17503_5_gram954_run8 : Option (Grid 11) := box17503_5_gram954_run8Rows.map Grid.ofRows
private theorem box17503_5_gram954_run8_eq : (box17503_5_gram954_run0.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8a387a187708387a1a981a94187a39183)) = box17503_5_gram954_run8 := by decide +kernel

private def box17503_5_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram954_run8.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8))).map Grid.toRows)
private def box17503_5_gram954_run16 : Option (Grid 11) := box17503_5_gram954_run16Rows.map Grid.ofRows
private theorem box17503_5_gram954_run16_eq : (box17503_5_gram954_run8.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8)) = box17503_5_gram954_run16 := by decide +kernel

private def box17503_5_gram954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram954_run16.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1))).map Grid.toRows)
private def box17503_5_gram954_run24 : Option (Grid 11) := box17503_5_gram954_run24Rows.map Grid.ofRows
private theorem box17503_5_gram954_run24_eq : (box17503_5_gram954_run16.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1)) = box17503_5_gram954_run24 := by decide +kernel

private def box17503_5_gram954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram954_run24.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a087))).map Grid.toRows)
private def box17503_5_gram954_run32 : Option (Grid 11) := box17503_5_gram954_run32Rows.map Grid.ofRows
private theorem box17503_5_gram954_run32_eq : (box17503_5_gram954_run24.bind (run row17503Orientation.signs 8 0x621061a960a990a860a86198a6972197a087)) = box17503_5_gram954_run32 := by decide +kernel

private def box17503_5_gram954_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram954_run32.bind (run row17503Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17503_5_gram954_run40 : Option (Grid 11) := box17503_5_gram954_run40Rows.map Grid.ofRows
private theorem box17503_5_gram954_run40_eq : (box17503_5_gram954_run32.bind (run row17503Orientation.signs 1 0x6210)) = box17503_5_gram954_run40 := by decide +kernel

private theorem box17503_5_gram954_run : box17503_5_gram950_right.bind (run row17503Orientation.signs 41 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8a387a187708387a1a981a94187a39183745154a893a8a387918484a1a381a941) = box17503_5_gram954_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8a387a187708387a1a981a94187a39183745154a893a8a387918484a1a381a941 box17503_5_gram954_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8a387a187708387a1a981a94187a39183 box17503_5_gram954_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8 box17503_5_gram954_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1 box17503_5_gram954_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x621061a960a990a860a86198a6972197a087 box17503_5_gram954_run32_eq (box17503_5_gram954_run40_eq)))))

def box17503_5_gram954 : Tree 11 := .close 41 0x621061a960a990a860a86198a6972197a08772969276907697a491a4a983607374a1a371a94192317031723093a891a871a8a387a187708387a1a981a94187a39183745154a893a8a387918484a1a381a941
private theorem box17503_5_gram954_checked : box17503_5_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram950_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram954_run (by decide +kernel)

def box17503_5_gram950 : Tree 11 := .split 13 0x918374819381918393819041918487a3918384a1a38184318031 8 10 (-5278362381398) box17503_5_gram951 box17503_5_gram954
private theorem box17503_5_gram950_checked : box17503_5_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram948_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram950_run box17503_5_gram950_left_eq box17503_5_gram950_right_eq box17503_5_gram951_checked box17503_5_gram954_checked

def box17503_5_gram948 : Tree 11 := .split 5 0xa38784a587a354a151a8 1 8 (172069478299726) box17503_5_gram949 box17503_5_gram950
private theorem box17503_5_gram948_checked : box17503_5_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram934_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram948_run box17503_5_gram948_left_eq box17503_5_gram948_right_eq box17503_5_gram949_checked box17503_5_gram950_checked

def box17503_5_gram934 : Tree 11 := .split 0 0x0 8 10 (-18046266511060) box17503_5_gram935 box17503_5_gram948
theorem box17503_5_gram934_checked : box17503_5_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram933_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram934_run box17503_5_gram934_left_eq box17503_5_gram934_right_eq box17503_5_gram935_checked box17503_5_gram948_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
