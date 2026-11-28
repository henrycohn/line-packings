module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram1233_run : box17503_15_gram1232_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1232_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1232_left

private def box17503_15_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1232_left 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1233_left : Option (Grid 11) := box17503_15_gram1233_leftRows.map Grid.ofRows
private theorem box17503_15_gram1233_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1232_left 0 0 8 10 (-115145091884018) false = box17503_15_gram1233_left := by decide +kernel

private def box17503_15_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1232_left 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1233_right : Option (Grid 11) := box17503_15_gram1233_rightRows.map Grid.ofRows
private theorem box17503_15_gram1233_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1232_left 0 0 8 10 (-115145091884018) true = box17503_15_gram1233_right := by decide +kernel

private def box17503_15_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1233_left.bind (run row17503Orientation.signs 3 0xa941903191a8))).map Grid.toRows)
private def box17503_15_gram1234_run0 : Option (Grid 11) := box17503_15_gram1234_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1234_run0_eq : (box17503_15_gram1233_left.bind (run row17503Orientation.signs 3 0xa941903191a8)) = box17503_15_gram1234_run0 := by decide +kernel

private theorem box17503_15_gram1234_run : box17503_15_gram1233_left.bind (run row17503Orientation.signs 3 0xa941903191a8) = box17503_15_gram1234_run0 :=
  box17503_15_gram1234_run0_eq

private def box17503_15_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1234_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1234_left : Option (Grid 11) := box17503_15_gram1234_leftRows.map Grid.ofRows
private theorem box17503_15_gram1234_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1234_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1234_left := by decide +kernel

private def box17503_15_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1234_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1234_right : Option (Grid 11) := box17503_15_gram1234_rightRows.map Grid.ofRows
private theorem box17503_15_gram1234_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1234_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1234_right := by decide +kernel

private def box17503_15_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1234_left.bind (run row17503Orientation.signs 5 0x90a1a031a381a0818031))).map Grid.toRows)
private def box17503_15_gram1235_run0 : Option (Grid 11) := box17503_15_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1235_run0_eq : (box17503_15_gram1234_left.bind (run row17503Orientation.signs 5 0x90a1a031a381a0818031)) = box17503_15_gram1235_run0 := by decide +kernel

private theorem box17503_15_gram1235_run : box17503_15_gram1234_left.bind (run row17503Orientation.signs 5 0x90a1a031a381a0818031) = box17503_15_gram1235_run0 :=
  box17503_15_gram1235_run0_eq

private def box17503_15_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1235_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1235_left : Option (Grid 11) := box17503_15_gram1235_leftRows.map Grid.ofRows
private theorem box17503_15_gram1235_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1235_run0 0 0 1 10 (109005771662428) false = box17503_15_gram1235_left := by decide +kernel

private def box17503_15_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1235_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1235_right : Option (Grid 11) := box17503_15_gram1235_rightRows.map Grid.ofRows
private theorem box17503_15_gram1235_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1235_run0 0 0 1 10 (109005771662428) true = box17503_15_gram1235_right := by decide +kernel

private def box17503_15_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1235_left.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a07183954387a154a174814381a251215053a851a850a8908487a384a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1236_run0 : Option (Grid 11) := box17503_15_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1236_run0_eq : (box17503_15_gram1235_left.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a07183954387a154a174814381a251215053a851a850a8908487a384a140a1a381a081a941)) = box17503_15_gram1236_run0 := by decide +kernel

private def box17503_15_gram1236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1236_run0.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a07183954387a154a174814381a251215053a851a8))).map Grid.toRows)
private def box17503_15_gram1236_run8 : Option (Grid 11) := box17503_15_gram1236_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1236_run8_eq : (box17503_15_gram1236_run0.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a07183954387a154a174814381a251215053a851a8)) = box17503_15_gram1236_run8 := by decide +kernel

private def box17503_15_gram1236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1236_run8.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a071839543))).map Grid.toRows)
private def box17503_15_gram1236_run16 : Option (Grid 11) := box17503_15_gram1236_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1236_run16_eq : (box17503_15_gram1236_run8.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a071839543)) = box17503_15_gram1236_run16 := by decide +kernel

private def box17503_15_gram1236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1236_run16.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a0))).map Grid.toRows)
private def box17503_15_gram1236_run24 : Option (Grid 11) := box17503_15_gram1236_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1236_run24_eq : (box17503_15_gram1236_run16.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a0)) = box17503_15_gram1236_run24 := by decide +kernel

private def box17503_15_gram1236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1236_run24.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a2857183))).map Grid.toRows)
private def box17503_15_gram1236_run32 : Option (Grid 11) := box17503_15_gram1236_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1236_run32_eq : (box17503_15_gram1236_run24.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a2857183)) = box17503_15_gram1236_run32 := by decide +kernel

private def box17503_15_gram1236_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1236_run32.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a1))).map Grid.toRows)
private def box17503_15_gram1236_run40 : Option (Grid 11) := box17503_15_gram1236_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1236_run40_eq : (box17503_15_gram1236_run32.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a1)) = box17503_15_gram1236_run40 := by decide +kernel

private def box17503_15_gram1236_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1236_run40.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276))).map Grid.toRows)
private def box17503_15_gram1236_run48 : Option (Grid 11) := box17503_15_gram1236_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1236_run48_eq : (box17503_15_gram1236_run40.bind (run row17503Orientation.signs 8 0xa921a94091402140a920409892764276)) = box17503_15_gram1236_run48 := by decide +kernel

private theorem box17503_15_gram1236_run : box17503_15_gram1235_left.bind (run row17503Orientation.signs 56 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a07183954387a154a174814381a251215053a851a850a8908487a384a140a1a381a081a941) = box17503_15_gram1236_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a07183954387a154a174814381a251215053a851a850a8908487a384a140a1a381a081a941 box17503_15_gram1236_run0_eq (run_from_eq row17503Orientation.signs 8 40 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a07183954387a154a174814381a251215053a851a8 box17503_15_gram1236_run8_eq (run_from_eq row17503Orientation.signs 8 32 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a071839543 box17503_15_gram1236_run16_eq (run_from_eq row17503Orientation.signs 8 24 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a0 box17503_15_gram1236_run24_eq (run_from_eq row17503Orientation.signs 8 16 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a2857183 box17503_15_gram1236_run32_eq (run_from_eq row17503Orientation.signs 8 8 0xa921a94091402140a920409892764276645390a265926372905297a174a192a1 box17503_15_gram1236_run40_eq (box17503_15_gram1236_run48_eq))))))

def box17503_15_gram1236 : Tree 11 := .close 56 0xa921a94091402140a920409892764276645390a265926372905297a174a192a142a1725121a0321072969276a285718397a187a175a192a1a2517251425182a021a0a285718387a175a182a07183954387a154a174814381a251215053a851a850a8908487a384a140a1a381a081a941
private theorem box17503_15_gram1236_checked : box17503_15_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1235_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1236_run (by decide +kernel)

private def box17503_15_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1235_right.bind (run row17503Orientation.signs 8 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a251725121a0718387a1a25121a087a575a1a251a94191a851a891a451a4718387a1a081))).map Grid.toRows)
private def box17503_15_gram1237_run0 : Option (Grid 11) := box17503_15_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1237_run0_eq : (box17503_15_gram1235_right.bind (run row17503Orientation.signs 8 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a251725121a0718387a1a25121a087a575a1a251a94191a851a891a451a4718387a1a081)) = box17503_15_gram1237_run0 := by decide +kernel

private def box17503_15_gram1237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1237_run0.bind (run row17503Orientation.signs 8 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a251725121a0718387a1a25121a087a575a1a251))).map Grid.toRows)
private def box17503_15_gram1237_run8 : Option (Grid 11) := box17503_15_gram1237_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1237_run8_eq : (box17503_15_gram1237_run0.bind (run row17503Orientation.signs 8 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a251725121a0718387a1a25121a087a575a1a251)) = box17503_15_gram1237_run8 := by decide +kernel

private def box17503_15_gram1237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1237_run8.bind (run row17503Orientation.signs 8 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a2517251))).map Grid.toRows)
private def box17503_15_gram1237_run16 : Option (Grid 11) := box17503_15_gram1237_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1237_run16_eq : (box17503_15_gram1237_run8.bind (run row17503Orientation.signs 8 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a2517251)) = box17503_15_gram1237_run16 := by decide +kernel

private def box17503_15_gram1237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1237_run16.bind (run row17503Orientation.signs 8 0x312032a821977296927682a5976297a192a1a271a251725121a07296))).map Grid.toRows)
private def box17503_15_gram1237_run24 : Option (Grid 11) := box17503_15_gram1237_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1237_run24_eq : (box17503_15_gram1237_run16.bind (run row17503Orientation.signs 8 0x312032a821977296927682a5976297a192a1a271a251725121a07296)) = box17503_15_gram1237_run24 := by decide +kernel

private def box17503_15_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1237_run24.bind (run row17503Orientation.signs 6 0x312032a821977296927682a5))).map Grid.toRows)
private def box17503_15_gram1237_run32 : Option (Grid 11) := box17503_15_gram1237_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1237_run32_eq : (box17503_15_gram1237_run24.bind (run row17503Orientation.signs 6 0x312032a821977296927682a5)) = box17503_15_gram1237_run32 := by decide +kernel

private theorem box17503_15_gram1237_run : box17503_15_gram1235_right.bind (run row17503Orientation.signs 38 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a251725121a0718387a1a25121a087a575a1a251a94191a851a891a451a4718387a1a081) = box17503_15_gram1237_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a251725121a0718387a1a25121a087a575a1a251a94191a851a891a451a4718387a1a081 box17503_15_gram1237_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a251725121a0718387a1a25121a087a575a1a251 box17503_15_gram1237_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a2517251 box17503_15_gram1237_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a821977296927682a5976297a192a1a271a251725121a07296 box17503_15_gram1237_run24_eq (box17503_15_gram1237_run32_eq))))

def box17503_15_gram1237 : Tree 11 := .close 38 0x312032a821977296927682a5976297a192a1a271a251725121a072969276718397a187a175a192a1a251725121a0718387a1a25121a087a575a1a251a94191a851a891a451a4718387a1a081
private theorem box17503_15_gram1237_checked : box17503_15_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1235_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1237_run (by decide +kernel)

def box17503_15_gram1235 : Tree 11 := .split 5 0x90a1a031a381a0818031 1 10 (109005771662428) box17503_15_gram1236 box17503_15_gram1237
private theorem box17503_15_gram1235_checked : box17503_15_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1234_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1235_run box17503_15_gram1235_left_eq box17503_15_gram1235_right_eq box17503_15_gram1236_checked box17503_15_gram1237_checked

private def box17503_15_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1234_right.bind (run row17503Orientation.signs 8 0x5198954354a193814381904153a891a851a887a184a140a1a381a08184318031))).map Grid.toRows)
private def box17503_15_gram1238_run0 : Option (Grid 11) := box17503_15_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1238_run0_eq : (box17503_15_gram1234_right.bind (run row17503Orientation.signs 8 0x5198954354a193814381904153a891a851a887a184a140a1a381a08184318031)) = box17503_15_gram1238_run0 := by decide +kernel

private def box17503_15_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1238_run0.bind (run row17503Orientation.signs 8 0x5198954354a193814381904153a891a8))).map Grid.toRows)
private def box17503_15_gram1238_run8 : Option (Grid 11) := box17503_15_gram1238_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1238_run8_eq : (box17503_15_gram1238_run0.bind (run row17503Orientation.signs 8 0x5198954354a193814381904153a891a8)) = box17503_15_gram1238_run8 := by decide +kernel

private theorem box17503_15_gram1238_run : box17503_15_gram1234_right.bind (run row17503Orientation.signs 16 0x5198954354a193814381904153a891a851a887a184a140a1a381a08184318031) = box17503_15_gram1238_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x5198954354a193814381904153a891a851a887a184a140a1a381a08184318031 box17503_15_gram1238_run0_eq (box17503_15_gram1238_run8_eq)

private def box17503_15_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1238_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1238_left : Option (Grid 11) := box17503_15_gram1238_leftRows.map Grid.ofRows
private theorem box17503_15_gram1238_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1238_run8 0 0 1 10 (109005771662428) false = box17503_15_gram1238_left := by decide +kernel

private def box17503_15_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1238_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1238_right : Option (Grid 11) := box17503_15_gram1238_rightRows.map Grid.ofRows
private theorem box17503_15_gram1238_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1238_run8 0 0 1 10 (109005771662428) true = box17503_15_gram1238_right := by decide +kernel

private def box17503_15_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1238_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a251a0414031438151a85198954384a154a1))).map Grid.toRows)
private def box17503_15_gram1239_run0 : Option (Grid 11) := box17503_15_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1239_run0_eq : (box17503_15_gram1238_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a251a0414031438151a85198954384a154a1)) = box17503_15_gram1239_run0 := by decide +kernel

private def box17503_15_gram1239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1239_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0a081a251))).map Grid.toRows)
private def box17503_15_gram1239_run8 : Option (Grid 11) := box17503_15_gram1239_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1239_run8_eq : (box17503_15_gram1239_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0a081a251)) = box17503_15_gram1239_run8 := by decide +kernel

private theorem box17503_15_gram1239_run : box17503_15_gram1238_left.bind (run row17503Orientation.signs 14 0xa25121a0a25121a0a081a251a0414031438151a85198954384a154a1) = box17503_15_gram1239_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a0a081a251a0414031438151a85198954384a154a1 box17503_15_gram1239_run0_eq (box17503_15_gram1239_run8_eq)

private def box17503_15_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1239_run8 0 0 8 10 (-121284412105608) false).map Grid.toRows)
private def box17503_15_gram1239_left : Option (Grid 11) := box17503_15_gram1239_leftRows.map Grid.ofRows
private theorem box17503_15_gram1239_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1239_run8 0 0 8 10 (-121284412105608) false = box17503_15_gram1239_left := by decide +kernel

private def box17503_15_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1239_run8 0 0 8 10 (-121284412105608) true).map Grid.toRows)
private def box17503_15_gram1239_right : Option (Grid 11) := box17503_15_gram1239_rightRows.map Grid.ofRows
private theorem box17503_15_gram1239_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1239_run8 0 0 8 10 (-121284412105608) true = box17503_15_gram1239_right := by decide +kernel

private def box17503_15_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1239_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130321097a175a193813251a94121a053a891a851a8718387a1a381a081))).map Grid.toRows)
private def box17503_15_gram1240_run0 : Option (Grid 11) := box17503_15_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1240_run0_eq : (box17503_15_gram1239_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130321097a175a193813251a94121a053a891a851a8718387a1a381a081)) = box17503_15_gram1240_run0 := by decide +kernel

private def box17503_15_gram1240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1240_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130321097a175a193813251a941))).map Grid.toRows)
private def box17503_15_gram1240_run8 : Option (Grid 11) := box17503_15_gram1240_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1240_run8_eq : (box17503_15_gram1240_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512130321097a175a193813251a941)) = box17503_15_gram1240_run8 := by decide +kernel

private def box17503_15_gram1240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1240_run8.bind (run row17503Orientation.signs 5 0x321032a921a99276a251))).map Grid.toRows)
private def box17503_15_gram1240_run16 : Option (Grid 11) := box17503_15_gram1240_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1240_run16_eq : (box17503_15_gram1240_run8.bind (run row17503Orientation.signs 5 0x321032a921a99276a251)) = box17503_15_gram1240_run16 := by decide +kernel

private theorem box17503_15_gram1240_run : box17503_15_gram1239_left.bind (run row17503Orientation.signs 21 0x321032a921a99276a25172512130321097a175a193813251a94121a053a891a851a8718387a1a381a081) = box17503_15_gram1240_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a99276a25172512130321097a175a193813251a94121a053a891a851a8718387a1a381a081 box17503_15_gram1240_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a99276a25172512130321097a175a193813251a941 box17503_15_gram1240_run8_eq (box17503_15_gram1240_run16_eq))

def box17503_15_gram1240 : Tree 11 := .close 21 0x321032a921a99276a25172512130321097a175a193813251a94121a053a891a851a8718387a1a381a081
private theorem box17503_15_gram1240_checked : box17503_15_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1239_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1240_run (by decide +kernel)

private def box17503_15_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1239_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a187a192a142a1a2517251425121303210718387a175a13251a94121a053a851a882a587a3718384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1241_run0 : Option (Grid 11) := box17503_15_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1241_run0_eq : (box17503_15_gram1239_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a187a192a142a1a2517251425121303210718387a175a13251a94121a053a851a882a587a3718384a1a381a081a25121a0)) = box17503_15_gram1241_run0 := by decide +kernel

private def box17503_15_gram1241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1241_run0.bind (run row17503Orientation.signs 8 0x429882a77296927697a187a192a142a1a2517251425121303210718387a175a13251a94121a053a851a8))).map Grid.toRows)
private def box17503_15_gram1241_run8 : Option (Grid 11) := box17503_15_gram1241_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1241_run8_eq : (box17503_15_gram1241_run0.bind (run row17503Orientation.signs 8 0x429882a77296927697a187a192a142a1a2517251425121303210718387a175a13251a94121a053a851a8)) = box17503_15_gram1241_run8 := by decide +kernel

private def box17503_15_gram1241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1241_run8.bind (run row17503Orientation.signs 8 0x429882a77296927697a187a192a142a1a2517251425121303210))).map Grid.toRows)
private def box17503_15_gram1241_run16 : Option (Grid 11) := box17503_15_gram1241_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1241_run16_eq : (box17503_15_gram1241_run8.bind (run row17503Orientation.signs 8 0x429882a77296927697a187a192a142a1a2517251425121303210)) = box17503_15_gram1241_run16 := by decide +kernel

private def box17503_15_gram1241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1241_run16.bind (run row17503Orientation.signs 5 0x429882a77296927697a1))).map Grid.toRows)
private def box17503_15_gram1241_run24 : Option (Grid 11) := box17503_15_gram1241_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1241_run24_eq : (box17503_15_gram1241_run16.bind (run row17503Orientation.signs 5 0x429882a77296927697a1)) = box17503_15_gram1241_run24 := by decide +kernel

private theorem box17503_15_gram1241_run : box17503_15_gram1239_right.bind (run row17503Orientation.signs 29 0x429882a77296927697a187a192a142a1a2517251425121303210718387a175a13251a94121a053a851a882a587a3718384a1a381a081a25121a0) = box17503_15_gram1241_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x429882a77296927697a187a192a142a1a2517251425121303210718387a175a13251a94121a053a851a882a587a3718384a1a381a081a25121a0 box17503_15_gram1241_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x429882a77296927697a187a192a142a1a2517251425121303210718387a175a13251a94121a053a851a8 box17503_15_gram1241_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a77296927697a187a192a142a1a2517251425121303210 box17503_15_gram1241_run16_eq (box17503_15_gram1241_run24_eq)))

def box17503_15_gram1241 : Tree 11 := .close 29 0x429882a77296927697a187a192a142a1a2517251425121303210718387a175a13251a94121a053a851a882a587a3718384a1a381a081a25121a0
private theorem box17503_15_gram1241_checked : box17503_15_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1239_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1241_run (by decide +kernel)

def box17503_15_gram1239 : Tree 11 := .split 14 0xa25121a0a25121a0a081a251a0414031438151a85198954384a154a1 8 10 (-121284412105608) box17503_15_gram1240 box17503_15_gram1241
private theorem box17503_15_gram1239_checked : box17503_15_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1238_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1239_run box17503_15_gram1239_left_eq box17503_15_gram1239_right_eq box17503_15_gram1240_checked box17503_15_gram1241_checked

private def box17503_15_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1238_right.bind (run row17503Orientation.signs 8 0x75a154a151986194a041403164a995a843819081a94191a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram1242_run0 : Option (Grid 11) := box17503_15_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1242_run0_eq : (box17503_15_gram1238_right.bind (run row17503Orientation.signs 8 0x75a154a151986194a041403164a995a843819081a94191a891a4718387a184a1a081)) = box17503_15_gram1242_run0 := by decide +kernel

private def box17503_15_gram1242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1242_run0.bind (run row17503Orientation.signs 8 0x75a154a151986194a041403164a995a84381))).map Grid.toRows)
private def box17503_15_gram1242_run8 : Option (Grid 11) := box17503_15_gram1242_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1242_run8_eq : (box17503_15_gram1242_run0.bind (run row17503Orientation.signs 8 0x75a154a151986194a041403164a995a84381)) = box17503_15_gram1242_run8 := by decide +kernel

private def box17503_15_gram1242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1242_run8.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_15_gram1242_run16 : Option (Grid 11) := box17503_15_gram1242_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1242_run16_eq : (box17503_15_gram1242_run8.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_15_gram1242_run16 := by decide +kernel

private theorem box17503_15_gram1242_run : box17503_15_gram1238_right.bind (run row17503Orientation.signs 17 0x75a154a151986194a041403164a995a843819081a94191a891a4718387a184a1a081) = box17503_15_gram1242_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x75a154a151986194a041403164a995a843819081a94191a891a4718387a184a1a081 box17503_15_gram1242_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x75a154a151986194a041403164a995a84381 box17503_15_gram1242_run8_eq (box17503_15_gram1242_run16_eq))

private def box17503_15_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1242_run16 0 0 8 10 (-121284412105608) false).map Grid.toRows)
private def box17503_15_gram1242_left : Option (Grid 11) := box17503_15_gram1242_leftRows.map Grid.ofRows
private theorem box17503_15_gram1242_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1242_run16 0 0 8 10 (-121284412105608) false = box17503_15_gram1242_left := by decide +kernel

private def box17503_15_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1242_run16 0 0 8 10 (-121284412105608) true).map Grid.toRows)
private def box17503_15_gram1242_right : Option (Grid 11) := box17503_15_gram1242_rightRows.map Grid.ofRows
private theorem box17503_15_gram1242_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1242_run16 0 0 8 10 (-121284412105608) true = box17503_15_gram1242_right := by decide +kernel

private def box17503_15_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1242_left.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351a251a94195a853a891a861a851a850a886a7718387a184a170a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1243_run0 : Option (Grid 11) := box17503_15_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1243_run0_eq : (box17503_15_gram1242_left.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351a251a94195a853a891a861a851a850a886a7718387a184a170a140a1a381a081)) = box17503_15_gram1243_run0 := by decide +kernel

private def box17503_15_gram1243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1243_run0.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351a251a94195a853a891a861a851a850a8))).map Grid.toRows)
private def box17503_15_gram1243_run8 : Option (Grid 11) := box17503_15_gram1243_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1243_run8_eq : (box17503_15_gram1243_run0.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351a251a94195a853a891a861a851a850a8)) = box17503_15_gram1243_run8 := by decide +kernel

private def box17503_15_gram1243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1243_run8.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351))).map Grid.toRows)
private def box17503_15_gram1243_run16 : Option (Grid 11) := box17503_15_gram1243_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1243_run16_eq : (box17503_15_gram1243_run8.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351)) = box17503_15_gram1243_run16 := by decide +kernel

private def box17503_15_gram1243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1243_run16.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a06480))).map Grid.toRows)
private def box17503_15_gram1243_run24 : Option (Grid 11) := box17503_15_gram1243_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1243_run24_eq : (box17503_15_gram1243_run16.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a06480)) = box17503_15_gram1243_run24 := by decide +kernel

private def box17503_15_gram1243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1243_run24.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a1))).map Grid.toRows)
private def box17503_15_gram1243_run32 : Option (Grid 11) := box17503_15_gram1243_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1243_run32_eq : (box17503_15_gram1243_run24.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a1)) = box17503_15_gram1243_run32 := by decide +kernel

private def box17503_15_gram1243_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1243_run32.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a671657172514031))).map Grid.toRows)
private def box17503_15_gram1243_run40 : Option (Grid 11) := box17503_15_gram1243_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1243_run40_eq : (box17503_15_gram1243_run32.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a92176907661946052a671657172514031)) = box17503_15_gram1243_run40 := by decide +kernel

private def box17503_15_gram1243_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1243_run40.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a9))).map Grid.toRows)
private def box17503_15_gram1243_run48 : Option (Grid 11) := box17503_15_gram1243_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1243_run48_eq : (box17503_15_gram1243_run40.bind (run row17503Orientation.signs 8 0x6180864086306430613063206310321060a9)) = box17503_15_gram1243_run48 := by decide +kernel

private def box17503_15_gram1243_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1243_run48.bind (run row17503Orientation.signs 1 0x6180))).map Grid.toRows)
private def box17503_15_gram1243_run56 : Option (Grid 11) := box17503_15_gram1243_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1243_run56_eq : (box17503_15_gram1243_run48.bind (run row17503Orientation.signs 1 0x6180)) = box17503_15_gram1243_run56 := by decide +kernel

private theorem box17503_15_gram1243_run : box17503_15_gram1242_left.bind (run row17503Orientation.signs 57 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351a251a94195a853a891a861a851a850a886a7718387a184a170a140a1a381a081) = box17503_15_gram1243_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351a251a94195a853a891a861a851a850a886a7718387a184a170a140a1a381a081 box17503_15_gram1243_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351a251a94195a853a891a861a851a850a8 box17503_15_gram1243_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351 box17503_15_gram1243_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a06480 box17503_15_gram1243_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a1 box17503_15_gram1243_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x6180864086306430613063206310321060a92176907661946052a671657172514031 box17503_15_gram1243_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x6180864086306430613063206310321060a9 box17503_15_gram1243_run48_eq (box17503_15_gram1243_run56_eq)))))))

def box17503_15_gram1243 : Tree 11 := .close 57 0x6180864086306430613063206310321060a92176907661946052a67165717251403121a064806120a69761945043605275a154a165714351a251a041403121a0648051985043605297a175a154a165714351a251a94195a853a891a861a851a850a886a7718387a184a170a140a1a381a081
private theorem box17503_15_gram1243_checked : box17503_15_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1242_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1243_run (by decide +kernel)

private def box17503_15_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1242_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5504375a140a193814381a081a251a03121a061a953a851a886a784a1a381a251))).map Grid.toRows)
private def box17503_15_gram1244_run0 : Option (Grid 11) := box17503_15_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1244_run0_eq : (box17503_15_gram1242_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5504375a140a193814381a081a251a03121a061a953a851a886a784a1a381a251)) = box17503_15_gram1244_run0 := by decide +kernel

private def box17503_15_gram1244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1244_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5504375a140a193814381a081a251a031))).map Grid.toRows)
private def box17503_15_gram1244_run8 : Option (Grid 11) := box17503_15_gram1244_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1244_run8_eq : (box17503_15_gram1244_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5504375a140a193814381a081a251a031)) = box17503_15_gram1244_run8 := by decide +kernel

private def box17503_15_gram1244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1244_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5))).map Grid.toRows)
private def box17503_15_gram1244_run16 : Option (Grid 11) := box17503_15_gram1244_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1244_run16_eq : (box17503_15_gram1244_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5)) = box17503_15_gram1244_run16 := by decide +kernel

private def box17503_15_gram1244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1244_run16.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a1a251725164802130))).map Grid.toRows)
private def box17503_15_gram1244_run24 : Option (Grid 11) := box17503_15_gram1244_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1244_run24_eq : (box17503_15_gram1244_run16.bind (run row17503Orientation.signs 8 0x321032a9927621766194615297a1a251725164802130)) = box17503_15_gram1244_run24 := by decide +kernel

private def box17503_15_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1244_run24.bind (run row17503Orientation.signs 3 0x321032a99276))).map Grid.toRows)
private def box17503_15_gram1244_run32 : Option (Grid 11) := box17503_15_gram1244_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1244_run32_eq : (box17503_15_gram1244_run24.bind (run row17503Orientation.signs 3 0x321032a99276)) = box17503_15_gram1244_run32 := by decide +kernel

private theorem box17503_15_gram1244_run : box17503_15_gram1242_right.bind (run row17503Orientation.signs 35 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5504375a140a193814381a081a251a03121a061a953a851a886a784a1a381a251) = box17503_15_gram1244_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5504375a140a193814381a081a251a03121a061a953a851a886a784a1a381a251 box17503_15_gram1244_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5504375a140a193814381a081a251a031 box17503_15_gram1244_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5 box17503_15_gram1244_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a9927621766194615297a1a251725164802130 box17503_15_gram1244_run24_eq (box17503_15_gram1244_run32_eq))))

def box17503_15_gram1244 : Tree 11 := .close 35 0x321032a9927621766194615297a1a25172516480213032107183605265713251403121a087a5504375a140a193814381a081a251a03121a061a953a851a886a784a1a381a251
private theorem box17503_15_gram1244_checked : box17503_15_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1242_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1244_run (by decide +kernel)

def box17503_15_gram1242 : Tree 11 := .split 17 0x75a154a151986194a041403164a995a843819081a94191a891a4718387a184a1a081 8 10 (-121284412105608) box17503_15_gram1243 box17503_15_gram1244
private theorem box17503_15_gram1242_checked : box17503_15_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1238_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1242_run box17503_15_gram1242_left_eq box17503_15_gram1242_right_eq box17503_15_gram1243_checked box17503_15_gram1244_checked

def box17503_15_gram1238 : Tree 11 := .split 16 0x5198954354a193814381904153a891a851a887a184a140a1a381a08184318031 1 10 (109005771662428) box17503_15_gram1239 box17503_15_gram1242
private theorem box17503_15_gram1238_checked : box17503_15_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1234_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1238_run box17503_15_gram1238_left_eq box17503_15_gram1238_right_eq box17503_15_gram1239_checked box17503_15_gram1242_checked

def box17503_15_gram1234 : Tree 11 := .split 3 0xa941903191a8 1 8 (165292165390749) box17503_15_gram1235 box17503_15_gram1238
private theorem box17503_15_gram1234_checked : box17503_15_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1233_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1234_run box17503_15_gram1234_left_eq box17503_15_gram1234_right_eq box17503_15_gram1235_checked box17503_15_gram1238_checked

private def box17503_15_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1233_right.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381))).map Grid.toRows)
private def box17503_15_gram1245_run0 : Option (Grid 11) := box17503_15_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1245_run0_eq : (box17503_15_gram1233_right.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381)) = box17503_15_gram1245_run0 := by decide +kernel

private theorem box17503_15_gram1245_run : box17503_15_gram1233_right.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381) = box17503_15_gram1245_run0 :=
  box17503_15_gram1245_run0_eq

private def box17503_15_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1245_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1245_left : Option (Grid 11) := box17503_15_gram1245_leftRows.map Grid.ofRows
private theorem box17503_15_gram1245_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1245_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1245_left := by decide +kernel

private def box17503_15_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1245_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1245_right : Option (Grid 11) := box17503_15_gram1245_rightRows.map Grid.ofRows
private theorem box17503_15_gram1245_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1245_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1245_right := by decide +kernel

private def box17503_15_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1245_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a04381a25153a851a884a190a1a0818031))).map Grid.toRows)
private def box17503_15_gram1246_run0 : Option (Grid 11) := box17503_15_gram1246_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1246_run0_eq : (box17503_15_gram1245_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a04381a25153a851a884a190a1a0818031)) = box17503_15_gram1246_run0 := by decide +kernel

private def box17503_15_gram1246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1246_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1246_run8 : Option (Grid 11) := box17503_15_gram1246_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1246_run8_eq : (box17503_15_gram1246_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram1246_run8 := by decide +kernel

private theorem box17503_15_gram1246_run : box17503_15_gram1245_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a04381a25153a851a884a190a1a0818031) = box17503_15_gram1246_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a04381a25153a851a884a190a1a0818031 box17503_15_gram1246_run0_eq (box17503_15_gram1246_run8_eq)

private def box17503_15_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1246_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1246_left : Option (Grid 11) := box17503_15_gram1246_leftRows.map Grid.ofRows
private theorem box17503_15_gram1246_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1246_run8 0 0 1 10 (109005771662428) false = box17503_15_gram1246_left := by decide +kernel

private def box17503_15_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1246_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1246_right : Option (Grid 11) := box17503_15_gram1246_rightRows.map Grid.ofRows
private theorem box17503_15_gram1246_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1246_run8 0 0 1 10 (109005771662428) true = box17503_15_gram1246_right := by decide +kernel

private def box17503_15_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1246_left.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a182a021a0a9809184908484a172a140a1a08121a0))).map Grid.toRows)
private def box17503_15_gram1247_run0 : Option (Grid 11) := box17503_15_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1247_run0_eq : (box17503_15_gram1246_left.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a182a021a0a9809184908484a172a140a1a08121a0)) = box17503_15_gram1247_run0 := by decide +kernel

private def box17503_15_gram1247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1247_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a182a021a0))).map Grid.toRows)
private def box17503_15_gram1247_run8 : Option (Grid 11) := box17503_15_gram1247_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1247_run8_eq : (box17503_15_gram1247_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a182a021a0)) = box17503_15_gram1247_run8 := by decide +kernel

private def box17503_15_gram1247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1247_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_15_gram1247_run16 : Option (Grid 11) := box17503_15_gram1247_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1247_run16_eq : (box17503_15_gram1247_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_15_gram1247_run16 := by decide +kernel

private theorem box17503_15_gram1247_run : box17503_15_gram1246_left.bind (run row17503Orientation.signs 17 0x21a772969276a285976297a192a182a021a0a9809184908484a172a140a1a08121a0) = box17503_15_gram1247_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a772969276a285976297a192a182a021a0a9809184908484a172a140a1a08121a0 box17503_15_gram1247_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a285976297a192a182a021a0 box17503_15_gram1247_run8_eq (box17503_15_gram1247_run16_eq))

def box17503_15_gram1247 : Tree 11 := .close 17 0x21a772969276a285976297a192a182a021a0a9809184908484a172a140a1a08121a0
private theorem box17503_15_gram1247_checked : box17503_15_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1246_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1247_run (by decide +kernel)

private def box17503_15_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1246_right.bind (run row17503Orientation.signs 8 0x809490a240a1a941a0419180409890a2905292a1a94121a091a850a891849084954384a154a140a1a081))).map Grid.toRows)
private def box17503_15_gram1248_run0 : Option (Grid 11) := box17503_15_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1248_run0_eq : (box17503_15_gram1246_right.bind (run row17503Orientation.signs 8 0x809490a240a1a941a0419180409890a2905292a1a94121a091a850a891849084954384a154a140a1a081)) = box17503_15_gram1248_run0 := by decide +kernel

private def box17503_15_gram1248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1248_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a941a0419180409890a2905292a1a94121a091a8))).map Grid.toRows)
private def box17503_15_gram1248_run8 : Option (Grid 11) := box17503_15_gram1248_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1248_run8_eq : (box17503_15_gram1248_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a941a0419180409890a2905292a1a94121a091a8)) = box17503_15_gram1248_run8 := by decide +kernel

private def box17503_15_gram1248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1248_run8.bind (run row17503Orientation.signs 5 0x809490a240a1a941a041))).map Grid.toRows)
private def box17503_15_gram1248_run16 : Option (Grid 11) := box17503_15_gram1248_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1248_run16_eq : (box17503_15_gram1248_run8.bind (run row17503Orientation.signs 5 0x809490a240a1a941a041)) = box17503_15_gram1248_run16 := by decide +kernel

private theorem box17503_15_gram1248_run : box17503_15_gram1246_right.bind (run row17503Orientation.signs 21 0x809490a240a1a941a0419180409890a2905292a1a94121a091a850a891849084954384a154a140a1a081) = box17503_15_gram1248_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a240a1a941a0419180409890a2905292a1a94121a091a850a891849084954384a154a140a1a081 box17503_15_gram1248_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a240a1a941a0419180409890a2905292a1a94121a091a8 box17503_15_gram1248_run8_eq (box17503_15_gram1248_run16_eq))

def box17503_15_gram1248 : Tree 11 := .close 21 0x809490a240a1a941a0419180409890a2905292a1a94121a091a850a891849084954384a154a140a1a081
private theorem box17503_15_gram1248_checked : box17503_15_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1246_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1248_run (by decide +kernel)

def box17503_15_gram1246 : Tree 11 := .split 12 0xa28582a0a28582a04381a25153a851a884a190a1a0818031 1 10 (109005771662428) box17503_15_gram1247 box17503_15_gram1248
private theorem box17503_15_gram1246_checked : box17503_15_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1245_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1246_run box17503_15_gram1246_left_eq box17503_15_gram1246_right_eq box17503_15_gram1247_checked box17503_15_gram1248_checked

private def box17503_15_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1245_right.bind (run row17503Orientation.signs 5 0xa03175a851a8a3818031))).map Grid.toRows)
private def box17503_15_gram1249_run0 : Option (Grid 11) := box17503_15_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1249_run0_eq : (box17503_15_gram1245_right.bind (run row17503Orientation.signs 5 0xa03175a851a8a3818031)) = box17503_15_gram1249_run0 := by decide +kernel

private theorem box17503_15_gram1249_run : box17503_15_gram1245_right.bind (run row17503Orientation.signs 5 0xa03175a851a8a3818031) = box17503_15_gram1249_run0 :=
  box17503_15_gram1249_run0_eq

private def box17503_15_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1249_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1249_left : Option (Grid 11) := box17503_15_gram1249_leftRows.map Grid.ofRows
private theorem box17503_15_gram1249_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1249_run0 0 0 1 10 (109005771662428) false = box17503_15_gram1249_left := by decide +kernel

private def box17503_15_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1249_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1249_right : Option (Grid 11) := box17503_15_gram1249_rightRows.map Grid.ofRows
private theorem box17503_15_gram1249_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1249_run0 0 0 1 10 (109005771662428) true = box17503_15_gram1249_right := by decide +kernel

private def box17503_15_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1249_left.bind (run row17503Orientation.signs 8 0xa25121a0a251425121a075a17451a25175a851a887a354a1a381a081))).map Grid.toRows)
private def box17503_15_gram1250_run0 : Option (Grid 11) := box17503_15_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1250_run0_eq : (box17503_15_gram1249_left.bind (run row17503Orientation.signs 8 0xa25121a0a251425121a075a17451a25175a851a887a354a1a381a081)) = box17503_15_gram1250_run0 := by decide +kernel

private def box17503_15_gram1250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1250_run0.bind (run row17503Orientation.signs 6 0xa25121a0a251425121a075a1))).map Grid.toRows)
private def box17503_15_gram1250_run8 : Option (Grid 11) := box17503_15_gram1250_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1250_run8_eq : (box17503_15_gram1250_run0.bind (run row17503Orientation.signs 6 0xa25121a0a251425121a075a1)) = box17503_15_gram1250_run8 := by decide +kernel

private theorem box17503_15_gram1250_run : box17503_15_gram1249_left.bind (run row17503Orientation.signs 14 0xa25121a0a251425121a075a17451a25175a851a887a354a1a381a081) = box17503_15_gram1250_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0a251425121a075a17451a25175a851a887a354a1a381a081 box17503_15_gram1250_run0_eq (box17503_15_gram1250_run8_eq)

private def box17503_15_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1250_run8 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram1250_left : Option (Grid 11) := box17503_15_gram1250_leftRows.map Grid.ofRows
private theorem box17503_15_gram1250_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1250_run8 0 0 8 10 (-109005771662428) false = box17503_15_gram1250_left := by decide +kernel

private def box17503_15_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1250_run8 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram1250_right : Option (Grid 11) := box17503_15_gram1250_rightRows.map Grid.ofRows
private theorem box17503_15_gram1250_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1250_run8 0 0 8 10 (-109005771662428) true = box17503_15_gram1250_right := by decide +kernel

private def box17503_15_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1250_left.bind (run row17503Orientation.signs 8 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381a25172513251a94121a053a891a851a89184718387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1251_run0 : Option (Grid 11) := box17503_15_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1251_run0_eq : (box17503_15_gram1250_left.bind (run row17503Orientation.signs 8 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381a25172513251a94121a053a891a851a89184718387a184a1a381a081a25121a0)) = box17503_15_gram1251_run0 := by decide +kernel

private def box17503_15_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1251_run0.bind (run row17503Orientation.signs 8 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381a25172513251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_15_gram1251_run8 : Option (Grid 11) := box17503_15_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1251_run8_eq : (box17503_15_gram1251_run0.bind (run row17503Orientation.signs 8 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381a25172513251a94121a053a891a851a8)) = box17503_15_gram1251_run8 := by decide +kernel

private def box17503_15_gram1251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1251_run8.bind (run row17503Orientation.signs 8 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381))).map Grid.toRows)
private def box17503_15_gram1251_run16 : Option (Grid 11) := box17503_15_gram1251_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1251_run16_eq : (box17503_15_gram1251_run8.bind (run row17503Orientation.signs 8 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381)) = box17503_15_gram1251_run16 := by decide +kernel

private def box17503_15_gram1251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1251_run16.bind (run row17503Orientation.signs 8 0x9762973292a1a251725132512130321021a97296))).map Grid.toRows)
private def box17503_15_gram1251_run24 : Option (Grid 11) := box17503_15_gram1251_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1251_run24_eq : (box17503_15_gram1251_run16.bind (run row17503Orientation.signs 8 0x9762973292a1a251725132512130321021a97296)) = box17503_15_gram1251_run24 := by decide +kernel

private def box17503_15_gram1251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1251_run24.bind (run row17503Orientation.signs 2 0x97629732))).map Grid.toRows)
private def box17503_15_gram1251_run32 : Option (Grid 11) := box17503_15_gram1251_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1251_run32_eq : (box17503_15_gram1251_run24.bind (run row17503Orientation.signs 2 0x97629732)) = box17503_15_gram1251_run32 := by decide +kernel

private theorem box17503_15_gram1251_run : box17503_15_gram1250_left.bind (run row17503Orientation.signs 34 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381a25172513251a94121a053a891a851a89184718387a184a1a381a081a25121a0) = box17503_15_gram1251_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381a25172513251a94121a053a891a851a89184718387a184a1a381a081a25121a0 box17503_15_gram1251_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381a25172513251a94121a053a891a851a8 box17503_15_gram1251_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381 box17503_15_gram1251_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9762973292a1a251725132512130321021a97296 box17503_15_gram1251_run24_eq (box17503_15_gram1251_run32_eq))))

def box17503_15_gram1251 : Tree 11 := .close 34 0x9762973292a1a251725132512130321021a9729692769384718397a187a175a192a14381a25172513251a94121a053a891a851a89184718387a184a1a381a081a25121a0
private theorem box17503_15_gram1251_checked : box17503_15_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1250_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1251_run (by decide +kernel)

private def box17503_15_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1250_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a174a192a1a2517251a94121a091a851a89184718387a184a1a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1252_run0 : Option (Grid 11) := box17503_15_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1252_run0_eq : (box17503_15_gram1250_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a174a192a1a2517251a94121a091a851a89184718387a184a1a081a25121a0)) = box17503_15_gram1252_run0 := by decide +kernel

private def box17503_15_gram1252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1252_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a174a192a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_15_gram1252_run8 : Option (Grid 11) := box17503_15_gram1252_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1252_run8_eq : (box17503_15_gram1252_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927697a174a192a1a2517251a94121a091a8)) = box17503_15_gram1252_run8 := by decide +kernel

private def box17503_15_gram1252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1252_run8.bind (run row17503Orientation.signs 5 0x429882a742a772969276))).map Grid.toRows)
private def box17503_15_gram1252_run16 : Option (Grid 11) := box17503_15_gram1252_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1252_run16_eq : (box17503_15_gram1252_run8.bind (run row17503Orientation.signs 5 0x429882a742a772969276)) = box17503_15_gram1252_run16 := by decide +kernel

private theorem box17503_15_gram1252_run : box17503_15_gram1250_right.bind (run row17503Orientation.signs 21 0x429882a742a77296927697a174a192a1a2517251a94121a091a851a89184718387a184a1a081a25121a0) = box17503_15_gram1252_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x429882a742a77296927697a174a192a1a2517251a94121a091a851a89184718387a184a1a081a25121a0 box17503_15_gram1252_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a742a77296927697a174a192a1a2517251a94121a091a8 box17503_15_gram1252_run8_eq (box17503_15_gram1252_run16_eq))

def box17503_15_gram1252 : Tree 11 := .close 21 0x429882a742a77296927697a174a192a1a2517251a94121a091a851a89184718387a184a1a081a25121a0
private theorem box17503_15_gram1252_checked : box17503_15_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1250_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1252_run (by decide +kernel)

def box17503_15_gram1250 : Tree 11 := .split 14 0xa25121a0a251425121a075a17451a25175a851a887a354a1a381a081 8 10 (-109005771662428) box17503_15_gram1251 box17503_15_gram1252
private theorem box17503_15_gram1250_checked : box17503_15_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1249_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1250_run box17503_15_gram1250_left_eq box17503_15_gram1250_right_eq box17503_15_gram1251_checked box17503_15_gram1252_checked

private def box17503_15_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1249_right.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a25187a575a1745151a891a451a487a154a1a081))).map Grid.toRows)
private def box17503_15_gram1253_run0 : Option (Grid 11) := box17503_15_gram1253_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1253_run0_eq : (box17503_15_gram1249_right.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a25187a575a1745151a891a451a487a154a1a081)) = box17503_15_gram1253_run0 := by decide +kernel

private def box17503_15_gram1253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1253_run0.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a25187a5))).map Grid.toRows)
private def box17503_15_gram1253_run8 : Option (Grid 11) := box17503_15_gram1253_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1253_run8_eq : (box17503_15_gram1253_run0.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a25187a5)) = box17503_15_gram1253_run8 := by decide +kernel

private def box17503_15_gram1253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1253_run8.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a0))).map Grid.toRows)
private def box17503_15_gram1253_run16 : Option (Grid 11) := box17503_15_gram1253_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1253_run16_eq : (box17503_15_gram1253_run8.bind (run row17503Orientation.signs 8 0x87a575a1a25121a07183a25121a087a575a1a25121a0)) = box17503_15_gram1253_run16 := by decide +kernel

private def box17503_15_gram1253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1253_run16.bind (run row17503Orientation.signs 3 0x87a575a1a251))).map Grid.toRows)
private def box17503_15_gram1253_run24 : Option (Grid 11) := box17503_15_gram1253_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1253_run24_eq : (box17503_15_gram1253_run16.bind (run row17503Orientation.signs 3 0x87a575a1a251)) = box17503_15_gram1253_run24 := by decide +kernel

private theorem box17503_15_gram1253_run : box17503_15_gram1249_right.bind (run row17503Orientation.signs 27 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a25187a575a1745151a891a451a487a154a1a081) = box17503_15_gram1253_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a25187a575a1745151a891a451a487a154a1a081 box17503_15_gram1253_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a25187a5 box17503_15_gram1253_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x87a575a1a25121a07183a25121a087a575a1a25121a0 box17503_15_gram1253_run16_eq (box17503_15_gram1253_run24_eq)))

private def box17503_15_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1253_run24 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram1253_left : Option (Grid 11) := box17503_15_gram1253_leftRows.map Grid.ofRows
private theorem box17503_15_gram1253_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1253_run24 0 0 8 10 (-109005771662428) false = box17503_15_gram1253_left := by decide +kernel

private def box17503_15_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1253_run24 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram1253_right : Option (Grid 11) := box17503_15_gram1253_rightRows.map Grid.ofRows
private theorem box17503_15_gram1253_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1253_run24 0 0 8 10 (-109005771662428) true = box17503_15_gram1253_right := by decide +kernel

private def box17503_15_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1253_left.bind (run row17503Orientation.signs 8 0x21766194645365926372917297626152213032107296927697a192a1a25172513251213032107183954375a154a143813251a94153a891a851a887a3718387a184a1a381))).map Grid.toRows)
private def box17503_15_gram1254_run0 : Option (Grid 11) := box17503_15_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1254_run0_eq : (box17503_15_gram1253_left.bind (run row17503Orientation.signs 8 0x21766194645365926372917297626152213032107296927697a192a1a25172513251213032107183954375a154a143813251a94153a891a851a887a3718387a184a1a381)) = box17503_15_gram1254_run0 := by decide +kernel

private def box17503_15_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1254_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372917297626152213032107296927697a192a1a25172513251213032107183954375a154a143813251a941))).map Grid.toRows)
private def box17503_15_gram1254_run8 : Option (Grid 11) := box17503_15_gram1254_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1254_run8_eq : (box17503_15_gram1254_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372917297626152213032107296927697a192a1a25172513251213032107183954375a154a143813251a941)) = box17503_15_gram1254_run8 := by decide +kernel

private def box17503_15_gram1254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1254_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372917297626152213032107296927697a192a1a251725132512130))).map Grid.toRows)
private def box17503_15_gram1254_run16 : Option (Grid 11) := box17503_15_gram1254_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1254_run16_eq : (box17503_15_gram1254_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372917297626152213032107296927697a192a1a251725132512130)) = box17503_15_gram1254_run16 := by decide +kernel

private def box17503_15_gram1254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1254_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615221303210))).map Grid.toRows)
private def box17503_15_gram1254_run24 : Option (Grid 11) := box17503_15_gram1254_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1254_run24_eq : (box17503_15_gram1254_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615221303210)) = box17503_15_gram1254_run24 := by decide +kernel

private def box17503_15_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1254_run24.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_15_gram1254_run32 : Option (Grid 11) := box17503_15_gram1254_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1254_run32_eq : (box17503_15_gram1254_run24.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_15_gram1254_run32 := by decide +kernel

private theorem box17503_15_gram1254_run : box17503_15_gram1253_left.bind (run row17503Orientation.signs 34 0x21766194645365926372917297626152213032107296927697a192a1a25172513251213032107183954375a154a143813251a94153a891a851a887a3718387a184a1a381) = box17503_15_gram1254_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21766194645365926372917297626152213032107296927697a192a1a25172513251213032107183954375a154a143813251a94153a891a851a887a3718387a184a1a381 box17503_15_gram1254_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21766194645365926372917297626152213032107296927697a192a1a25172513251213032107183954375a154a143813251a941 box17503_15_gram1254_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21766194645365926372917297626152213032107296927697a192a1a251725132512130 box17503_15_gram1254_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x2176619464536592637291729762615221303210 box17503_15_gram1254_run24_eq (box17503_15_gram1254_run32_eq))))

def box17503_15_gram1254 : Tree 11 := .close 34 0x21766194645365926372917297626152213032107296927697a192a1a25172513251213032107183954375a154a143813251a94153a891a851a887a3718387a184a1a381
private theorem box17503_15_gram1254_checked : box17503_15_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1253_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1254_run (by decide +kernel)

private def box17503_15_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1253_right.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a143813251a94121a095a853a891a851a850a8918487a3718384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1255_run0 : Option (Grid 11) := box17503_15_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1255_run0_eq : (box17503_15_gram1253_right.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a143813251a94121a095a853a891a851a850a8918487a3718384a1a381a081a25121a0)) = box17503_15_gram1255_run0 := by decide +kernel

private def box17503_15_gram1255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1255_run0.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a143813251a94121a095a853a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1255_run8 : Option (Grid 11) := box17503_15_gram1255_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1255_run8_eq : (box17503_15_gram1255_run0.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a143813251a94121a095a853a891a851a850a8)) = box17503_15_gram1255_run8 := by decide +kernel

private def box17503_15_gram1255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1255_run8.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a14381))).map Grid.toRows)
private def box17503_15_gram1255_run16 : Option (Grid 11) := box17503_15_gram1255_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1255_run16_eq : (box17503_15_gram1255_run8.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a14381)) = box17503_15_gram1255_run16 := by decide +kernel

private def box17503_15_gram1255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1255_run16.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251))).map Grid.toRows)
private def box17503_15_gram1255_run24 : Option (Grid 11) := box17503_15_gram1255_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1255_run24_eq : (box17503_15_gram1255_run16.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251)) = box17503_15_gram1255_run24 := by decide +kernel

private def box17503_15_gram1255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1255_run24.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a251725132515021213061203210729692767183))).map Grid.toRows)
private def box17503_15_gram1255_run32 : Option (Grid 11) := box17503_15_gram1255_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1255_run32_eq : (box17503_15_gram1255_run24.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a251725132515021213061203210729692767183)) = box17503_15_gram1255_run32 := by decide +kernel

private def box17503_15_gram1255_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1255_run32.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a2517251))).map Grid.toRows)
private def box17503_15_gram1255_run40 : Option (Grid 11) := box17503_15_gram1255_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1255_run40_eq : (box17503_15_gram1255_run32.bind (run row17503Orientation.signs 8 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a2517251)) = box17503_15_gram1255_run40 := by decide +kernel

private def box17503_15_gram1255_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1255_run40.bind (run row17503Orientation.signs 8 0x54212130512032104276217661947183645365926372))).map Grid.toRows)
private def box17503_15_gram1255_run48 : Option (Grid 11) := box17503_15_gram1255_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1255_run48_eq : (box17503_15_gram1255_run40.bind (run row17503Orientation.signs 8 0x54212130512032104276217661947183645365926372)) = box17503_15_gram1255_run48 := by decide +kernel

private def box17503_15_gram1255_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1255_run48.bind (run row17503Orientation.signs 3 0x542121305120))).map Grid.toRows)
private def box17503_15_gram1255_run56 : Option (Grid 11) := box17503_15_gram1255_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1255_run56_eq : (box17503_15_gram1255_run48.bind (run row17503Orientation.signs 3 0x542121305120)) = box17503_15_gram1255_run56 := by decide +kernel

private theorem box17503_15_gram1255_run : box17503_15_gram1253_right.bind (run row17503Orientation.signs 59 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a143813251a94121a095a853a891a851a850a8918487a3718384a1a381a081a25121a0) = box17503_15_gram1255_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a143813251a94121a095a853a891a851a850a8918487a3718384a1a381a081a25121a0 box17503_15_gram1255_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a143813251a94121a095a853a891a851a850a8 box17503_15_gram1255_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a14381 box17503_15_gram1255_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251 box17503_15_gram1255_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a251725132515021213061203210729692767183 box17503_15_gram1255_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a2517251 box17503_15_gram1255_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x54212130512032104276217661947183645365926372 box17503_15_gram1255_run48_eq (box17503_15_gram1255_run56_eq)))))))

def box17503_15_gram1255 : Tree 11 := .close 59 0x542121305120321042762176619471836453659263729172976297a187a174a192a1a25172513251502121306120321072969276718397a187a175a192a1a251725142513251213032107183954387a175a154a143813251a94121a095a853a891a851a850a8918487a3718384a1a381a081a25121a0
private theorem box17503_15_gram1255_checked : box17503_15_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1253_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1255_run (by decide +kernel)

def box17503_15_gram1253 : Tree 11 := .split 27 0x87a575a1a25121a07183a25121a087a575a1a25121a07183a25121a087a575a17183a25187a575a1745151a891a451a487a154a1a081 8 10 (-109005771662428) box17503_15_gram1254 box17503_15_gram1255
private theorem box17503_15_gram1253_checked : box17503_15_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1249_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1253_run box17503_15_gram1253_left_eq box17503_15_gram1253_right_eq box17503_15_gram1254_checked box17503_15_gram1255_checked

def box17503_15_gram1249 : Tree 11 := .split 5 0xa03175a851a8a3818031 1 10 (109005771662428) box17503_15_gram1250 box17503_15_gram1253
private theorem box17503_15_gram1249_checked : box17503_15_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1245_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1249_run box17503_15_gram1249_left_eq box17503_15_gram1249_right_eq box17503_15_gram1250_checked box17503_15_gram1253_checked

def box17503_15_gram1245 : Tree 11 := .split 6 0x90319381a941a03191a8a381 1 8 (165292165390749) box17503_15_gram1246 box17503_15_gram1249
private theorem box17503_15_gram1245_checked : box17503_15_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1233_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1245_run box17503_15_gram1245_left_eq box17503_15_gram1245_right_eq box17503_15_gram1246_checked box17503_15_gram1249_checked

def box17503_15_gram1233 : Tree 11 := .split 0 0x0 8 10 (-115145091884018) box17503_15_gram1234 box17503_15_gram1245
theorem box17503_15_gram1233_checked : box17503_15_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1232_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1233_run box17503_15_gram1233_left_eq box17503_15_gram1233_right_eq box17503_15_gram1234_checked box17503_15_gram1245_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
