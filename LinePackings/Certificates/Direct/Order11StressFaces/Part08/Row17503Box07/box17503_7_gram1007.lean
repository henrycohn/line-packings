module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram991_right.bind (run row17503Orientation.signs 4 0x519891a884318031))).map Grid.toRows)
private def box17503_7_gram1007_run0 : Option (Grid 11) := box17503_7_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1007_run0_eq : (box17503_7_gram991_right.bind (run row17503Orientation.signs 4 0x519891a884318031)) = box17503_7_gram1007_run0 := by decide +kernel

private theorem box17503_7_gram1007_run : box17503_7_gram991_right.bind (run row17503Orientation.signs 4 0x519891a884318031) = box17503_7_gram1007_run0 :=
  box17503_7_gram1007_run0_eq

private def box17503_7_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1007_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram1007_left : Option (Grid 11) := box17503_7_gram1007_leftRows.map Grid.ofRows
private theorem box17503_7_gram1007_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1007_run0 0 0 1 10 (134299832650932) false = box17503_7_gram1007_left := by decide +kernel

private def box17503_7_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1007_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram1007_right : Option (Grid 11) := box17503_7_gram1007_rightRows.map Grid.ofRows
private theorem box17503_7_gram1007_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1007_run0 0 0 1 10 (134299832650932) true = box17503_7_gram1007_right := by decide +kernel

private def box17503_7_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1007_left.bind (run row17503Orientation.signs 3 0x87a184a1a371))).map Grid.toRows)
private def box17503_7_gram1008_run0 : Option (Grid 11) := box17503_7_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1008_run0_eq : (box17503_7_gram1007_left.bind (run row17503Orientation.signs 3 0x87a184a1a371)) = box17503_7_gram1008_run0 := by decide +kernel

private theorem box17503_7_gram1008_run : box17503_7_gram1007_left.bind (run row17503Orientation.signs 3 0x87a184a1a371) = box17503_7_gram1008_run0 :=
  box17503_7_gram1008_run0_eq

private def box17503_7_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1008_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1008_left : Option (Grid 11) := box17503_7_gram1008_leftRows.map Grid.ofRows
private theorem box17503_7_gram1008_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1008_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram1008_left := by decide +kernel

private def box17503_7_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1008_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1008_right : Option (Grid 11) := box17503_7_gram1008_rightRows.map Grid.ofRows
private theorem box17503_7_gram1008_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1008_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram1008_right := by decide +kernel

private def box17503_7_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1008_left.bind (run row17503Orientation.signs 8 0x64a995a8a941903191a491a8a98595a8954354a193814381a941503153a891a851a8))).map Grid.toRows)
private def box17503_7_gram1009_run0 : Option (Grid 11) := box17503_7_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1009_run0_eq : (box17503_7_gram1008_left.bind (run row17503Orientation.signs 8 0x64a995a8a941903191a491a8a98595a8954354a193814381a941503153a891a851a8)) = box17503_7_gram1009_run0 := by decide +kernel

private def box17503_7_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1009_run0.bind (run row17503Orientation.signs 8 0x64a995a8a941903191a491a8a98595a89543))).map Grid.toRows)
private def box17503_7_gram1009_run8 : Option (Grid 11) := box17503_7_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1009_run8_eq : (box17503_7_gram1009_run0.bind (run row17503Orientation.signs 8 0x64a995a8a941903191a491a8a98595a89543)) = box17503_7_gram1009_run8 := by decide +kernel

private def box17503_7_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1009_run8.bind (run row17503Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box17503_7_gram1009_run16 : Option (Grid 11) := box17503_7_gram1009_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1009_run16_eq : (box17503_7_gram1009_run8.bind (run row17503Orientation.signs 1 0x64a9)) = box17503_7_gram1009_run16 := by decide +kernel

private theorem box17503_7_gram1009_run : box17503_7_gram1008_left.bind (run row17503Orientation.signs 17 0x64a995a8a941903191a491a8a98595a8954354a193814381a941503153a891a851a8) = box17503_7_gram1009_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x64a995a8a941903191a491a8a98595a8954354a193814381a941503153a891a851a8 box17503_7_gram1009_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x64a995a8a941903191a491a8a98595a89543 box17503_7_gram1009_run8_eq (box17503_7_gram1009_run16_eq))

private def box17503_7_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1009_run16 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1009_left : Option (Grid 11) := box17503_7_gram1009_leftRows.map Grid.ofRows
private theorem box17503_7_gram1009_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1009_run16 0 0 1 8 (185376935159826) false = box17503_7_gram1009_left := by decide +kernel

private def box17503_7_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1009_run16 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1009_right : Option (Grid 11) := box17503_7_gram1009_rightRows.map Grid.ofRows
private theorem box17503_7_gram1009_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1009_run16 0 0 1 8 (185376935159826) true = box17503_7_gram1009_right := by decide +kernel

private def box17503_7_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1009_left.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130509882953295905275a192a1a25153a851a850a85198a3819381a08190818031))).map Grid.toRows)
private def box17503_7_gram1010_run0 : Option (Grid 11) := box17503_7_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1010_run0_eq : (box17503_7_gram1009_left.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130509882953295905275a192a1a25153a851a850a85198a3819381a08190818031)) = box17503_7_gram1010_run0 := by decide +kernel

private def box17503_7_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1010_run0.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130509882953295905275a192a1a25153a8))).map Grid.toRows)
private def box17503_7_gram1010_run8 : Option (Grid 11) := box17503_7_gram1010_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1010_run8_eq : (box17503_7_gram1010_run0.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130509882953295905275a192a1a25153a8)) = box17503_7_gram1010_run8 := by decide +kernel

private def box17503_7_gram1010_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1010_run8.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130))).map Grid.toRows)
private def box17503_7_gram1010_run16 : Option (Grid 11) := box17503_7_gram1010_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1010_run16_eq : (box17503_7_gram1010_run8.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130)) = box17503_7_gram1010_run16 := by decide +kernel

private def box17503_7_gram1010_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1010_run16.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a8))).map Grid.toRows)
private def box17503_7_gram1010_run24 : Option (Grid 11) := box17503_7_gram1010_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1010_run24_eq : (box17503_7_gram1010_run16.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a8)) = box17503_7_gram1010_run24 := by decide +kernel

private def box17503_7_gram1010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1010_run24.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a1))).map Grid.toRows)
private def box17503_7_gram1010_run32 : Option (Grid 11) := box17503_7_gram1010_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1010_run32_eq : (box17503_7_gram1010_run24.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a1)) = box17503_7_gram1010_run32 := by decide +kernel

private def box17503_7_gram1010_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1010_run32.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a251725165219180213061203210))).map Grid.toRows)
private def box17503_7_gram1010_run40 : Option (Grid 11) := box17503_7_gram1010_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1010_run40_eq : (box17503_7_gram1010_run32.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a27172616351a251725165219180213061203210)) = box17503_7_gram1010_run40 := by decide +kernel

private def box17503_7_gram1010_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1010_run40.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a2717261))).map Grid.toRows)
private def box17503_7_gram1010_run48 : Option (Grid 11) := box17503_7_gram1010_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1010_run48_eq : (box17503_7_gram1010_run40.bind (run row17503Orientation.signs 8 0x607370926092976292a19081a2717261)) = box17503_7_gram1010_run48 := by decide +kernel

private theorem box17503_7_gram1010_run : box17503_7_gram1009_left.bind (run row17503Orientation.signs 56 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130509882953295905275a192a1a25153a851a850a85198a3819381a08190818031) = box17503_7_gram1010_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130509882953295905275a192a1a25153a851a850a85198a3819381a08190818031 box17503_7_gram1010_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130509882953295905275a192a1a25153a8 box17503_7_gram1010_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130 box17503_7_gram1010_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a8 box17503_7_gram1010_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a1 box17503_7_gram1010_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x607370926092976292a19081a27172616351a251725165219180213061203210 box17503_7_gram1010_run40_eq (box17503_7_gram1010_run48_eq))))))

def box17503_7_gram1010 : Tree 11 := .close 56 0x607370926092976292a19081a27172616351a25172516521918021306120321032a882a58295619465929052605297a192a16571a25121306120321064a995a832a882a561946052a251a94191802130509882953295905275a192a1a25153a851a850a85198a3819381a08190818031
private theorem box17503_7_gram1010_checked : box17503_7_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1009_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1010_run (by decide +kernel)

private def box17503_7_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1009_right.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a2512130321095a85198329592a19381a251a9412150a21053a891a851a850a8a381a081))).map Grid.toRows)
private def box17503_7_gram1011_run0 : Option (Grid 11) := box17503_7_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1011_run0_eq : (box17503_7_gram1009_right.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a2512130321095a85198329592a19381a251a9412150a21053a891a851a850a8a381a081)) = box17503_7_gram1011_run0 := by decide +kernel

private def box17503_7_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1011_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a2512130321095a85198329592a19381a251a941))).map Grid.toRows)
private def box17503_7_gram1011_run8 : Option (Grid 11) := box17503_7_gram1011_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1011_run8_eq : (box17503_7_gram1011_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a2512130321095a85198329592a19381a251a941)) = box17503_7_gram1011_run8 := by decide +kernel

private def box17503_7_gram1011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1011_run8.bind (run row17503Orientation.signs 7 0x321021a932a882a58295a2512130))).map Grid.toRows)
private def box17503_7_gram1011_run16 : Option (Grid 11) := box17503_7_gram1011_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1011_run16_eq : (box17503_7_gram1011_run8.bind (run row17503Orientation.signs 7 0x321021a932a882a58295a2512130)) = box17503_7_gram1011_run16 := by decide +kernel

private theorem box17503_7_gram1011_run : box17503_7_gram1009_right.bind (run row17503Orientation.signs 23 0x321021a932a882a58295a2512130321095a85198329592a19381a251a9412150a21053a891a851a850a8a381a081) = box17503_7_gram1011_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321021a932a882a58295a2512130321095a85198329592a19381a251a9412150a21053a891a851a850a8a381a081 box17503_7_gram1011_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a932a882a58295a2512130321095a85198329592a19381a251a941 box17503_7_gram1011_run8_eq (box17503_7_gram1011_run16_eq))

def box17503_7_gram1011 : Tree 11 := .close 23 0x321021a932a882a58295a2512130321095a85198329592a19381a251a9412150a21053a891a851a850a8a381a081
private theorem box17503_7_gram1011_checked : box17503_7_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1009_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1011_run (by decide +kernel)

def box17503_7_gram1009 : Tree 11 := .split 17 0x64a995a8a941903191a491a8a98595a8954354a193814381a941503153a891a851a8 1 8 (185376935159826) box17503_7_gram1010 box17503_7_gram1011
private theorem box17503_7_gram1009_checked : box17503_7_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1008_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1009_run box17503_7_gram1009_left_eq box17503_7_gram1009_right_eq box17503_7_gram1010_checked box17503_7_gram1011_checked

private def box17503_7_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1008_right.bind (run row17503Orientation.signs 6 0x745154a1a94175a853a851a8))).map Grid.toRows)
private def box17503_7_gram1012_run0 : Option (Grid 11) := box17503_7_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1012_run0_eq : (box17503_7_gram1008_right.bind (run row17503Orientation.signs 6 0x745154a1a94175a853a851a8)) = box17503_7_gram1012_run0 := by decide +kernel

private theorem box17503_7_gram1012_run : box17503_7_gram1008_right.bind (run row17503Orientation.signs 6 0x745154a1a94175a853a851a8) = box17503_7_gram1012_run0 :=
  box17503_7_gram1012_run0_eq

private def box17503_7_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1012_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1012_left : Option (Grid 11) := box17503_7_gram1012_leftRows.map Grid.ofRows
private theorem box17503_7_gram1012_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1012_run0 0 0 1 8 (185376935159826) false = box17503_7_gram1012_left := by decide +kernel

private def box17503_7_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1012_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1012_right : Option (Grid 11) := box17503_7_gram1012_rightRows.map Grid.ofRows
private theorem box17503_7_gram1012_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1012_run0 0 0 1 8 (185376935159826) true = box17503_7_gram1012_right := by decide +kernel

private def box17503_7_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1012_left.bind (run row17503Orientation.signs 8 0x93a891a4a943a9854381a081a25195a851a8a083954384a1a381938143818031))).map Grid.toRows)
private def box17503_7_gram1013_run0 : Option (Grid 11) := box17503_7_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1013_run0_eq : (box17503_7_gram1012_left.bind (run row17503Orientation.signs 8 0x93a891a4a943a9854381a081a25195a851a8a083954384a1a381938143818031)) = box17503_7_gram1013_run0 := by decide +kernel

private def box17503_7_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1013_run0.bind (run row17503Orientation.signs 8 0x93a891a4a943a9854381a081a25195a8))).map Grid.toRows)
private def box17503_7_gram1013_run8 : Option (Grid 11) := box17503_7_gram1013_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1013_run8_eq : (box17503_7_gram1013_run0.bind (run row17503Orientation.signs 8 0x93a891a4a943a9854381a081a25195a8)) = box17503_7_gram1013_run8 := by decide +kernel

private theorem box17503_7_gram1013_run : box17503_7_gram1012_left.bind (run row17503Orientation.signs 16 0x93a891a4a943a9854381a081a25195a851a8a083954384a1a381938143818031) = box17503_7_gram1013_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a891a4a943a9854381a081a25195a851a8a083954384a1a381938143818031 box17503_7_gram1013_run0_eq (box17503_7_gram1013_run8_eq)

private def box17503_7_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1013_run8 0 0 1 10 (127964150470194) false).map Grid.toRows)
private def box17503_7_gram1013_left : Option (Grid 11) := box17503_7_gram1013_leftRows.map Grid.ofRows
private theorem box17503_7_gram1013_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1013_run8 0 0 1 10 (127964150470194) false = box17503_7_gram1013_left := by decide +kernel

private def box17503_7_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1013_run8 0 0 1 10 (127964150470194) true).map Grid.toRows)
private def box17503_7_gram1013_right : Option (Grid 11) := box17503_7_gram1013_rightRows.map Grid.ofRows
private theorem box17503_7_gram1013_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1013_run8 0 0 1 10 (127964150470194) true = box17503_7_gram1013_right := by decide +kernel

private def box17503_7_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1013_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434381a251725121a051a897a175a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_7_gram1014_run0 : Option (Grid 11) := box17503_7_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1014_run0_eq : (box17503_7_gram1013_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434381a251725121a051a897a175a184a1a381a081a25121a0)) = box17503_7_gram1014_run0 := by decide +kernel

private def box17503_7_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1014_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434381a251725121a0))).map Grid.toRows)
private def box17503_7_gram1014_run8 : Option (Grid 11) := box17503_7_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1014_run8_eq : (box17503_7_gram1014_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434381a251725121a0)) = box17503_7_gram1014_run8 := by decide +kernel

private def box17503_7_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1014_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_7_gram1014_run16 : Option (Grid 11) := box17503_7_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1014_run16_eq : (box17503_7_gram1014_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_7_gram1014_run16 := by decide +kernel

private theorem box17503_7_gram1014_run : box17503_7_gram1013_left.bind (run row17503Orientation.signs 18 0x312032a921a993a89276a9434381a251725121a051a897a175a184a1a381a081a25121a0) = box17503_7_gram1014_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a89276a9434381a251725121a051a897a175a184a1a381a081a25121a0 box17503_7_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a89276a9434381a251725121a0 box17503_7_gram1014_run8_eq (box17503_7_gram1014_run16_eq))

def box17503_7_gram1014 : Tree 11 := .close 18 0x312032a921a993a89276a9434381a251725121a051a897a175a184a1a381a081a25121a0
private theorem box17503_7_gram1014_checked : box17503_7_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1013_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1014_run (by decide +kernel)

private def box17503_7_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1013_right.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381a251903121a095a893a853a891a851a850a891a4a94384a174a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram1015_run0 : Option (Grid 11) := box17503_7_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1015_run0_eq : (box17503_7_gram1013_right.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381a251903121a095a893a853a891a851a850a891a4a94384a174a140a1a381a081)) = box17503_7_gram1015_run0 := by decide +kernel

private def box17503_7_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1015_run0.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381a251903121a095a893a853a891a851a8))).map Grid.toRows)
private def box17503_7_gram1015_run8 : Option (Grid 11) := box17503_7_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1015_run8_eq : (box17503_7_gram1015_run0.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381a251903121a095a893a853a891a851a8)) = box17503_7_gram1015_run8 := by decide +kernel

private def box17503_7_gram1015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1015_run8.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381))).map Grid.toRows)
private def box17503_7_gram1015_run16 : Option (Grid 11) := box17503_7_gram1015_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1015_run16_eq : (box17503_7_gram1015_run8.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381)) = box17503_7_gram1015_run16 := by decide +kernel

private def box17503_7_gram1015_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1015_run16.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296))).map Grid.toRows)
private def box17503_7_gram1015_run24 : Option (Grid 11) := box17503_7_gram1015_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1015_run24_eq : (box17503_7_gram1015_run16.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296)) = box17503_7_gram1015_run24 := by decide +kernel

private def box17503_7_gram1015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1015_run24.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1))).map Grid.toRows)
private def box17503_7_gram1015_run32 : Option (Grid 11) := box17503_7_gram1015_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1015_run32_eq : (box17503_7_gram1015_run24.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1)) = box17503_7_gram1015_run32 := by decide +kernel

private def box17503_7_gram1015_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1015_run32.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a8))).map Grid.toRows)
private def box17503_7_gram1015_run40 : Option (Grid 11) := box17503_7_gram1015_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1015_run40_eq : (box17503_7_gram1015_run32.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a8)) = box17503_7_gram1015_run40 := by decide +kernel

private def box17503_7_gram1015_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1015_run40.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a25172518231))).map Grid.toRows)
private def box17503_7_gram1015_run48 : Option (Grid 11) := box17503_7_gram1015_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1015_run48_eq : (box17503_7_gram1015_run40.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052504292a143816571a271a25172518231)) = box17503_7_gram1015_run48 := by decide +kernel

private def box17503_7_gram1015_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1015_run48.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052))).map Grid.toRows)
private def box17503_7_gram1015_run56 : Option (Grid 11) := box17503_7_gram1015_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1015_run56_eq : (box17503_7_gram1015_run48.bind (run row17503Orientation.signs 8 0x6094608440936453869265926092637290526052)) = box17503_7_gram1015_run56 := by decide +kernel

private def box17503_7_gram1015_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1015_run56.bind (run row17503Orientation.signs 2 0x60946084))).map Grid.toRows)
private def box17503_7_gram1015_run64 : Option (Grid 11) := box17503_7_gram1015_run64Rows.map Grid.ofRows
private theorem box17503_7_gram1015_run64_eq : (box17503_7_gram1015_run56.bind (run row17503Orientation.signs 2 0x60946084)) = box17503_7_gram1015_run64 := by decide +kernel

private theorem box17503_7_gram1015_run : box17503_7_gram1013_right.bind (run row17503Orientation.signs 66 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381a251903121a095a893a853a891a851a850a891a4a94384a174a140a1a381a081) = box17503_7_gram1015_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381a251903121a095a893a853a891a851a850a891a4a94384a174a140a1a381a081 box17503_7_gram1015_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381a251903121a095a893a853a891a851a8 box17503_7_gram1015_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381 box17503_7_gram1015_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296 box17503_7_gram1015_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1 box17503_7_gram1015_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a8 box17503_7_gram1015_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x6094608440936453869265926092637290526052504292a143816571a271a25172518231 box17503_7_gram1015_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x6094608440936453869265926092637290526052 box17503_7_gram1015_run56_eq (box17503_7_gram1015_run64_eq))))))))

def box17503_7_gram1015 : Tree 11 := .close 66 0x6094608440936453869265926092637290526052504292a143816571a271a2517251823184909180324021306120321093a832a87296427682a5829561949052605292a1a2517251425121a0918064a995a87296a943905297a175a154a192a190a14381a251903121a095a893a853a891a851a850a891a4a94384a174a140a1a381a081
private theorem box17503_7_gram1015_checked : box17503_7_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1013_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1015_run (by decide +kernel)

def box17503_7_gram1013 : Tree 11 := .split 16 0x93a891a4a943a9854381a081a25195a851a8a083954384a1a381938143818031 1 10 (127964150470194) box17503_7_gram1014 box17503_7_gram1015
private theorem box17503_7_gram1013_checked : box17503_7_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1012_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1013_run box17503_7_gram1013_left_eq box17503_7_gram1013_right_eq box17503_7_gram1014_checked box17503_7_gram1015_checked

private def box17503_7_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1012_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8a985a941215095a853a891a851a850a8954350a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_7_gram1016_run0 : Option (Grid 11) := box17503_7_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run0_eq : (box17503_7_gram1012_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8a985a941215095a853a891a851a850a8954350a1a38193814381a08184318031)) = box17503_7_gram1016_run0 := by decide +kernel

private def box17503_7_gram1016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8a985a941215095a853a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram1016_run8 : Option (Grid 11) := box17503_7_gram1016_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run8_eq : (box17503_7_gram1016_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8a985a941215095a853a891a851a850a8)) = box17503_7_gram1016_run8 := by decide +kernel

private def box17503_7_gram1016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8))).map Grid.toRows)
private def box17503_7_gram1016_run16 : Option (Grid 11) := box17503_7_gram1016_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run16_eq : (box17503_7_gram1016_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8)) = box17503_7_gram1016_run16 := by decide +kernel

private def box17503_7_gram1016_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251))).map Grid.toRows)
private def box17503_7_gram1016_run24 : Option (Grid 11) := box17503_7_gram1016_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run24_eq : (box17503_7_gram1016_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251)) = box17503_7_gram1016_run24 := by decide +kernel

private def box17503_7_gram1016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295))).map Grid.toRows)
private def box17503_7_gram1016_run32 : Option (Grid 11) := box17503_7_gram1016_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run32_eq : (box17503_7_gram1016_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295)) = box17503_7_gram1016_run32 := by decide +kernel

private def box17503_7_gram1016_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a25121505098))).map Grid.toRows)
private def box17503_7_gram1016_run40 : Option (Grid 11) := box17503_7_gram1016_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run40_eq : (box17503_7_gram1016_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a25121505098)) = box17503_7_gram1016_run40 := by decide +kernel

private def box17503_7_gram1016_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run40.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a94191802130))).map Grid.toRows)
private def box17503_7_gram1016_run48 : Option (Grid 11) := box17503_7_gram1016_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run48_eq : (box17503_7_gram1016_run40.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a94191802130)) = box17503_7_gram1016_run48 := by decide +kernel

private def box17503_7_gram1016_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run48.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a85198))).map Grid.toRows)
private def box17503_7_gram1016_run56 : Option (Grid 11) := box17503_7_gram1016_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run56_eq : (box17503_7_gram1016_run48.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a85198)) = box17503_7_gram1016_run56 := by decide +kernel

private def box17503_7_gram1016_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run56.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a8519882959052))).map Grid.toRows)
private def box17503_7_gram1016_run64 : Option (Grid 11) := box17503_7_gram1016_run64Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run64_eq : (box17503_7_gram1016_run56.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a8519882959052)) = box17503_7_gram1016_run64 := by decide +kernel

private def box17503_7_gram1016_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run64.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a9415021))).map Grid.toRows)
private def box17503_7_gram1016_run72 : Option (Grid 11) := box17503_7_gram1016_run72Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run72_eq : (box17503_7_gram1016_run64.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a9415021)) = box17503_7_gram1016_run72 := by decide +kernel

private def box17503_7_gram1016_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run72.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a098))).map Grid.toRows)
private def box17503_7_gram1016_run80 : Option (Grid 11) := box17503_7_gram1016_run80Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run80_eq : (box17503_7_gram1016_run72.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321021a932a8a098)) = box17503_7_gram1016_run80 := by decide +kernel

private def box17503_7_gram1016_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1016_run80.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_7_gram1016_run88 : Option (Grid 11) := box17503_7_gram1016_run88Rows.map Grid.ofRows
private theorem box17503_7_gram1016_run88_eq : (box17503_7_gram1016_run80.bind (run row17503Orientation.signs 1 0xa941)) = box17503_7_gram1016_run88 := by decide +kernel

private theorem box17503_7_gram1016_run : box17503_7_gram1012_right.bind (run row17503Orientation.signs 89 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8a985a941215095a853a891a851a850a8954350a1a38193814381a08184318031) = box17503_7_gram1016_run88 :=
  run_from_eq row17503Orientation.signs 8 81 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8a985a941215095a853a891a851a850a8954350a1a38193814381a08184318031 box17503_7_gram1016_run0_eq (run_from_eq row17503Orientation.signs 8 73 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8a985a941215095a853a891a851a850a8 box17503_7_gram1016_run8_eq (run_from_eq row17503Orientation.signs 8 65 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8 box17503_7_gram1016_run16_eq (run_from_eq row17503Orientation.signs 8 57 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251 box17503_7_gram1016_run24_eq (run_from_eq row17503Orientation.signs 8 49 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295 box17503_7_gram1016_run32_eq (run_from_eq row17503Orientation.signs 8 41 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a25121505098 box17503_7_gram1016_run40_eq (run_from_eq row17503Orientation.signs 8 33 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a94191802130 box17503_7_gram1016_run48_eq (run_from_eq row17503Orientation.signs 8 25 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a85198 box17503_7_gram1016_run56_eq (run_from_eq row17503Orientation.signs 8 17 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a8519882959052 box17503_7_gram1016_run64_eq (run_from_eq row17503Orientation.signs 8 9 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a9415021 box17503_7_gram1016_run72_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a92191802130a210321021a932a8a098 box17503_7_gram1016_run80_eq (box17503_7_gram1016_run88_eq)))))))))))

def box17503_7_gram1016 : Tree 11 := .close 89 0xa941a92191802130a210321021a932a8a09882a58295a285905292a1a251a941502191802130321095a832a851988295905292a1a251a94191802130321095a851983295905292a19381a251a9419180213032103295a285905292a1a251215050988295a285905292a1a251215050988295a285905295a8829592a193819081a251a941903195a8519891a4a94195a891a8a985a941215095a853a891a851a850a8954350a1a38193814381a08184318031
private theorem box17503_7_gram1016_checked : box17503_7_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1012_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1016_run (by decide +kernel)

def box17503_7_gram1012 : Tree 11 := .split 6 0x745154a1a94175a853a851a8 1 8 (185376935159826) box17503_7_gram1013 box17503_7_gram1016
private theorem box17503_7_gram1012_checked : box17503_7_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1008_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1012_run box17503_7_gram1012_left_eq box17503_7_gram1012_right_eq box17503_7_gram1013_checked box17503_7_gram1016_checked

def box17503_7_gram1008 : Tree 11 := .split 3 0x87a184a1a371 8 10 (-83614375205029) box17503_7_gram1009 box17503_7_gram1012
private theorem box17503_7_gram1008_checked : box17503_7_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1007_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1008_run box17503_7_gram1008_left_eq box17503_7_gram1008_right_eq box17503_7_gram1009_checked box17503_7_gram1012_checked

private def box17503_7_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1007_right.bind (run row17503Orientation.signs 8 0x95a8954354a193814381a941503153a891a891a451a484a1a371))).map Grid.toRows)
private def box17503_7_gram1017_run0 : Option (Grid 11) := box17503_7_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1017_run0_eq : (box17503_7_gram1007_right.bind (run row17503Orientation.signs 8 0x95a8954354a193814381a941503153a891a891a451a484a1a371)) = box17503_7_gram1017_run0 := by decide +kernel

private def box17503_7_gram1017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1017_run0.bind (run row17503Orientation.signs 5 0x95a8954354a193814381))).map Grid.toRows)
private def box17503_7_gram1017_run8 : Option (Grid 11) := box17503_7_gram1017_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1017_run8_eq : (box17503_7_gram1017_run0.bind (run row17503Orientation.signs 5 0x95a8954354a193814381)) = box17503_7_gram1017_run8 := by decide +kernel

private theorem box17503_7_gram1017_run : box17503_7_gram1007_right.bind (run row17503Orientation.signs 13 0x95a8954354a193814381a941503153a891a891a451a484a1a371) = box17503_7_gram1017_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x95a8954354a193814381a941503153a891a891a451a484a1a371 box17503_7_gram1017_run0_eq (box17503_7_gram1017_run8_eq)

private def box17503_7_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1017_run8 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1017_left : Option (Grid 11) := box17503_7_gram1017_leftRows.map Grid.ofRows
private theorem box17503_7_gram1017_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1017_run8 0 0 8 10 (-83614375205029) false = box17503_7_gram1017_left := by decide +kernel

private def box17503_7_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1017_run8 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1017_right : Option (Grid 11) := box17503_7_gram1017_rightRows.map Grid.ofRows
private theorem box17503_7_gram1017_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1017_run8 0 0 8 10 (-83614375205029) true = box17503_7_gram1017_right := by decide +kernel

private def box17503_7_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1017_left.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a28592a1a25121308295329592a1938195a853a891a4a251a9412150a31091a851a850a8a98550a1a081))).map Grid.toRows)
private def box17503_7_gram1018_run0 : Option (Grid 11) := box17503_7_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1018_run0_eq : (box17503_7_gram1017_left.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a28592a1a25121308295329592a1938195a853a891a4a251a9412150a31091a851a850a8a98550a1a081)) = box17503_7_gram1018_run0 := by decide +kernel

private def box17503_7_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1018_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a28592a1a25121308295329592a1938195a853a891a4a251a941))).map Grid.toRows)
private def box17503_7_gram1018_run8 : Option (Grid 11) := box17503_7_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1018_run8_eq : (box17503_7_gram1018_run0.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a28592a1a25121308295329592a1938195a853a891a4a251a941)) = box17503_7_gram1018_run8 := by decide +kernel

private def box17503_7_gram1018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1018_run8.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a28592a1a25121308295))).map Grid.toRows)
private def box17503_7_gram1018_run16 : Option (Grid 11) := box17503_7_gram1018_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1018_run16_eq : (box17503_7_gram1018_run8.bind (run row17503Orientation.signs 8 0x321021a932a882a58295a28592a1a25121308295)) = box17503_7_gram1018_run16 := by decide +kernel

private def box17503_7_gram1018_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1018_run16.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_7_gram1018_run24 : Option (Grid 11) := box17503_7_gram1018_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1018_run24_eq : (box17503_7_gram1018_run16.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_7_gram1018_run24 := by decide +kernel

private theorem box17503_7_gram1018_run : box17503_7_gram1017_left.bind (run row17503Orientation.signs 26 0x321021a932a882a58295a28592a1a25121308295329592a1938195a853a891a4a251a9412150a31091a851a850a8a98550a1a081) = box17503_7_gram1018_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321021a932a882a58295a28592a1a25121308295329592a1938195a853a891a4a251a9412150a31091a851a850a8a98550a1a081 box17503_7_gram1018_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a932a882a58295a28592a1a25121308295329592a1938195a853a891a4a251a941 box17503_7_gram1018_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a932a882a58295a28592a1a25121308295 box17503_7_gram1018_run16_eq (box17503_7_gram1018_run24_eq)))

def box17503_7_gram1018 : Tree 11 := .close 26 0x321021a932a882a58295a28592a1a25121308295329592a1938195a853a891a4a251a9412150a31091a851a850a8a98550a1a081
private theorem box17503_7_gram1018_checked : box17503_7_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1017_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1018_run (by decide +kernel)

private def box17503_7_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1017_right.bind (run row17503Orientation.signs 8 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a150988295a2859052903195a893a8829592a1a94195a891a4a25191a851a8a985))).map Grid.toRows)
private def box17503_7_gram1019_run0 : Option (Grid 11) := box17503_7_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1019_run0_eq : (box17503_7_gram1017_right.bind (run row17503Orientation.signs 8 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a150988295a2859052903195a893a8829592a1a94195a891a4a25191a851a8a985)) = box17503_7_gram1019_run0 := by decide +kernel

private def box17503_7_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1019_run0.bind (run row17503Orientation.signs 8 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a150988295a2859052903195a893a88295))).map Grid.toRows)
private def box17503_7_gram1019_run8 : Option (Grid 11) := box17503_7_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1019_run8_eq : (box17503_7_gram1019_run0.bind (run row17503Orientation.signs 8 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a150988295a2859052903195a893a88295)) = box17503_7_gram1019_run8 := by decide +kernel

private def box17503_7_gram1019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1019_run8.bind (run row17503Orientation.signs 8 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a1))).map Grid.toRows)
private def box17503_7_gram1019_run16 : Option (Grid 11) := box17503_7_gram1019_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1019_run16_eq : (box17503_7_gram1019_run8.bind (run row17503Orientation.signs 8 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a1)) = box17503_7_gram1019_run16 := by decide +kernel

private def box17503_7_gram1019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1019_run16.bind (run row17503Orientation.signs 8 0x5098905292a1a25121505098905292a1a251215050989052a285))).map Grid.toRows)
private def box17503_7_gram1019_run24 : Option (Grid 11) := box17503_7_gram1019_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1019_run24_eq : (box17503_7_gram1019_run16.bind (run row17503Orientation.signs 8 0x5098905292a1a25121505098905292a1a251215050989052a285)) = box17503_7_gram1019_run24 := by decide +kernel

private def box17503_7_gram1019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1019_run24.bind (run row17503Orientation.signs 5 0x5098905292a1a2512150))).map Grid.toRows)
private def box17503_7_gram1019_run32 : Option (Grid 11) := box17503_7_gram1019_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1019_run32_eq : (box17503_7_gram1019_run24.bind (run row17503Orientation.signs 5 0x5098905292a1a2512150)) = box17503_7_gram1019_run32 := by decide +kernel

private theorem box17503_7_gram1019_run : box17503_7_gram1017_right.bind (run row17503Orientation.signs 37 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a150988295a2859052903195a893a8829592a1a94195a891a4a25191a851a8a985) = box17503_7_gram1019_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a150988295a2859052903195a893a8829592a1a94195a891a4a25191a851a8a985 box17503_7_gram1019_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a150988295a2859052903195a893a88295 box17503_7_gram1019_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a1 box17503_7_gram1019_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x5098905292a1a25121505098905292a1a251215050989052a285 box17503_7_gram1019_run24_eq (box17503_7_gram1019_run32_eq))))

private def box17503_7_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1019_run32 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1019_left : Option (Grid 11) := box17503_7_gram1019_leftRows.map Grid.ofRows
private theorem box17503_7_gram1019_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1019_run32 0 0 1 8 (185376935159826) false = box17503_7_gram1019_left := by decide +kernel

private def box17503_7_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1019_run32 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1019_right : Option (Grid 11) := box17503_7_gram1019_rightRows.map Grid.ofRows
private theorem box17503_7_gram1019_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1019_run32 0 0 1 8 (185376935159826) true = box17503_7_gram1019_right := by decide +kernel

private def box17503_7_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1019_left.bind (run row17503Orientation.signs 8 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251a94190319180213095a832a851a85198a3819381a251a9418031918021503210))).map Grid.toRows)
private def box17503_7_gram1020_run0 : Option (Grid 11) := box17503_7_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1020_run0_eq : (box17503_7_gram1019_left.bind (run row17503Orientation.signs 8 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251a94190319180213095a832a851a85198a3819381a251a9418031918021503210)) = box17503_7_gram1020_run0 := by decide +kernel

private def box17503_7_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1020_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251a94190319180213095a832a851a85198))).map Grid.toRows)
private def box17503_7_gram1020_run8 : Option (Grid 11) := box17503_7_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1020_run8_eq : (box17503_7_gram1020_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251a94190319180213095a832a851a85198)) = box17503_7_gram1020_run8 := by decide +kernel

private def box17503_7_gram1020_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1020_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251))).map Grid.toRows)
private def box17503_7_gram1020_run16 : Option (Grid 11) := box17503_7_gram1020_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1020_run16_eq : (box17503_7_gram1020_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251)) = box17503_7_gram1020_run16 := by decide +kernel

private def box17503_7_gram1020_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1020_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a9419180923021303210))).map Grid.toRows)
private def box17503_7_gram1020_run24 : Option (Grid 11) := box17503_7_gram1020_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1020_run24_eq : (box17503_7_gram1020_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a9419180923021303210)) = box17503_7_gram1020_run24 := by decide +kernel

private theorem box17503_7_gram1020_run : box17503_7_gram1019_left.bind (run row17503Orientation.signs 32 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251a94190319180213095a832a851a85198a3819381a251a9418031918021503210) = box17503_7_gram1020_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251a94190319180213095a832a851a85198a3819381a251a9418031918021503210 box17503_7_gram1020_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251a94190319180213095a832a851a85198 box17503_7_gram1020_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251 box17503_7_gram1020_run16_eq (box17503_7_gram1020_run24_eq)))

def box17503_7_gram1020 : Tree 11 := .close 32 0xa291a2519251a941918092302130321095a832a8519882a58295905292a1a251a94190319180213095a832a851a85198a3819381a251a9418031918021503210
private theorem box17503_7_gram1020_checked : box17503_7_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1019_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1020_run (by decide +kernel)

private def box17503_7_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1019_right.bind (run row17503Orientation.signs 8 0x321032a921a99381a251a941213032a891a851a8a381))).map Grid.toRows)
private def box17503_7_gram1021_run0 : Option (Grid 11) := box17503_7_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1021_run0_eq : (box17503_7_gram1019_right.bind (run row17503Orientation.signs 8 0x321032a921a99381a251a941213032a891a851a8a381)) = box17503_7_gram1021_run0 := by decide +kernel

private def box17503_7_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1021_run0.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_7_gram1021_run8 : Option (Grid 11) := box17503_7_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1021_run8_eq : (box17503_7_gram1021_run0.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_7_gram1021_run8 := by decide +kernel

private theorem box17503_7_gram1021_run : box17503_7_gram1019_right.bind (run row17503Orientation.signs 11 0x321032a921a99381a251a941213032a891a851a8a381) = box17503_7_gram1021_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321032a921a99381a251a941213032a891a851a8a381 box17503_7_gram1021_run0_eq (box17503_7_gram1021_run8_eq)

def box17503_7_gram1021 : Tree 11 := .close 11 0x321032a921a99381a251a941213032a891a851a8a381
private theorem box17503_7_gram1021_checked : box17503_7_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1019_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1021_run (by decide +kernel)

def box17503_7_gram1019 : Tree 11 := .split 37 0x5098905292a1a25121505098905292a1a251215050989052a28550988295905292a15098a285905292a150988295a2859052903195a893a8829592a1a94195a891a4a25191a851a8a985 1 8 (185376935159826) box17503_7_gram1020 box17503_7_gram1021
private theorem box17503_7_gram1019_checked : box17503_7_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1017_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1019_run box17503_7_gram1019_left_eq box17503_7_gram1019_right_eq box17503_7_gram1020_checked box17503_7_gram1021_checked

def box17503_7_gram1017 : Tree 11 := .split 13 0x95a8954354a193814381a941503153a891a891a451a484a1a371 8 10 (-83614375205029) box17503_7_gram1018 box17503_7_gram1019
private theorem box17503_7_gram1017_checked : box17503_7_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1007_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1017_run box17503_7_gram1017_left_eq box17503_7_gram1017_right_eq box17503_7_gram1018_checked box17503_7_gram1019_checked

def box17503_7_gram1007 : Tree 11 := .split 4 0x519891a884318031 1 10 (134299832650932) box17503_7_gram1008 box17503_7_gram1017
theorem box17503_7_gram1007_checked : box17503_7_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram991_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1007_run box17503_7_gram1007_left_eq box17503_7_gram1007_right_eq box17503_7_gram1008_checked box17503_7_gram1017_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
