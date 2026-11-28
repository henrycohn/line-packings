module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram776_run : box17503_8_gram770_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram770_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram770_right

private def box17503_8_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram770_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram776_left : Option (Grid 11) := box17503_8_gram776_leftRows.map Grid.ofRows
private theorem box17503_8_gram776_left_eq : splitChild? row17503Orientation.signs box17503_8_gram770_right 0 0 1 8 (173611780115567) false = box17503_8_gram776_left := by decide +kernel

private def box17503_8_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram770_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram776_right : Option (Grid 11) := box17503_8_gram776_rightRows.map Grid.ofRows
private theorem box17503_8_gram776_right_eq : splitChild? row17503Orientation.signs box17503_8_gram770_right 0 0 1 8 (173611780115567) true = box17503_8_gram776_right := by decide +kernel

private def box17503_8_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram776_left.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_8_gram777_run0 : Option (Grid 11) := box17503_8_gram777_run0Rows.map Grid.ofRows
private theorem box17503_8_gram777_run0_eq : (box17503_8_gram776_left.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_8_gram777_run0 := by decide +kernel

private theorem box17503_8_gram777_run : box17503_8_gram776_left.bind (run row17503Orientation.signs 2 0x93818031) = box17503_8_gram777_run0 :=
  box17503_8_gram777_run0_eq

private def box17503_8_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram777_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram777_left : Option (Grid 11) := box17503_8_gram777_leftRows.map Grid.ofRows
private theorem box17503_8_gram777_left_eq : splitChild? row17503Orientation.signs box17503_8_gram777_run0 0 0 1 10 (134972278045933) false = box17503_8_gram777_left := by decide +kernel

private def box17503_8_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram777_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram777_right : Option (Grid 11) := box17503_8_gram777_rightRows.map Grid.ofRows
private theorem box17503_8_gram777_right_eq : splitChild? row17503Orientation.signs box17503_8_gram777_run0 0 0 1 10 (134972278045933) true = box17503_8_gram777_right := by decide +kernel

private theorem box17503_8_gram778_run : box17503_8_gram777_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram777_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram777_left

private def box17503_8_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram777_left 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram778_left : Option (Grid 11) := box17503_8_gram778_leftRows.map Grid.ofRows
private theorem box17503_8_gram778_left_eq : splitChild? row17503Orientation.signs box17503_8_gram777_left 0 0 8 10 (-109726581454584) false = box17503_8_gram778_left := by decide +kernel

private def box17503_8_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram777_left 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram778_right : Option (Grid 11) := box17503_8_gram778_rightRows.map Grid.ofRows
private theorem box17503_8_gram778_right_eq : splitChild? row17503Orientation.signs box17503_8_gram777_left 0 0 8 10 (-109726581454584) true = box17503_8_gram778_right := by decide +kernel

private def box17503_8_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram778_left.bind (run row17503Orientation.signs 7 0x54a1a94153a891a851a884a1a381))).map Grid.toRows)
private def box17503_8_gram779_run0 : Option (Grid 11) := box17503_8_gram779_run0Rows.map Grid.ofRows
private theorem box17503_8_gram779_run0_eq : (box17503_8_gram778_left.bind (run row17503Orientation.signs 7 0x54a1a94153a891a851a884a1a381)) = box17503_8_gram779_run0 := by decide +kernel

private theorem box17503_8_gram779_run : box17503_8_gram778_left.bind (run row17503Orientation.signs 7 0x54a1a94153a891a851a884a1a381) = box17503_8_gram779_run0 :=
  box17503_8_gram779_run0_eq

private def box17503_8_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram779_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram779_left : Option (Grid 11) := box17503_8_gram779_leftRows.map Grid.ofRows
private theorem box17503_8_gram779_left_eq : splitChild? row17503Orientation.signs box17503_8_gram779_run0 0 0 1 8 (161374410411196) false = box17503_8_gram779_left := by decide +kernel

private def box17503_8_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram779_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram779_right : Option (Grid 11) := box17503_8_gram779_rightRows.map Grid.ofRows
private theorem box17503_8_gram779_right_eq : splitChild? row17503Orientation.signs box17503_8_gram779_run0 0 0 1 8 (161374410411196) true = box17503_8_gram779_right := by decide +kernel

private def box17503_8_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram779_left.bind (run row17503Orientation.signs 8 0x519895a87183954387a1938143818031))).map Grid.toRows)
private def box17503_8_gram780_run0 : Option (Grid 11) := box17503_8_gram780_run0Rows.map Grid.ofRows
private theorem box17503_8_gram780_run0_eq : (box17503_8_gram779_left.bind (run row17503Orientation.signs 8 0x519895a87183954387a1938143818031)) = box17503_8_gram780_run0 := by decide +kernel

private theorem box17503_8_gram780_run : box17503_8_gram779_left.bind (run row17503Orientation.signs 8 0x519895a87183954387a1938143818031) = box17503_8_gram780_run0 :=
  box17503_8_gram780_run0_eq

private def box17503_8_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram780_run0 0 0 1 10 (128660853898095) false).map Grid.toRows)
private def box17503_8_gram780_left : Option (Grid 11) := box17503_8_gram780_leftRows.map Grid.ofRows
private theorem box17503_8_gram780_left_eq : splitChild? row17503Orientation.signs box17503_8_gram780_run0 0 0 1 10 (128660853898095) false = box17503_8_gram780_left := by decide +kernel

private def box17503_8_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram780_run0 0 0 1 10 (128660853898095) true).map Grid.toRows)
private def box17503_8_gram780_right : Option (Grid 11) := box17503_8_gram780_rightRows.map Grid.ofRows
private theorem box17503_8_gram780_right_eq : splitChild? row17503Orientation.signs box17503_8_gram780_run0 0 0 1 10 (128660853898095) true = box17503_8_gram780_right := by decide +kernel

private def box17503_8_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram780_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941))).map Grid.toRows)
private def box17503_8_gram781_run0 : Option (Grid 11) := box17503_8_gram781_run0Rows.map Grid.ofRows
private theorem box17503_8_gram781_run0_eq : (box17503_8_gram780_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941)) = box17503_8_gram781_run0 := by decide +kernel

private def box17503_8_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram781_run0.bind (run row17503Orientation.signs 7 0x321032a921a9927697a1a2517251))).map Grid.toRows)
private def box17503_8_gram781_run8 : Option (Grid 11) := box17503_8_gram781_run8Rows.map Grid.ofRows
private theorem box17503_8_gram781_run8_eq : (box17503_8_gram781_run0.bind (run row17503Orientation.signs 7 0x321032a921a9927697a1a2517251)) = box17503_8_gram781_run8 := by decide +kernel

private theorem box17503_8_gram781_run : box17503_8_gram780_left.bind (run row17503Orientation.signs 15 0x321032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941) = box17503_8_gram781_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x321032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941 box17503_8_gram781_run0_eq (box17503_8_gram781_run8_eq)

def box17503_8_gram781 : Tree 11 := .close 15 0x321032a921a9927697a1a251725121a075a1a081a251a03151a8a381a941
private theorem box17503_8_gram781_checked : box17503_8_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram780_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram781_run (by decide +kernel)

private def box17503_8_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram780_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram782_run0 : Option (Grid 11) := box17503_8_gram782_run0Rows.map Grid.ofRows
private theorem box17503_8_gram782_run0_eq : (box17503_8_gram780_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081)) = box17503_8_gram782_run0 := by decide +kernel

private def box17503_8_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram782_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a941215091a851a850a85198))).map Grid.toRows)
private def box17503_8_gram782_run8 : Option (Grid 11) := box17503_8_gram782_run8Rows.map Grid.ofRows
private theorem box17503_8_gram782_run8_eq : (box17503_8_gram782_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a941215091a851a850a85198)) = box17503_8_gram782_run8 := by decide +kernel

private def box17503_8_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram782_run8.bind (run row17503Orientation.signs 5 0x312032a921a9927697a1))).map Grid.toRows)
private def box17503_8_gram782_run16 : Option (Grid 11) := box17503_8_gram782_run16Rows.map Grid.ofRows
private theorem box17503_8_gram782_run16_eq : (box17503_8_gram782_run8.bind (run row17503Orientation.signs 5 0x312032a921a9927697a1)) = box17503_8_gram782_run16 := by decide +kernel

private theorem box17503_8_gram782_run : box17503_8_gram780_right.bind (run row17503Orientation.signs 21 0x312032a921a9927697a1a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081) = box17503_8_gram782_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a921a9927697a1a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081 box17503_8_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a9927697a1a2517251a941215091a851a850a85198 box17503_8_gram782_run8_eq (box17503_8_gram782_run16_eq))

def box17503_8_gram782 : Tree 11 := .close 21 0x312032a921a9927697a1a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081
private theorem box17503_8_gram782_checked : box17503_8_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram780_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram782_run (by decide +kernel)

def box17503_8_gram780 : Tree 11 := .split 8 0x519895a87183954387a1938143818031 1 10 (128660853898095) box17503_8_gram781 box17503_8_gram782
private theorem box17503_8_gram780_checked : box17503_8_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram779_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram780_run box17503_8_gram780_left_eq box17503_8_gram780_right_eq box17503_8_gram781_checked box17503_8_gram782_checked

private def box17503_8_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram779_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381a941403153a891a851987183954387a184a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_8_gram783_run0 : Option (Grid 11) := box17503_8_gram783_run0Rows.map Grid.ofRows
private theorem box17503_8_gram783_run0_eq : (box17503_8_gram779_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381a941403153a891a851987183954387a184a140a1a38193814381a08184318031)) = box17503_8_gram783_run0 := by decide +kernel

private def box17503_8_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram783_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381a941403153a891a851987183954387a1))).map Grid.toRows)
private def box17503_8_gram783_run8 : Option (Grid 11) := box17503_8_gram783_run8Rows.map Grid.ofRows
private theorem box17503_8_gram783_run8_eq : (box17503_8_gram783_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381a941403153a891a851987183954387a1)) = box17503_8_gram783_run8 := by decide +kernel

private def box17503_8_gram783_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram783_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381))).map Grid.toRows)
private def box17503_8_gram783_run16 : Option (Grid 11) := box17503_8_gram783_run16Rows.map Grid.ofRows
private theorem box17503_8_gram783_run16_eq : (box17503_8_gram783_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381)) = box17503_8_gram783_run16 := by decide +kernel

private def box17503_8_gram783_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram783_run16.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a9))).map Grid.toRows)
private def box17503_8_gram783_run24 : Option (Grid 11) := box17503_8_gram783_run24Rows.map Grid.ofRows
private theorem box17503_8_gram783_run24_eq : (box17503_8_gram783_run16.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a9)) = box17503_8_gram783_run24 := by decide +kernel

private def box17503_8_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram783_run24.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251))).map Grid.toRows)
private def box17503_8_gram783_run32 : Option (Grid 11) := box17503_8_gram783_run32Rows.map Grid.ofRows
private theorem box17503_8_gram783_run32_eq : (box17503_8_gram783_run24.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251)) = box17503_8_gram783_run32 := by decide +kernel

private theorem box17503_8_gram783_run : box17503_8_gram779_right.bind (run row17503Orientation.signs 40 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381a941403153a891a851987183954387a184a140a1a38193814381a08184318031) = box17503_8_gram783_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381a941403153a891a851987183954387a184a140a1a38193814381a08184318031 box17503_8_gram783_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381a941403153a891a851987183954387a1 box17503_8_gram783_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381 box17503_8_gram783_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a9 box17503_8_gram783_run24_eq (box17503_8_gram783_run32_eq))))

def box17503_8_gram783 : Tree 11 := .close 40 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a193814381a941403153a891a851987183954387a184a140a1a38193814381a08184318031
private theorem box17503_8_gram783_checked : box17503_8_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram779_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram783_run (by decide +kernel)

def box17503_8_gram779 : Tree 11 := .split 7 0x54a1a94153a891a851a884a1a381 1 8 (161374410411196) box17503_8_gram780 box17503_8_gram783
private theorem box17503_8_gram779_checked : box17503_8_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram778_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram779_run box17503_8_gram779_left_eq box17503_8_gram779_right_eq box17503_8_gram780_checked box17503_8_gram783_checked

private def box17503_8_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram778_right.bind (run row17503Orientation.signs 5 0x90319381a94175a891a8))).map Grid.toRows)
private def box17503_8_gram784_run0 : Option (Grid 11) := box17503_8_gram784_run0Rows.map Grid.ofRows
private theorem box17503_8_gram784_run0_eq : (box17503_8_gram778_right.bind (run row17503Orientation.signs 5 0x90319381a94175a891a8)) = box17503_8_gram784_run0 := by decide +kernel

private theorem box17503_8_gram784_run : box17503_8_gram778_right.bind (run row17503Orientation.signs 5 0x90319381a94175a891a8) = box17503_8_gram784_run0 :=
  box17503_8_gram784_run0_eq

private def box17503_8_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram784_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram784_left : Option (Grid 11) := box17503_8_gram784_leftRows.map Grid.ofRows
private theorem box17503_8_gram784_left_eq : splitChild? row17503Orientation.signs box17503_8_gram784_run0 0 0 1 8 (161374410411196) false = box17503_8_gram784_left := by decide +kernel

private def box17503_8_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram784_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram784_right : Option (Grid 11) := box17503_8_gram784_rightRows.map Grid.ofRows
private theorem box17503_8_gram784_right_eq : splitChild? row17503Orientation.signs box17503_8_gram784_run0 0 0 1 8 (161374410411196) true = box17503_8_gram784_right := by decide +kernel

private def box17503_8_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram784_left.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453a943954375a154a140a14381a081a251a03153a851a884a1a381938190818031))).map Grid.toRows)
private def box17503_8_gram785_run0 : Option (Grid 11) := box17503_8_gram785_run0Rows.map Grid.ofRows
private theorem box17503_8_gram785_run0_eq : (box17503_8_gram784_left.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453a943954375a154a140a14381a081a251a03153a851a884a1a381938190818031)) = box17503_8_gram785_run0 := by decide +kernel

private def box17503_8_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_run0.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453a943954375a154a140a14381a081a251))).map Grid.toRows)
private def box17503_8_gram785_run8 : Option (Grid 11) := box17503_8_gram785_run8Rows.map Grid.ofRows
private theorem box17503_8_gram785_run8_eq : (box17503_8_gram785_run0.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453a943954375a154a140a14381a081a251)) = box17503_8_gram785_run8 := by decide +kernel

private def box17503_8_gram785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_run8.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453))).map Grid.toRows)
private def box17503_8_gram785_run16 : Option (Grid 11) := box17503_8_gram785_run16Rows.map Grid.ofRows
private theorem box17503_8_gram785_run16_eq : (box17503_8_gram785_run8.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453)) = box17503_8_gram785_run16 := by decide +kernel

private def box17503_8_gram785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_run16.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a0))).map Grid.toRows)
private def box17503_8_gram785_run24 : Option (Grid 11) := box17503_8_gram785_run24Rows.map Grid.ofRows
private theorem box17503_8_gram785_run24_eq : (box17503_8_gram785_run16.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a0)) = box17503_8_gram785_run24 := by decide +kernel

private def box17503_8_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_run24.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210))).map Grid.toRows)
private def box17503_8_gram785_run32 : Option (Grid 11) := box17503_8_gram785_run32Rows.map Grid.ofRows
private theorem box17503_8_gram785_run32_eq : (box17503_8_gram785_run24.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210)) = box17503_8_gram785_run32 := by decide +kernel

private def box17503_8_gram785_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_run32.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081))).map Grid.toRows)
private def box17503_8_gram785_run40 : Option (Grid 11) := box17503_8_gram785_run40Rows.map Grid.ofRows
private theorem box17503_8_gram785_run40_eq : (box17503_8_gram785_run32.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081)) = box17503_8_gram785_run40 := by decide +kernel

private def box17503_8_gram785_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_run40.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a9419180))).map Grid.toRows)
private def box17503_8_gram785_run48 : Option (Grid 11) := box17503_8_gram785_run48Rows.map Grid.ofRows
private theorem box17503_8_gram785_run48_eq : (box17503_8_gram785_run40.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a9419180)) = box17503_8_gram785_run48 := by decide +kernel

private def box17503_8_gram785_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_run48.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052))).map Grid.toRows)
private def box17503_8_gram785_run56 : Option (Grid 11) := box17503_8_gram785_run56Rows.map Grid.ofRows
private theorem box17503_8_gram785_run56_eq : (box17503_8_gram785_run48.bind (run row17503Orientation.signs 8 0x64a995a832a8519882959052a941918095a89052a941918095a89052)) = box17503_8_gram785_run56 := by decide +kernel

private def box17503_8_gram785_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_run56.bind (run row17503Orientation.signs 6 0x64a995a832a8519882959052))).map Grid.toRows)
private def box17503_8_gram785_run64 : Option (Grid 11) := box17503_8_gram785_run64Rows.map Grid.ofRows
private theorem box17503_8_gram785_run64_eq : (box17503_8_gram785_run56.bind (run row17503Orientation.signs 6 0x64a995a832a8519882959052)) = box17503_8_gram785_run64 := by decide +kernel

private theorem box17503_8_gram785_run : box17503_8_gram784_left.bind (run row17503Orientation.signs 70 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453a943954375a154a140a14381a081a251a03153a851a884a1a381938190818031) = box17503_8_gram785_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453a943954375a154a140a14381a081a251a03153a851a884a1a381938190818031 box17503_8_gram785_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453a943954375a154a140a14381a081a251 box17503_8_gram785_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453 box17503_8_gram785_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a0 box17503_8_gram785_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210 box17503_8_gram785_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081 box17503_8_gram785_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a9419180 box17503_8_gram785_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x64a995a832a8519882959052a941918095a89052a941918095a89052 box17503_8_gram785_run56_eq (box17503_8_gram785_run64_eq))))))))

private def box17503_8_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram785_run64 0 0 8 10 (-103415157306746) false).map Grid.toRows)
private def box17503_8_gram785_left : Option (Grid 11) := box17503_8_gram785_leftRows.map Grid.ofRows
private theorem box17503_8_gram785_left_eq : splitChild? row17503Orientation.signs box17503_8_gram785_run64 0 0 8 10 (-103415157306746) false = box17503_8_gram785_left := by decide +kernel

private def box17503_8_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram785_run64 0 0 8 10 (-103415157306746) true).map Grid.toRows)
private def box17503_8_gram785_right : Option (Grid 11) := box17503_8_gram785_rightRows.map Grid.ofRows
private theorem box17503_8_gram785_right_eq : splitChild? row17503Orientation.signs box17503_8_gram785_run64 0 0 8 10 (-103415157306746) true = box17503_8_gram785_right := by decide +kernel

private def box17503_8_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_left.bind (run row17503Orientation.signs 8 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8519842768295a285619471836592905287a192a1a38172514251a94191802130))).map Grid.toRows)
private def box17503_8_gram786_run0 : Option (Grid 11) := box17503_8_gram786_run0Rows.map Grid.ofRows
private theorem box17503_8_gram786_run0_eq : (box17503_8_gram785_left.bind (run row17503Orientation.signs 8 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8519842768295a285619471836592905287a192a1a38172514251a94191802130)) = box17503_8_gram786_run0 := by decide +kernel

private def box17503_8_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram786_run0.bind (run row17503Orientation.signs 8 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8519842768295a2856194718365929052))).map Grid.toRows)
private def box17503_8_gram786_run8 : Option (Grid 11) := box17503_8_gram786_run8Rows.map Grid.ofRows
private theorem box17503_8_gram786_run8_eq : (box17503_8_gram786_run0.bind (run row17503Orientation.signs 8 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8519842768295a2856194718365929052)) = box17503_8_gram786_run8 := by decide +kernel

private def box17503_8_gram786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram786_run8.bind (run row17503Orientation.signs 8 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8))).map Grid.toRows)
private def box17503_8_gram786_run16 : Option (Grid 11) := box17503_8_gram786_run16Rows.map Grid.ofRows
private theorem box17503_8_gram786_run16_eq : (box17503_8_gram786_run8.bind (run row17503Orientation.signs 8 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8)) = box17503_8_gram786_run16 := by decide +kernel

private def box17503_8_gram786_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram786_run16.bind (run row17503Orientation.signs 8 0x6194916464926482617286526452615292a142a1a2717261a25172518231))).map Grid.toRows)
private def box17503_8_gram786_run24 : Option (Grid 11) := box17503_8_gram786_run24Rows.map Grid.ofRows
private theorem box17503_8_gram786_run24_eq : (box17503_8_gram786_run16.bind (run row17503Orientation.signs 8 0x6194916464926482617286526452615292a142a1a2717261a25172518231)) = box17503_8_gram786_run24 := by decide +kernel

private def box17503_8_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram786_run24.bind (run row17503Orientation.signs 7 0x6194916464926482617286526452))).map Grid.toRows)
private def box17503_8_gram786_run32 : Option (Grid 11) := box17503_8_gram786_run32Rows.map Grid.ofRows
private theorem box17503_8_gram786_run32_eq : (box17503_8_gram786_run24.bind (run row17503Orientation.signs 7 0x6194916464926482617286526452)) = box17503_8_gram786_run32 := by decide +kernel

private theorem box17503_8_gram786_run : box17503_8_gram785_left.bind (run row17503Orientation.signs 39 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8519842768295a285619471836592905287a192a1a38172514251a94191802130) = box17503_8_gram786_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8519842768295a285619471836592905287a192a1a38172514251a94191802130 box17503_8_gram786_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8519842768295a2856194718365929052 box17503_8_gram786_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8 box17503_8_gram786_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x6194916464926482617286526452615292a142a1a2717261a25172518231 box17503_8_gram786_run24_eq (box17503_8_gram786_run32_eq))))

def box17503_8_gram786 : Tree 11 := .close 39 0x6194916464926482617286526452615292a142a1a2717261a251725182316521849021306120321082a932a851a8519842768295a285619471836592905287a192a1a38172514251a94191802130
private theorem box17503_8_gram786_checked : box17503_8_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram785_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram786_run (by decide +kernel)

private def box17503_8_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram785_right.bind (run row17503Orientation.signs 8 0x84208410421082a94098829590a2905284a192a140a1a0814251a94191802130))).map Grid.toRows)
private def box17503_8_gram787_run0 : Option (Grid 11) := box17503_8_gram787_run0Rows.map Grid.ofRows
private theorem box17503_8_gram787_run0_eq : (box17503_8_gram785_right.bind (run row17503Orientation.signs 8 0x84208410421082a94098829590a2905284a192a140a1a0814251a94191802130)) = box17503_8_gram787_run0 := by decide +kernel

private def box17503_8_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram787_run0.bind (run row17503Orientation.signs 8 0x84208410421082a94098829590a29052))).map Grid.toRows)
private def box17503_8_gram787_run8 : Option (Grid 11) := box17503_8_gram787_run8Rows.map Grid.ofRows
private theorem box17503_8_gram787_run8_eq : (box17503_8_gram787_run0.bind (run row17503Orientation.signs 8 0x84208410421082a94098829590a29052)) = box17503_8_gram787_run8 := by decide +kernel

private theorem box17503_8_gram787_run : box17503_8_gram785_right.bind (run row17503Orientation.signs 16 0x84208410421082a94098829590a2905284a192a140a1a0814251a94191802130) = box17503_8_gram787_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x84208410421082a94098829590a2905284a192a140a1a0814251a94191802130 box17503_8_gram787_run0_eq (box17503_8_gram787_run8_eq)

def box17503_8_gram787 : Tree 11 := .close 16 0x84208410421082a94098829590a2905284a192a140a1a0814251a94191802130
private theorem box17503_8_gram787_checked : box17503_8_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram785_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram787_run (by decide +kernel)

def box17503_8_gram785 : Tree 11 := .split 70 0x64a995a832a8519882959052a941918095a89052a941918095a89052a941918095a87296905292a1a941918095a8905292a1a9419180905292a19081a9419180905292a19081a94191803210905292a121a09180a285905292a182a021a0a285605274a182a095a850a87453a943954375a154a140a14381a081a251a03153a851a884a1a381938190818031 8 10 (-103415157306746) box17503_8_gram786 box17503_8_gram787
private theorem box17503_8_gram785_checked : box17503_8_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram784_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram785_run box17503_8_gram785_left_eq box17503_8_gram785_right_eq box17503_8_gram786_checked box17503_8_gram787_checked

private def box17503_8_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram784_right.bind (run row17503Orientation.signs 8 0x5198954354a193814381a94153a891a851a8718387a184a1a381))).map Grid.toRows)
private def box17503_8_gram788_run0 : Option (Grid 11) := box17503_8_gram788_run0Rows.map Grid.ofRows
private theorem box17503_8_gram788_run0_eq : (box17503_8_gram784_right.bind (run row17503Orientation.signs 8 0x5198954354a193814381a94153a891a851a8718387a184a1a381)) = box17503_8_gram788_run0 := by decide +kernel

private def box17503_8_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram788_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381))).map Grid.toRows)
private def box17503_8_gram788_run8 : Option (Grid 11) := box17503_8_gram788_run8Rows.map Grid.ofRows
private theorem box17503_8_gram788_run8_eq : (box17503_8_gram788_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381)) = box17503_8_gram788_run8 := by decide +kernel

private theorem box17503_8_gram788_run : box17503_8_gram784_right.bind (run row17503Orientation.signs 13 0x5198954354a193814381a94153a891a851a8718387a184a1a381) = box17503_8_gram788_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5198954354a193814381a94153a891a851a8718387a184a1a381 box17503_8_gram788_run0_eq (box17503_8_gram788_run8_eq)

private def box17503_8_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram788_run8 0 0 8 10 (-103415157306746) false).map Grid.toRows)
private def box17503_8_gram788_left : Option (Grid 11) := box17503_8_gram788_leftRows.map Grid.ofRows
private theorem box17503_8_gram788_left_eq : splitChild? row17503Orientation.signs box17503_8_gram788_run8 0 0 8 10 (-103415157306746) false = box17503_8_gram788_left := by decide +kernel

private def box17503_8_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram788_run8 0 0 8 10 (-103415157306746) true).map Grid.toRows)
private def box17503_8_gram788_right : Option (Grid 11) := box17503_8_gram788_rightRows.map Grid.ofRows
private theorem box17503_8_gram788_right_eq : splitChild? row17503Orientation.signs box17503_8_gram788_run8 0 0 8 10 (-103415157306746) true = box17503_8_gram788_right := by decide +kernel

private def box17503_8_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram788_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a19381a251215064a995a85198a941503153a891a861a851a8a985718387a1a381))).map Grid.toRows)
private def box17503_8_gram789_run0 : Option (Grid 11) := box17503_8_gram789_run0Rows.map Grid.ofRows
private theorem box17503_8_gram789_run0_eq : (box17503_8_gram788_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a19381a251215064a995a85198a941503153a891a861a851a8a985718387a1a381)) = box17503_8_gram789_run0 := by decide +kernel

private def box17503_8_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram789_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a19381a251215064a995a85198a9415031))).map Grid.toRows)
private def box17503_8_gram789_run8 : Option (Grid 11) := box17503_8_gram789_run8Rows.map Grid.ofRows
private theorem box17503_8_gram789_run8_eq : (box17503_8_gram789_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a19381a251215064a995a85198a9415031)) = box17503_8_gram789_run8 := by decide +kernel

private def box17503_8_gram789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram789_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a1))).map Grid.toRows)
private def box17503_8_gram789_run16 : Option (Grid 11) := box17503_8_gram789_run16Rows.map Grid.ofRows
private theorem box17503_8_gram789_run16_eq : (box17503_8_gram789_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a1)) = box17503_8_gram789_run16 := by decide +kernel

private def box17503_8_gram789_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram789_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251))).map Grid.toRows)
private def box17503_8_gram789_run24 : Option (Grid 11) := box17503_8_gram789_run24Rows.map Grid.ofRows
private theorem box17503_8_gram789_run24_eq : (box17503_8_gram789_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251)) = box17503_8_gram789_run24 := by decide +kernel

private def box17503_8_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram789_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a87296))).map Grid.toRows)
private def box17503_8_gram789_run32 : Option (Grid 11) := box17503_8_gram789_run32Rows.map Grid.ofRows
private theorem box17503_8_gram789_run32_eq : (box17503_8_gram789_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2717261a251725121306120321032a87296)) = box17503_8_gram789_run32 := by decide +kernel

private def box17503_8_gram789_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram789_run32.bind (run row17503Orientation.signs 7 0x2176619464536592637292a1a271))).map Grid.toRows)
private def box17503_8_gram789_run40 : Option (Grid 11) := box17503_8_gram789_run40Rows.map Grid.ofRows
private theorem box17503_8_gram789_run40_eq : (box17503_8_gram789_run32.bind (run row17503Orientation.signs 7 0x2176619464536592637292a1a271)) = box17503_8_gram789_run40 := by decide +kernel

private theorem box17503_8_gram789_run : box17503_8_gram788_left.bind (run row17503Orientation.signs 47 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a19381a251215064a995a85198a941503153a891a861a851a8a985718387a1a381) = box17503_8_gram789_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a19381a251215064a995a85198a941503153a891a861a851a8a985718387a1a381 box17503_8_gram789_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a19381a251215064a995a85198a9415031 box17503_8_gram789_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a1 box17503_8_gram789_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251 box17503_8_gram789_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619464536592637292a1a2717261a251725121306120321032a87296 box17503_8_gram789_run32_eq (box17503_8_gram789_run40_eq)))))

def box17503_8_gram789 : Tree 11 := .close 47 0x2176619464536592637292a1a2717261a251725121306120321032a8729682a58295a285605292a165714351a251213082953295619497a175a154a192a19381a251215064a995a85198a941503153a891a861a851a8a985718387a1a381
private theorem box17503_8_gram789_checked : box17503_8_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram788_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram789_run (by decide +kernel)

private def box17503_8_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram788_right.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a192a19381a251a941215095a8519891a4a941503195a853a891a851a8a985a381))).map Grid.toRows)
private def box17503_8_gram790_run0 : Option (Grid 11) := box17503_8_gram790_run0Rows.map Grid.ofRows
private theorem box17503_8_gram790_run0_eq : (box17503_8_gram788_right.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a192a19381a251a941215095a8519891a4a941503195a853a891a851a8a985a381)) = box17503_8_gram790_run0 := by decide +kernel

private def box17503_8_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram790_run0.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a192a19381a251a941215095a8519891a4))).map Grid.toRows)
private def box17503_8_gram790_run8 : Option (Grid 11) := box17503_8_gram790_run8Rows.map Grid.ofRows
private theorem box17503_8_gram790_run8_eq : (box17503_8_gram790_run0.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a192a19381a251a941215095a8519891a4)) = box17503_8_gram790_run8 := by decide +kernel

private def box17503_8_gram790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram790_run8.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a1))).map Grid.toRows)
private def box17503_8_gram790_run16 : Option (Grid 11) := box17503_8_gram790_run16Rows.map Grid.ofRows
private theorem box17503_8_gram790_run16_eq : (box17503_8_gram790_run8.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a1)) = box17503_8_gram790_run16 := by decide +kernel

private def box17503_8_gram790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram790_run16.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1))).map Grid.toRows)
private def box17503_8_gram790_run24 : Option (Grid 11) := box17503_8_gram790_run24Rows.map Grid.ofRows
private theorem box17503_8_gram790_run24_eq : (box17503_8_gram790_run16.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1)) = box17503_8_gram790_run24 := by decide +kernel

private def box17503_8_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram790_run24.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081))).map Grid.toRows)
private def box17503_8_gram790_run32 : Option (Grid 11) := box17503_8_gram790_run32Rows.map Grid.ofRows
private theorem box17503_8_gram790_run32_eq : (box17503_8_gram790_run24.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081)) = box17503_8_gram790_run32 := by decide +kernel

private def box17503_8_gram790_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram790_run32.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a94165219180213061203210))).map Grid.toRows)
private def box17503_8_gram790_run40 : Option (Grid 11) := box17503_8_gram790_run40Rows.map Grid.ofRows
private theorem box17503_8_gram790_run40_eq : (box17503_8_gram790_run32.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261a2517251a94165219180213061203210)) = box17503_8_gram790_run40 := by decide +kernel

private def box17503_8_gram790_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram790_run40.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261))).map Grid.toRows)
private def box17503_8_gram790_run48 : Option (Grid 11) := box17503_8_gram790_run48Rows.map Grid.ofRows
private theorem box17503_8_gram790_run48_eq : (box17503_8_gram790_run40.bind (run row17503Orientation.signs 8 0x615464536192917261729762615254a192a1a2717261)) = box17503_8_gram790_run48 := by decide +kernel

private def box17503_8_gram790_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram790_run48.bind (run row17503Orientation.signs 3 0x615464536192))).map Grid.toRows)
private def box17503_8_gram790_run56 : Option (Grid 11) := box17503_8_gram790_run56Rows.map Grid.ofRows
private theorem box17503_8_gram790_run56_eq : (box17503_8_gram790_run48.bind (run row17503Orientation.signs 3 0x615464536192)) = box17503_8_gram790_run56 := by decide +kernel

private theorem box17503_8_gram790_run : box17503_8_gram788_right.bind (run row17503Orientation.signs 59 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a192a19381a251a941215095a8519891a4a941503195a853a891a851a8a985a381) = box17503_8_gram790_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a192a19381a251a941215095a8519891a4a941503195a853a891a851a8a985a381 box17503_8_gram790_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a192a19381a251a941215095a8519891a4 box17503_8_gram790_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a1 box17503_8_gram790_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1 box17503_8_gram790_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081 box17503_8_gram790_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x615464536192917261729762615254a192a1a2717261a2517251a94165219180213061203210 box17503_8_gram790_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x615464536192917261729762615254a192a1a2717261 box17503_8_gram790_run48_eq (box17503_8_gram790_run56_eq)))))))

def box17503_8_gram790 : Tree 11 := .close 59 0x615464536192917261729762615254a192a1a2717261a2517251a9416521918021306120321032a882a5619465929052605292a19081a2512130321032a8729682a5829592a1a2512130321064a995a8329597a175a192a19381a251a941215095a8519891a4a941503195a853a891a851a8a985a381
private theorem box17503_8_gram790_checked : box17503_8_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram788_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram790_run (by decide +kernel)

def box17503_8_gram788 : Tree 11 := .split 13 0x5198954354a193814381a94153a891a851a8718387a184a1a381 8 10 (-103415157306746) box17503_8_gram789 box17503_8_gram790
private theorem box17503_8_gram788_checked : box17503_8_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram784_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram788_run box17503_8_gram788_left_eq box17503_8_gram788_right_eq box17503_8_gram789_checked box17503_8_gram790_checked

def box17503_8_gram784 : Tree 11 := .split 5 0x90319381a94175a891a8 1 8 (161374410411196) box17503_8_gram785 box17503_8_gram788
private theorem box17503_8_gram784_checked : box17503_8_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram778_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram784_run box17503_8_gram784_left_eq box17503_8_gram784_right_eq box17503_8_gram785_checked box17503_8_gram788_checked

def box17503_8_gram778 : Tree 11 := .split 0 0x0 8 10 (-109726581454584) box17503_8_gram779 box17503_8_gram784
private theorem box17503_8_gram778_checked : box17503_8_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram777_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram778_run box17503_8_gram778_left_eq box17503_8_gram778_right_eq box17503_8_gram779_checked box17503_8_gram784_checked

private def box17503_8_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram777_right.bind (run row17503Orientation.signs 8 0x9543504354a153a8519895a193814381a371a941903191a8519891a451a484a140a1a081))).map Grid.toRows)
private def box17503_8_gram791_run0 : Option (Grid 11) := box17503_8_gram791_run0Rows.map Grid.ofRows
private theorem box17503_8_gram791_run0_eq : (box17503_8_gram777_right.bind (run row17503Orientation.signs 8 0x9543504354a153a8519895a193814381a371a941903191a8519891a451a484a140a1a081)) = box17503_8_gram791_run0 := by decide +kernel

private def box17503_8_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram791_run0.bind (run row17503Orientation.signs 8 0x9543504354a153a8519895a193814381a371a941))).map Grid.toRows)
private def box17503_8_gram791_run8 : Option (Grid 11) := box17503_8_gram791_run8Rows.map Grid.ofRows
private theorem box17503_8_gram791_run8_eq : (box17503_8_gram791_run0.bind (run row17503Orientation.signs 8 0x9543504354a153a8519895a193814381a371a941)) = box17503_8_gram791_run8 := by decide +kernel

private def box17503_8_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram791_run8.bind (run row17503Orientation.signs 2 0x95435043))).map Grid.toRows)
private def box17503_8_gram791_run16 : Option (Grid 11) := box17503_8_gram791_run16Rows.map Grid.ofRows
private theorem box17503_8_gram791_run16_eq : (box17503_8_gram791_run8.bind (run row17503Orientation.signs 2 0x95435043)) = box17503_8_gram791_run16 := by decide +kernel

private theorem box17503_8_gram791_run : box17503_8_gram777_right.bind (run row17503Orientation.signs 18 0x9543504354a153a8519895a193814381a371a941903191a8519891a451a484a140a1a081) = box17503_8_gram791_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9543504354a153a8519895a193814381a371a941903191a8519891a451a484a140a1a081 box17503_8_gram791_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9543504354a153a8519895a193814381a371a941 box17503_8_gram791_run8_eq (box17503_8_gram791_run16_eq))

private def box17503_8_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram791_run16 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram791_left : Option (Grid 11) := box17503_8_gram791_leftRows.map Grid.ofRows
private theorem box17503_8_gram791_left_eq : splitChild? row17503Orientation.signs box17503_8_gram791_run16 0 0 8 10 (-109726581454584) false = box17503_8_gram791_left := by decide +kernel

private def box17503_8_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram791_run16 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram791_right : Option (Grid 11) := box17503_8_gram791_rightRows.map Grid.ofRows
private theorem box17503_8_gram791_right_eq : splitChild? row17503Orientation.signs box17503_8_gram791_run16 0 0 8 10 (-109726581454584) true = box17503_8_gram791_right := by decide +kernel

private def box17503_8_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram791_left.bind (run row17503Orientation.signs 8 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671659851986194903164a995a8a94191a861a850a886a7a285718387a184a1a081))).map Grid.toRows)
private def box17503_8_gram792_run0 : Option (Grid 11) := box17503_8_gram792_run0Rows.map Grid.ofRows
private theorem box17503_8_gram792_run0_eq : (box17503_8_gram791_left.bind (run row17503Orientation.signs 8 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671659851986194903164a995a8a94191a861a850a886a7a285718387a184a1a081)) = box17503_8_gram792_run0 := by decide +kernel

private def box17503_8_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram792_run0.bind (run row17503Orientation.signs 8 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671659851986194903164a995a8a94191a8))).map Grid.toRows)
private def box17503_8_gram792_run8 : Option (Grid 11) := box17503_8_gram792_run8Rows.map Grid.ofRows
private theorem box17503_8_gram792_run8_eq : (box17503_8_gram792_run0.bind (run row17503Orientation.signs 8 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671659851986194903164a995a8a94191a8)) = box17503_8_gram792_run8 := by decide +kernel

private def box17503_8_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram792_run8.bind (run row17503Orientation.signs 8 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671))).map Grid.toRows)
private def box17503_8_gram792_run16 : Option (Grid 11) := box17503_8_gram792_run16Rows.map Grid.ofRows
private theorem box17503_8_gram792_run16_eq : (box17503_8_gram792_run8.bind (run row17503Orientation.signs 8 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671)) = box17503_8_gram792_run16 := by decide +kernel

private def box17503_8_gram792_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram792_run16.bind (run row17503Orientation.signs 8 0x8630861063106084605286306120631050986194608490626052867165716480612061946084605286716571648061206194))).map Grid.toRows)
private def box17503_8_gram792_run24 : Option (Grid 11) := box17503_8_gram792_run24Rows.map Grid.ofRows
private theorem box17503_8_gram792_run24_eq : (box17503_8_gram792_run16.bind (run row17503Orientation.signs 8 0x8630861063106084605286306120631050986194608490626052867165716480612061946084605286716571648061206194)) = box17503_8_gram792_run24 := by decide +kernel

private def box17503_8_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram792_run24.bind (run row17503Orientation.signs 8 0x86308610631060846052863061206310509861946084906260528671657164806120))).map Grid.toRows)
private def box17503_8_gram792_run32 : Option (Grid 11) := box17503_8_gram792_run32Rows.map Grid.ofRows
private theorem box17503_8_gram792_run32_eq : (box17503_8_gram792_run24.bind (run row17503Orientation.signs 8 0x86308610631060846052863061206310509861946084906260528671657164806120)) = box17503_8_gram792_run32 := by decide +kernel

private def box17503_8_gram792_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram792_run32.bind (run row17503Orientation.signs 8 0x863086106310608460528630612063105098))).map Grid.toRows)
private def box17503_8_gram792_run40 : Option (Grid 11) := box17503_8_gram792_run40Rows.map Grid.ofRows
private theorem box17503_8_gram792_run40_eq : (box17503_8_gram792_run32.bind (run row17503Orientation.signs 8 0x863086106310608460528630612063105098)) = box17503_8_gram792_run40 := by decide +kernel

private def box17503_8_gram792_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram792_run40.bind (run row17503Orientation.signs 1 0x8630))).map Grid.toRows)
private def box17503_8_gram792_run48 : Option (Grid 11) := box17503_8_gram792_run48Rows.map Grid.ofRows
private theorem box17503_8_gram792_run48_eq : (box17503_8_gram792_run40.bind (run row17503Orientation.signs 1 0x8630)) = box17503_8_gram792_run48 := by decide +kernel

private theorem box17503_8_gram792_run : box17503_8_gram791_left.bind (run row17503Orientation.signs 49 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671659851986194903164a995a8a94191a861a850a886a7a285718387a184a1a081) = box17503_8_gram792_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671659851986194903164a995a8a94191a861a850a886a7a285718387a184a1a081 box17503_8_gram792_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671659851986194903164a995a8a94191a8 box17503_8_gram792_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671 box17503_8_gram792_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x8630861063106084605286306120631050986194608490626052867165716480612061946084605286716571648061206194 box17503_8_gram792_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x86308610631060846052863061206310509861946084906260528671657164806120 box17503_8_gram792_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x863086106310608460528630612063105098 box17503_8_gram792_run40_eq (box17503_8_gram792_run48_eq))))))

def box17503_8_gram792 : Tree 11 := .close 49 0x86308610631060846052863061206310509861946084906260528671657164806120619460846052867165716480612061946052657164806120605275a192a18671659851986194903164a995a8a94191a861a850a886a7a285718387a184a1a081
private theorem box17503_8_gram792_checked : box17503_8_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram791_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram792_run (by decide +kernel)

private def box17503_8_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram791_right.bind (run row17503Orientation.signs 2 0x95a891a8))).map Grid.toRows)
private def box17503_8_gram793_run0 : Option (Grid 11) := box17503_8_gram793_run0Rows.map Grid.ofRows
private theorem box17503_8_gram793_run0_eq : (box17503_8_gram791_right.bind (run row17503Orientation.signs 2 0x95a891a8)) = box17503_8_gram793_run0 := by decide +kernel

private theorem box17503_8_gram793_run : box17503_8_gram791_right.bind (run row17503Orientation.signs 2 0x95a891a8) = box17503_8_gram793_run0 :=
  box17503_8_gram793_run0_eq

private def box17503_8_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram793_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram793_left : Option (Grid 11) := box17503_8_gram793_leftRows.map Grid.ofRows
private theorem box17503_8_gram793_left_eq : splitChild? row17503Orientation.signs box17503_8_gram793_run0 0 0 1 8 (161374410411196) false = box17503_8_gram793_left := by decide +kernel

private def box17503_8_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram793_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram793_right : Option (Grid 11) := box17503_8_gram793_rightRows.map Grid.ofRows
private theorem box17503_8_gram793_right_eq : splitChild? row17503Orientation.signs box17503_8_gram793_run0 0 0 1 8 (161374410411196) true = box17503_8_gram793_right := by decide +kernel

private def box17503_8_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram793_left.bind (run row17503Orientation.signs 8 0x605250a85198718387a19381a08190818031))).map Grid.toRows)
private def box17503_8_gram794_run0 : Option (Grid 11) := box17503_8_gram794_run0Rows.map Grid.ofRows
private theorem box17503_8_gram794_run0_eq : (box17503_8_gram793_left.bind (run row17503Orientation.signs 8 0x605250a85198718387a19381a08190818031)) = box17503_8_gram794_run0 := by decide +kernel

private def box17503_8_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram794_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_8_gram794_run8 : Option (Grid 11) := box17503_8_gram794_run8Rows.map Grid.ofRows
private theorem box17503_8_gram794_run8_eq : (box17503_8_gram794_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_8_gram794_run8 := by decide +kernel

private theorem box17503_8_gram794_run : box17503_8_gram793_left.bind (run row17503Orientation.signs 9 0x605250a85198718387a19381a08190818031) = box17503_8_gram794_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x605250a85198718387a19381a08190818031 box17503_8_gram794_run0_eq (box17503_8_gram794_run8_eq)

private def box17503_8_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram794_run8 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram794_left : Option (Grid 11) := box17503_8_gram794_leftRows.map Grid.ofRows
private theorem box17503_8_gram794_left_eq : splitChild? row17503Orientation.signs box17503_8_gram794_run8 0 0 1 10 (141283702193771) false = box17503_8_gram794_left := by decide +kernel

private def box17503_8_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram794_run8 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram794_right : Option (Grid 11) := box17503_8_gram794_rightRows.map Grid.ofRows
private theorem box17503_8_gram794_right_eq : splitChild? row17503Orientation.signs box17503_8_gram794_run8 0 0 1 10 (141283702193771) true = box17503_8_gram794_right := by decide +kernel

private def box17503_8_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram794_left.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a170a140a14381a081a251a031215064a995a853a851a887a575a184a1a381a941))).map Grid.toRows)
private def box17503_8_gram795_run0 : Option (Grid 11) := box17503_8_gram795_run0Rows.map Grid.ofRows
private theorem box17503_8_gram795_run0_eq : (box17503_8_gram794_left.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a170a140a14381a081a251a031215064a995a853a851a887a575a184a1a381a941)) = box17503_8_gram795_run0 := by decide +kernel

private def box17503_8_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram795_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a170a140a14381a081a251a031215064a9))).map Grid.toRows)
private def box17503_8_gram795_run8 : Option (Grid 11) := box17503_8_gram795_run8Rows.map Grid.ofRows
private theorem box17503_8_gram795_run8_eq : (box17503_8_gram795_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a170a140a14381a081a251a031215064a9)) = box17503_8_gram795_run8 := by decide +kernel

private def box17503_8_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram795_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a1))).map Grid.toRows)
private def box17503_8_gram795_run16 : Option (Grid 11) := box17503_8_gram795_run16Rows.map Grid.ofRows
private theorem box17503_8_gram795_run16_eq : (box17503_8_gram795_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a1)) = box17503_8_gram795_run16 := by decide +kernel

private def box17503_8_gram795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram795_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a2517251918021506120))).map Grid.toRows)
private def box17503_8_gram795_run24 : Option (Grid 11) := box17503_8_gram795_run24Rows.map Grid.ofRows
private theorem box17503_8_gram795_run24_eq : (box17503_8_gram795_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a2517251918021506120)) = box17503_8_gram795_run24 := by decide +kernel

private def box17503_8_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram795_run24.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a1))).map Grid.toRows)
private def box17503_8_gram795_run32 : Option (Grid 11) := box17503_8_gram795_run32Rows.map Grid.ofRows
private theorem box17503_8_gram795_run32_eq : (box17503_8_gram795_run24.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a1)) = box17503_8_gram795_run32 := by decide +kernel

private def box17503_8_gram795_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram795_run32.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a2517251213061203210))).map Grid.toRows)
private def box17503_8_gram795_run40 : Option (Grid 11) := box17503_8_gram795_run40Rows.map Grid.ofRows
private theorem box17503_8_gram795_run40_eq : (box17503_8_gram795_run32.bind (run row17503Orientation.signs 8 0x907370929762905292a19081a2717261a2517251213061203210)) = box17503_8_gram795_run40 := by decide +kernel

private def box17503_8_gram795_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram795_run40.bind (run row17503Orientation.signs 5 0x907370929762905292a1))).map Grid.toRows)
private def box17503_8_gram795_run48 : Option (Grid 11) := box17503_8_gram795_run48Rows.map Grid.ofRows
private theorem box17503_8_gram795_run48_eq : (box17503_8_gram795_run40.bind (run row17503Orientation.signs 5 0x907370929762905292a1)) = box17503_8_gram795_run48 := by decide +kernel

private theorem box17503_8_gram795_run : box17503_8_gram794_left.bind (run row17503Orientation.signs 53 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a170a140a14381a081a251a031215064a995a853a851a887a575a184a1a381a941) = box17503_8_gram795_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a170a140a14381a081a251a031215064a995a853a851a887a575a184a1a381a941 box17503_8_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a170a140a14381a081a251a031215064a9 box17503_8_gram795_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a1 box17503_8_gram795_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a2517251918021506120 box17503_8_gram795_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a1 box17503_8_gram795_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x907370929762905292a19081a2717261a2517251213061203210 box17503_8_gram795_run40_eq (box17503_8_gram795_run48_eq))))))

def box17503_8_gram795 : Tree 11 := .close 53 0x907370929762905292a19081a2717261a251725121306120321032a921a9729692766194a943605297a175a193816571a251725191802150612064a961947183a9435043905254a192a170a140a14381a081a251a031215064a995a853a851a887a575a184a1a381a941
private theorem box17503_8_gram795_checked : box17503_8_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram794_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram795_run (by decide +kernel)

private def box17503_8_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram794_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081a2517251a941215064a991a851a850a8519891a4718387a175a1a381a081a941))).map Grid.toRows)
private def box17503_8_gram796_run0 : Option (Grid 11) := box17503_8_gram796_run0Rows.map Grid.ofRows
private theorem box17503_8_gram796_run0_eq : (box17503_8_gram794_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081a2517251a941215064a991a851a850a8519891a4718387a175a1a381a081a941)) = box17503_8_gram796_run0 := by decide +kernel

private def box17503_8_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram796_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081a2517251a941215064a991a851a850a8))).map Grid.toRows)
private def box17503_8_gram796_run8 : Option (Grid 11) := box17503_8_gram796_run8Rows.map Grid.ofRows
private theorem box17503_8_gram796_run8_eq : (box17503_8_gram796_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081a2517251a941215064a991a851a850a8)) = box17503_8_gram796_run8 := by decide +kernel

private def box17503_8_gram796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram796_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081))).map Grid.toRows)
private def box17503_8_gram796_run16 : Option (Grid 11) := box17503_8_gram796_run16Rows.map Grid.ofRows
private theorem box17503_8_gram796_run16_eq : (box17503_8_gram796_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081)) = box17503_8_gram796_run16 := by decide +kernel

private def box17503_8_gram796_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram796_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571a251725121306120321032a995a85198))).map Grid.toRows)
private def box17503_8_gram796_run24 : Option (Grid 11) := box17503_8_gram796_run24Rows.map Grid.ofRows
private theorem box17503_8_gram796_run24_eq : (box17503_8_gram796_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571a251725121306120321032a995a85198)) = box17503_8_gram796_run24 := by decide +kernel

private def box17503_8_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram796_run24.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571))).map Grid.toRows)
private def box17503_8_gram796_run32 : Option (Grid 11) := box17503_8_gram796_run32Rows.map Grid.ofRows
private theorem box17503_8_gram796_run32_eq : (box17503_8_gram796_run24.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a16571)) = box17503_8_gram796_run32 := by decide +kernel

private theorem box17503_8_gram796_run : box17503_8_gram794_right.bind (run row17503Orientation.signs 40 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081a2517251a941215064a991a851a850a8519891a4718387a175a1a381a081a941) = box17503_8_gram796_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081a2517251a941215064a991a851a850a8519891a4718387a175a1a381a081a941 box17503_8_gram796_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081a2517251a941215064a991a851a850a8 box17503_8_gram796_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081 box17503_8_gram796_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x90767093609297629052605292a16571a251725121306120321032a995a85198 box17503_8_gram796_run24_eq (box17503_8_gram796_run32_eq))))

def box17503_8_gram796 : Tree 11 := .close 40 0x90767093609297629052605292a16571a251725121306120321032a995a8519872969276619497a175a192a193819081a2517251a941215064a991a851a850a8519891a4718387a175a1a381a081a941
private theorem box17503_8_gram796_checked : box17503_8_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram794_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram796_run (by decide +kernel)

def box17503_8_gram794 : Tree 11 := .split 9 0x605250a85198718387a19381a08190818031 1 10 (141283702193771) box17503_8_gram795 box17503_8_gram796
private theorem box17503_8_gram794_checked : box17503_8_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram793_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram794_run box17503_8_gram794_left_eq box17503_8_gram794_right_eq box17503_8_gram795_checked box17503_8_gram796_checked

private def box17503_8_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram793_right.bind (run row17503Orientation.signs 8 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1a251215064a995a8519897a19381a94153a891a850a8718387a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram797_run0 : Option (Grid 11) := box17503_8_gram797_run0Rows.map Grid.ofRows
private theorem box17503_8_gram797_run0_eq : (box17503_8_gram793_right.bind (run row17503Orientation.signs 8 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1a251215064a995a8519897a19381a94153a891a850a8718387a1a381a0818031)) = box17503_8_gram797_run0 := by decide +kernel

private def box17503_8_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram797_run0.bind (run row17503Orientation.signs 8 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1a251215064a995a8519897a19381a941))).map Grid.toRows)
private def box17503_8_gram797_run8 : Option (Grid 11) := box17503_8_gram797_run8Rows.map Grid.ofRows
private theorem box17503_8_gram797_run8_eq : (box17503_8_gram797_run0.bind (run row17503Orientation.signs 8 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1a251215064a995a8519897a19381a941)) = box17503_8_gram797_run8 := by decide +kernel

private def box17503_8_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram797_run8.bind (run row17503Orientation.signs 8 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1))).map Grid.toRows)
private def box17503_8_gram797_run16 : Option (Grid 11) := box17503_8_gram797_run16Rows.map Grid.ofRows
private theorem box17503_8_gram797_run16_eq : (box17503_8_gram797_run8.bind (run row17503Orientation.signs 8 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1)) = box17503_8_gram797_run16 := by decide +kernel

private def box17503_8_gram797_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram797_run16.bind (run row17503Orientation.signs 8 0x719297627162615292a1a2717261a2517251))).map Grid.toRows)
private def box17503_8_gram797_run24 : Option (Grid 11) := box17503_8_gram797_run24Rows.map Grid.ofRows
private theorem box17503_8_gram797_run24_eq : (box17503_8_gram797_run16.bind (run row17503Orientation.signs 8 0x719297627162615292a1a2717261a2517251)) = box17503_8_gram797_run24 := by decide +kernel

private def box17503_8_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram797_run24.bind (run row17503Orientation.signs 1 0x7192))).map Grid.toRows)
private def box17503_8_gram797_run32 : Option (Grid 11) := box17503_8_gram797_run32Rows.map Grid.ofRows
private theorem box17503_8_gram797_run32_eq : (box17503_8_gram797_run24.bind (run row17503Orientation.signs 1 0x7192)) = box17503_8_gram797_run32 := by decide +kernel

private theorem box17503_8_gram797_run : box17503_8_gram793_right.bind (run row17503Orientation.signs 33 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1a251215064a995a8519897a19381a94153a891a850a8718387a1a381a0818031) = box17503_8_gram797_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1a251215064a995a8519897a19381a94153a891a850a8718387a1a381a0818031 box17503_8_gram797_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1a251215064a995a8519897a19381a941 box17503_8_gram797_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1 box17503_8_gram797_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x719297627162615292a1a2717261a2517251 box17503_8_gram797_run24_eq (box17503_8_gram797_run32_eq))))

def box17503_8_gram797 : Tree 11 := .close 33 0x719297627162615292a1a2717261a25172512130612032103295619492a3605275a1a251215064a995a8519897a19381a94153a891a850a8718387a1a381a0818031
private theorem box17503_8_gram797_checked : box17503_8_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram793_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram797_run (by decide +kernel)

def box17503_8_gram793 : Tree 11 := .split 2 0x95a891a8 1 8 (161374410411196) box17503_8_gram794 box17503_8_gram797
private theorem box17503_8_gram793_checked : box17503_8_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram791_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram793_run box17503_8_gram793_left_eq box17503_8_gram793_right_eq box17503_8_gram794_checked box17503_8_gram797_checked

def box17503_8_gram791 : Tree 11 := .split 18 0x9543504354a153a8519895a193814381a371a941903191a8519891a451a484a140a1a081 8 10 (-109726581454584) box17503_8_gram792 box17503_8_gram793
private theorem box17503_8_gram791_checked : box17503_8_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram777_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram791_run box17503_8_gram791_left_eq box17503_8_gram791_right_eq box17503_8_gram792_checked box17503_8_gram793_checked

def box17503_8_gram777 : Tree 11 := .split 2 0x93818031 1 10 (134972278045933) box17503_8_gram778 box17503_8_gram791
private theorem box17503_8_gram777_checked : box17503_8_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram776_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram777_run box17503_8_gram777_left_eq box17503_8_gram777_right_eq box17503_8_gram778_checked box17503_8_gram791_checked

private def box17503_8_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram776_right.bind (run row17503Orientation.signs 8 0x519895a39381a941a31053a891a8a381a081))).map Grid.toRows)
private def box17503_8_gram798_run0 : Option (Grid 11) := box17503_8_gram798_run0Rows.map Grid.ofRows
private theorem box17503_8_gram798_run0_eq : (box17503_8_gram776_right.bind (run row17503Orientation.signs 8 0x519895a39381a941a31053a891a8a381a081)) = box17503_8_gram798_run0 := by decide +kernel

private def box17503_8_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram798_run0.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_8_gram798_run8 : Option (Grid 11) := box17503_8_gram798_run8Rows.map Grid.ofRows
private theorem box17503_8_gram798_run8_eq : (box17503_8_gram798_run0.bind (run row17503Orientation.signs 1 0x5198)) = box17503_8_gram798_run8 := by decide +kernel

private theorem box17503_8_gram798_run : box17503_8_gram776_right.bind (run row17503Orientation.signs 9 0x519895a39381a941a31053a891a8a381a081) = box17503_8_gram798_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x519895a39381a941a31053a891a8a381a081 box17503_8_gram798_run0_eq (box17503_8_gram798_run8_eq)

private def box17503_8_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram798_run8 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram798_left : Option (Grid 11) := box17503_8_gram798_leftRows.map Grid.ofRows
private theorem box17503_8_gram798_left_eq : splitChild? row17503Orientation.signs box17503_8_gram798_run8 0 0 1 10 (134972278045933) false = box17503_8_gram798_left := by decide +kernel

private def box17503_8_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram798_run8 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram798_right : Option (Grid 11) := box17503_8_gram798_rightRows.map Grid.ofRows
private theorem box17503_8_gram798_right_eq : splitChild? row17503Orientation.signs box17503_8_gram798_run8 0 0 1 10 (134972278045933) true = box17503_8_gram798_right := by decide +kernel

private def box17503_8_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram798_left.bind (run row17503Orientation.signs 3 0x64a987a1a941))).map Grid.toRows)
private def box17503_8_gram799_run0 : Option (Grid 11) := box17503_8_gram799_run0Rows.map Grid.ofRows
private theorem box17503_8_gram799_run0_eq : (box17503_8_gram798_left.bind (run row17503Orientation.signs 3 0x64a987a1a941)) = box17503_8_gram799_run0 := by decide +kernel

private theorem box17503_8_gram799_run : box17503_8_gram798_left.bind (run row17503Orientation.signs 3 0x64a987a1a941) = box17503_8_gram799_run0 :=
  box17503_8_gram799_run0_eq

private def box17503_8_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram799_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram799_left : Option (Grid 11) := box17503_8_gram799_leftRows.map Grid.ofRows
private theorem box17503_8_gram799_left_eq : splitChild? row17503Orientation.signs box17503_8_gram799_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram799_left := by decide +kernel

private def box17503_8_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram799_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram799_right : Option (Grid 11) := box17503_8_gram799_rightRows.map Grid.ofRows
private theorem box17503_8_gram799_right_eq : splitChild? row17503Orientation.signs box17503_8_gram799_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram799_right := by decide +kernel

private def box17503_8_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram799_left.bind (run row17503Orientation.signs 8 0x615454a3a372617272614351a251725165212130321061a953a832a882a5619454a1a251a94121a0a310a21075a891a851a8a28587a1a081))).map Grid.toRows)
private def box17503_8_gram800_run0 : Option (Grid 11) := box17503_8_gram800_run0Rows.map Grid.ofRows
private theorem box17503_8_gram800_run0_eq : (box17503_8_gram799_left.bind (run row17503Orientation.signs 8 0x615454a3a372617272614351a251725165212130321061a953a832a882a5619454a1a251a94121a0a310a21075a891a851a8a28587a1a081)) = box17503_8_gram800_run0 := by decide +kernel

private def box17503_8_gram800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram800_run0.bind (run row17503Orientation.signs 8 0x615454a3a372617272614351a251725165212130321061a953a832a882a5619454a1a251a94121a0))).map Grid.toRows)
private def box17503_8_gram800_run8 : Option (Grid 11) := box17503_8_gram800_run8Rows.map Grid.ofRows
private theorem box17503_8_gram800_run8_eq : (box17503_8_gram800_run0.bind (run row17503Orientation.signs 8 0x615454a3a372617272614351a251725165212130321061a953a832a882a5619454a1a251a94121a0)) = box17503_8_gram800_run8 := by decide +kernel

private def box17503_8_gram800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram800_run8.bind (run row17503Orientation.signs 8 0x615454a3a372617272614351a251725165212130321061a9))).map Grid.toRows)
private def box17503_8_gram800_run16 : Option (Grid 11) := box17503_8_gram800_run16Rows.map Grid.ofRows
private theorem box17503_8_gram800_run16_eq : (box17503_8_gram800_run8.bind (run row17503Orientation.signs 8 0x615454a3a372617272614351a251725165212130321061a9)) = box17503_8_gram800_run16 := by decide +kernel

private def box17503_8_gram800_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram800_run16.bind (run row17503Orientation.signs 4 0x615454a3a3726172))).map Grid.toRows)
private def box17503_8_gram800_run24 : Option (Grid 11) := box17503_8_gram800_run24Rows.map Grid.ofRows
private theorem box17503_8_gram800_run24_eq : (box17503_8_gram800_run16.bind (run row17503Orientation.signs 4 0x615454a3a3726172)) = box17503_8_gram800_run24 := by decide +kernel

private theorem box17503_8_gram800_run : box17503_8_gram799_left.bind (run row17503Orientation.signs 28 0x615454a3a372617272614351a251725165212130321061a953a832a882a5619454a1a251a94121a0a310a21075a891a851a8a28587a1a081) = box17503_8_gram800_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x615454a3a372617272614351a251725165212130321061a953a832a882a5619454a1a251a94121a0a310a21075a891a851a8a28587a1a081 box17503_8_gram800_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x615454a3a372617272614351a251725165212130321061a953a832a882a5619454a1a251a94121a0 box17503_8_gram800_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x615454a3a372617272614351a251725165212130321061a9 box17503_8_gram800_run16_eq (box17503_8_gram800_run24_eq)))

def box17503_8_gram800 : Tree 11 := .close 28 0x615454a3a372617272614351a251725165212130321061a953a832a882a5619454a1a251a94121a0a310a21075a891a851a8a28587a1a081
private theorem box17503_8_gram800_checked : box17503_8_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram799_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram800_run (by decide +kernel)

private def box17503_8_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram799_right.bind (run row17503Orientation.signs 8 0x6194435164a995a854a1a94153a891a8))).map Grid.toRows)
private def box17503_8_gram801_run0 : Option (Grid 11) := box17503_8_gram801_run0Rows.map Grid.ofRows
private theorem box17503_8_gram801_run0_eq : (box17503_8_gram799_right.bind (run row17503Orientation.signs 8 0x6194435164a995a854a1a94153a891a8)) = box17503_8_gram801_run0 := by decide +kernel

private theorem box17503_8_gram801_run : box17503_8_gram799_right.bind (run row17503Orientation.signs 8 0x6194435164a995a854a1a94153a891a8) = box17503_8_gram801_run0 :=
  box17503_8_gram801_run0_eq

private def box17503_8_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram801_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram801_left : Option (Grid 11) := box17503_8_gram801_leftRows.map Grid.ofRows
private theorem box17503_8_gram801_left_eq : splitChild? row17503Orientation.signs box17503_8_gram801_run0 0 0 1 8 (185849149819938) false = box17503_8_gram801_left := by decide +kernel

private def box17503_8_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram801_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram801_right : Option (Grid 11) := box17503_8_gram801_rightRows.map Grid.ofRows
private theorem box17503_8_gram801_right_eq : splitChild? row17503Orientation.signs box17503_8_gram801_run0 0 0 1 8 (185849149819938) true = box17503_8_gram801_right := by decide +kernel

private def box17503_8_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram801_left.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a25150314031215053a850a8659851987183504387a184a140a1a3819381a08186718031))).map Grid.toRows)
private def box17503_8_gram802_run0 : Option (Grid 11) := box17503_8_gram802_run0Rows.map Grid.ofRows
private theorem box17503_8_gram802_run0_eq : (box17503_8_gram801_left.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a25150314031215053a850a8659851987183504387a184a140a1a3819381a08186718031)) = box17503_8_gram802_run0 := by decide +kernel

private def box17503_8_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram802_run0.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a25150314031215053a850a86598519871835043))).map Grid.toRows)
private def box17503_8_gram802_run8 : Option (Grid 11) := box17503_8_gram802_run8Rows.map Grid.ofRows
private theorem box17503_8_gram802_run8_eq : (box17503_8_gram802_run0.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a25150314031215053a850a86598519871835043)) = box17503_8_gram802_run8 := by decide +kernel

private def box17503_8_gram802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram802_run8.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031))).map Grid.toRows)
private def box17503_8_gram802_run16 : Option (Grid 11) := box17503_8_gram802_run16Rows.map Grid.ofRows
private theorem box17503_8_gram802_run16_eq : (box17503_8_gram802_run8.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031)) = box17503_8_gram802_run16 := by decide +kernel

private def box17503_8_gram802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram802_run16.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a25172516480213061203210))).map Grid.toRows)
private def box17503_8_gram802_run24 : Option (Grid 11) := box17503_8_gram802_run24Rows.map Grid.ofRows
private theorem box17503_8_gram802_run24_eq : (box17503_8_gram802_run16.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a25172516480213061203210)) = box17503_8_gram802_run24 := by decide +kernel

private def box17503_8_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram802_run24.bind (run row17503Orientation.signs 7 0x312032a821768295a28561946152))).map Grid.toRows)
private def box17503_8_gram802_run32 : Option (Grid 11) := box17503_8_gram802_run32Rows.map Grid.ofRows
private theorem box17503_8_gram802_run32_eq : (box17503_8_gram802_run24.bind (run row17503Orientation.signs 7 0x312032a821768295a28561946152)) = box17503_8_gram802_run32 := by decide +kernel

private theorem box17503_8_gram802_run : box17503_8_gram801_left.bind (run row17503Orientation.signs 39 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a25150314031215053a850a8659851987183504387a184a140a1a3819381a08186718031) = box17503_8_gram802_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a25150314031215053a850a8659851987183504387a184a140a1a3819381a08186718031 box17503_8_gram802_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a25150314031215053a850a86598519871835043 box17503_8_gram802_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031 box17503_8_gram802_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a821768295a2856194615292a16571a25172516480213061203210 box17503_8_gram802_run24_eq (box17503_8_gram802_run32_eq))))

def box17503_8_gram802 : Tree 11 := .close 39 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a25150314031215053a850a8659851987183504387a184a140a1a3819381a08186718031
private theorem box17503_8_gram802_checked : box17503_8_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram801_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram802_run (by decide +kernel)

private def box17503_8_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram801_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a251a94121a0a21091a851a8a381a081))).map Grid.toRows)
private def box17503_8_gram803_run0 : Option (Grid 11) := box17503_8_gram803_run0Rows.map Grid.ofRows
private theorem box17503_8_gram803_run0_eq : (box17503_8_gram801_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a251a94121a0a21091a851a8a381a081)) = box17503_8_gram803_run0 := by decide +kernel

private def box17503_8_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram803_run0.bind (run row17503Orientation.signs 4 0x321021a932a882a5))).map Grid.toRows)
private def box17503_8_gram803_run8 : Option (Grid 11) := box17503_8_gram803_run8Rows.map Grid.ofRows
private theorem box17503_8_gram803_run8_eq : (box17503_8_gram803_run0.bind (run row17503Orientation.signs 4 0x321021a932a882a5)) = box17503_8_gram803_run8 := by decide +kernel

private theorem box17503_8_gram803_run : box17503_8_gram801_right.bind (run row17503Orientation.signs 12 0x321021a932a882a5a251a94121a0a21091a851a8a381a081) = box17503_8_gram803_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321021a932a882a5a251a94121a0a21091a851a8a381a081 box17503_8_gram803_run0_eq (box17503_8_gram803_run8_eq)

def box17503_8_gram803 : Tree 11 := .close 12 0x321021a932a882a5a251a94121a0a21091a851a8a381a081
private theorem box17503_8_gram803_checked : box17503_8_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram801_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram803_run (by decide +kernel)

def box17503_8_gram801 : Tree 11 := .split 8 0x6194435164a995a854a1a94153a891a8 1 8 (185849149819938) box17503_8_gram802 box17503_8_gram803
private theorem box17503_8_gram801_checked : box17503_8_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram799_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram801_run box17503_8_gram801_left_eq box17503_8_gram801_right_eq box17503_8_gram802_checked box17503_8_gram803_checked

def box17503_8_gram799 : Tree 11 := .split 3 0x64a987a1a941 8 10 (-109726581454584) box17503_8_gram800 box17503_8_gram801
private theorem box17503_8_gram799_checked : box17503_8_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram798_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram799_run box17503_8_gram799_left_eq box17503_8_gram799_right_eq box17503_8_gram800_checked box17503_8_gram801_checked

private def box17503_8_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram798_right.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381a251a94121a0a310a21064a995a875a853a891a891a451a487a1a381a081a941))).map Grid.toRows)
private def box17503_8_gram804_run0 : Option (Grid 11) := box17503_8_gram804_run0Rows.map Grid.ofRows
private theorem box17503_8_gram804_run0_eq : (box17503_8_gram798_right.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381a251a94121a0a310a21064a995a875a853a891a891a451a487a1a381a081a941)) = box17503_8_gram804_run0 := by decide +kernel

private def box17503_8_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram804_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381a251a94121a0a310a21064a995a875a8))).map Grid.toRows)
private def box17503_8_gram804_run8 : Option (Grid 11) := box17503_8_gram804_run8Rows.map Grid.ofRows
private theorem box17503_8_gram804_run8_eq : (box17503_8_gram804_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381a251a94121a0a310a21064a995a875a8)) = box17503_8_gram804_run8 := by decide +kernel

private def box17503_8_gram804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram804_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381))).map Grid.toRows)
private def box17503_8_gram804_run16 : Option (Grid 11) := box17503_8_gram804_run16Rows.map Grid.ofRows
private theorem box17503_8_gram804_run16_eq : (box17503_8_gram804_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381)) = box17503_8_gram804_run16 := by decide +kernel

private def box17503_8_gram804_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram804_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a25172519031503165215021))).map Grid.toRows)
private def box17503_8_gram804_run24 : Option (Grid 11) := box17503_8_gram804_run24Rows.map Grid.ofRows
private theorem box17503_8_gram804_run24_eq : (box17503_8_gram804_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a25172519031503165215021)) = box17503_8_gram804_run24 := by decide +kernel

private def box17503_8_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram804_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a271))).map Grid.toRows)
private def box17503_8_gram804_run32 : Option (Grid 11) := box17503_8_gram804_run32Rows.map Grid.ofRows
private theorem box17503_8_gram804_run32_eq : (box17503_8_gram804_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a271)) = box17503_8_gram804_run32 := by decide +kernel

private def box17503_8_gram804_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram804_run32.bind (run row17503Orientation.signs 1 0x6073))).map Grid.toRows)
private def box17503_8_gram804_run40 : Option (Grid 11) := box17503_8_gram804_run40Rows.map Grid.ofRows
private theorem box17503_8_gram804_run40_eq : (box17503_8_gram804_run32.bind (run row17503Orientation.signs 1 0x6073)) = box17503_8_gram804_run40 := by decide +kernel

private theorem box17503_8_gram804_run : box17503_8_gram798_right.bind (run row17503Orientation.signs 41 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381a251a94121a0a310a21064a995a875a853a891a891a451a487a1a381a081a941) = box17503_8_gram804_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381a251a94121a0a310a21064a995a875a853a891a891a451a487a1a381a081a941 box17503_8_gram804_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381a251a94121a0a310a21064a995a875a8 box17503_8_gram804_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381 box17503_8_gram804_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x60737092609297629052605292a16571a27172616351a25172519031503165215021 box17503_8_gram804_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x60737092609297629052605292a16571a271 box17503_8_gram804_run32_eq (box17503_8_gram804_run40_eq)))))

def box17503_8_gram804 : Tree 11 := .close 41 0x60737092609297629052605292a16571a27172616351a251725190315031652150212130321061a932a8519882a561949381a251a94121a0a310a21064a995a875a853a891a891a451a487a1a381a081a941
private theorem box17503_8_gram804_checked : box17503_8_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram798_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram804_run (by decide +kernel)

def box17503_8_gram798 : Tree 11 := .split 9 0x519895a39381a941a31053a891a8a381a081 1 10 (134972278045933) box17503_8_gram799 box17503_8_gram804
private theorem box17503_8_gram798_checked : box17503_8_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram776_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram798_run box17503_8_gram798_left_eq box17503_8_gram798_right_eq box17503_8_gram799_checked box17503_8_gram804_checked

def box17503_8_gram776 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram777 box17503_8_gram798
theorem box17503_8_gram776_checked : box17503_8_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram770_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram776_run box17503_8_gram776_left_eq box17503_8_gram776_right_eq box17503_8_gram777_checked box17503_8_gram798_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
