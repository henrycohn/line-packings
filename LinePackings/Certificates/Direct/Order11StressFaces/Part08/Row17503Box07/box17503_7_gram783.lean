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
private theorem box17503_7_gram783_run : box17503_7_gram765_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram765_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram765_right

private def box17503_7_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram765_right 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram783_left : Option (Grid 11) := box17503_7_gram783_leftRows.map Grid.ofRows
private theorem box17503_7_gram783_left_eq : splitChild? row17503Orientation.signs box17503_7_gram765_right 0 0 1 8 (123978338667382) false = box17503_7_gram783_left := by decide +kernel

private def box17503_7_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram765_right 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram783_right : Option (Grid 11) := box17503_7_gram783_rightRows.map Grid.ofRows
private theorem box17503_7_gram783_right_eq : splitChild? row17503Orientation.signs box17503_7_gram765_right 0 0 1 8 (123978338667382) true = box17503_7_gram783_right := by decide +kernel

private def box17503_7_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram783_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram784_run0 : Option (Grid 11) := box17503_7_gram784_run0Rows.map Grid.ofRows
private theorem box17503_7_gram784_run0_eq : (box17503_7_gram783_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram784_run0 := by decide +kernel

private theorem box17503_7_gram784_run : box17503_7_gram783_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram784_run0 :=
  box17503_7_gram784_run0_eq

private def box17503_7_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram784_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram784_left : Option (Grid 11) := box17503_7_gram784_leftRows.map Grid.ofRows
private theorem box17503_7_gram784_left_eq : splitChild? row17503Orientation.signs box17503_7_gram784_run0 0 0 1 10 (159642561373885) false = box17503_7_gram784_left := by decide +kernel

private def box17503_7_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram784_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram784_right : Option (Grid 11) := box17503_7_gram784_rightRows.map Grid.ofRows
private theorem box17503_7_gram784_right_eq : splitChild? row17503Orientation.signs box17503_7_gram784_run0 0 0 1 10 (159642561373885) true = box17503_7_gram784_right := by decide +kernel

private def box17503_7_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram784_left.bind (run row17503Orientation.signs 8 0xa98191a451a4a041a9819381438191a484a1))).map Grid.toRows)
private def box17503_7_gram785_run0 : Option (Grid 11) := box17503_7_gram785_run0Rows.map Grid.ofRows
private theorem box17503_7_gram785_run0_eq : (box17503_7_gram784_left.bind (run row17503Orientation.signs 8 0xa98191a451a4a041a9819381438191a484a1)) = box17503_7_gram785_run0 := by decide +kernel

private def box17503_7_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram785_run0.bind (run row17503Orientation.signs 1 0xa981))).map Grid.toRows)
private def box17503_7_gram785_run8 : Option (Grid 11) := box17503_7_gram785_run8Rows.map Grid.ofRows
private theorem box17503_7_gram785_run8_eq : (box17503_7_gram785_run0.bind (run row17503Orientation.signs 1 0xa981)) = box17503_7_gram785_run8 := by decide +kernel

private theorem box17503_7_gram785_run : box17503_7_gram784_left.bind (run row17503Orientation.signs 9 0xa98191a451a4a041a9819381438191a484a1) = box17503_7_gram785_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa98191a451a4a041a9819381438191a484a1 box17503_7_gram785_run0_eq (box17503_7_gram785_run8_eq)

private def box17503_7_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram785_run8 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram785_left : Option (Grid 11) := box17503_7_gram785_leftRows.map Grid.ofRows
private theorem box17503_7_gram785_left_eq : splitChild? row17503Orientation.signs box17503_7_gram785_run8 0 0 8 10 (-108957103927982) false = box17503_7_gram785_left := by decide +kernel

private def box17503_7_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram785_run8 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram785_right : Option (Grid 11) := box17503_7_gram785_rightRows.map Grid.ofRows
private theorem box17503_7_gram785_right_eq : splitChild? row17503Orientation.signs box17503_7_gram785_run8 0 0 8 10 (-108957103927982) true = box17503_7_gram785_right := by decide +kernel

private def box17503_7_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram785_left.bind (run row17503Orientation.signs 3 0x903191a882a5))).map Grid.toRows)
private def box17503_7_gram786_run0 : Option (Grid 11) := box17503_7_gram786_run0Rows.map Grid.ofRows
private theorem box17503_7_gram786_run0_eq : (box17503_7_gram785_left.bind (run row17503Orientation.signs 3 0x903191a882a5)) = box17503_7_gram786_run0 := by decide +kernel

private theorem box17503_7_gram786_run : box17503_7_gram785_left.bind (run row17503Orientation.signs 3 0x903191a882a5) = box17503_7_gram786_run0 :=
  box17503_7_gram786_run0_eq

private def box17503_7_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram786_run0 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram786_left : Option (Grid 11) := box17503_7_gram786_leftRows.map Grid.ofRows
private theorem box17503_7_gram786_left_eq : splitChild? row17503Orientation.signs box17503_7_gram786_run0 0 0 1 8 (111698619368893) false = box17503_7_gram786_left := by decide +kernel

private def box17503_7_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram786_run0 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram786_right : Option (Grid 11) := box17503_7_gram786_rightRows.map Grid.ofRows
private theorem box17503_7_gram786_right_eq : splitChild? row17503Orientation.signs box17503_7_gram786_run0 0 0 1 8 (111698619368893) true = box17503_7_gram786_right := by decide +kernel

private def box17503_7_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram786_left.bind (run row17503Orientation.signs 8 0xa092905292a12180a920a2859285a94395439062605254a19381438182a0a250215053a851a850a884a1a381a08190818031))).map Grid.toRows)
private def box17503_7_gram787_run0 : Option (Grid 11) := box17503_7_gram787_run0Rows.map Grid.ofRows
private theorem box17503_7_gram787_run0_eq : (box17503_7_gram786_left.bind (run row17503Orientation.signs 8 0xa092905292a12180a920a2859285a94395439062605254a19381438182a0a250215053a851a850a884a1a381a08190818031)) = box17503_7_gram787_run0 := by decide +kernel

private def box17503_7_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram787_run0.bind (run row17503Orientation.signs 8 0xa092905292a12180a920a2859285a94395439062605254a19381438182a0a2502150))).map Grid.toRows)
private def box17503_7_gram787_run8 : Option (Grid 11) := box17503_7_gram787_run8Rows.map Grid.ofRows
private theorem box17503_7_gram787_run8_eq : (box17503_7_gram787_run0.bind (run row17503Orientation.signs 8 0xa092905292a12180a920a2859285a94395439062605254a19381438182a0a2502150)) = box17503_7_gram787_run8 := by decide +kernel

private def box17503_7_gram787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram787_run8.bind (run row17503Orientation.signs 8 0xa092905292a12180a920a2859285a9439543))).map Grid.toRows)
private def box17503_7_gram787_run16 : Option (Grid 11) := box17503_7_gram787_run16Rows.map Grid.ofRows
private theorem box17503_7_gram787_run16_eq : (box17503_7_gram787_run8.bind (run row17503Orientation.signs 8 0xa092905292a12180a920a2859285a9439543)) = box17503_7_gram787_run16 := by decide +kernel

private def box17503_7_gram787_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram787_run16.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_7_gram787_run24 : Option (Grid 11) := box17503_7_gram787_run24Rows.map Grid.ofRows
private theorem box17503_7_gram787_run24_eq : (box17503_7_gram787_run16.bind (run row17503Orientation.signs 1 0xa092)) = box17503_7_gram787_run24 := by decide +kernel

private theorem box17503_7_gram787_run : box17503_7_gram786_left.bind (run row17503Orientation.signs 25 0xa092905292a12180a920a2859285a94395439062605254a19381438182a0a250215053a851a850a884a1a381a08190818031) = box17503_7_gram787_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa092905292a12180a920a2859285a94395439062605254a19381438182a0a250215053a851a850a884a1a381a08190818031 box17503_7_gram787_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa092905292a12180a920a2859285a94395439062605254a19381438182a0a2502150 box17503_7_gram787_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa092905292a12180a920a2859285a9439543 box17503_7_gram787_run16_eq (box17503_7_gram787_run24_eq)))

def box17503_7_gram787 : Tree 11 := .close 25 0xa092905292a12180a920a2859285a94395439062605254a19381438182a0a250215053a851a850a884a1a381a08190818031
private theorem box17503_7_gram787_checked : box17503_7_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram786_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram787_run (by decide +kernel)

private def box17503_7_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram786_right.bind (run row17503Orientation.signs 8 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a19381438182a02180a250215053a891a851a850a884a1a981a381a08140818031))).map Grid.toRows)
private def box17503_7_gram788_run0 : Option (Grid 11) := box17503_7_gram788_run0Rows.map Grid.ofRows
private theorem box17503_7_gram788_run0_eq : (box17503_7_gram786_right.bind (run row17503Orientation.signs 8 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a19381438182a02180a250215053a891a851a850a884a1a981a381a08140818031)) = box17503_7_gram788_run0 := by decide +kernel

private def box17503_7_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram788_run0.bind (run row17503Orientation.signs 8 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a19381438182a02180a250215053a891a8))).map Grid.toRows)
private def box17503_7_gram788_run8 : Option (Grid 11) := box17503_7_gram788_run8Rows.map Grid.ofRows
private theorem box17503_7_gram788_run8_eq : (box17503_7_gram788_run0.bind (run row17503Orientation.signs 8 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a19381438182a02180a250215053a891a8)) = box17503_7_gram788_run8 := by decide +kernel

private def box17503_7_gram788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram788_run8.bind (run row17503Orientation.signs 8 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a1))).map Grid.toRows)
private def box17503_7_gram788_run16 : Option (Grid 11) := box17503_7_gram788_run16Rows.map Grid.ofRows
private theorem box17503_7_gram788_run16_eq : (box17503_7_gram788_run8.bind (run row17503Orientation.signs 8 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a1)) = box17503_7_gram788_run16 := by decide +kernel

private def box17503_7_gram788_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram788_run16.bind (run row17503Orientation.signs 8 0x8064645386926592609292a1908163802130321032a921a9))).map Grid.toRows)
private def box17503_7_gram788_run24 : Option (Grid 11) := box17503_7_gram788_run24Rows.map Grid.ofRows
private theorem box17503_7_gram788_run24_eq : (box17503_7_gram788_run16.bind (run row17503Orientation.signs 8 0x8064645386926592609292a1908163802130321032a921a9)) = box17503_7_gram788_run24 := by decide +kernel

private def box17503_7_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram788_run24.bind (run row17503Orientation.signs 4 0x8064645386926592))).map Grid.toRows)
private def box17503_7_gram788_run32 : Option (Grid 11) := box17503_7_gram788_run32Rows.map Grid.ofRows
private theorem box17503_7_gram788_run32_eq : (box17503_7_gram788_run24.bind (run row17503Orientation.signs 4 0x8064645386926592)) = box17503_7_gram788_run32 := by decide +kernel

private theorem box17503_7_gram788_run : box17503_7_gram786_right.bind (run row17503Orientation.signs 36 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a19381438182a02180a250215053a891a851a850a884a1a981a381a08140818031) = box17503_7_gram788_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a19381438182a02180a250215053a891a851a850a884a1a981a381a08140818031 box17503_7_gram788_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a19381438182a02180a250215053a891a8 box17503_7_gram788_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a1 box17503_7_gram788_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8064645386926592609292a1908163802130321032a921a9 box17503_7_gram788_run24_eq (box17503_7_gram788_run32_eq))))

def box17503_7_gram788 : Tree 11 := .close 36 0x8064645386926592609292a1908163802130321032a921a9a28591a4a94395439062605254a192a19381438182a02180a250215053a891a851a850a884a1a981a381a08140818031
private theorem box17503_7_gram788_checked : box17503_7_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram786_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram788_run (by decide +kernel)

def box17503_7_gram786 : Tree 11 := .split 3 0x903191a882a5 1 8 (111698619368893) box17503_7_gram787 box17503_7_gram788
private theorem box17503_7_gram786_checked : box17503_7_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram785_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram786_run box17503_7_gram786_left_eq box17503_7_gram786_right_eq box17503_7_gram787_checked box17503_7_gram788_checked

private def box17503_7_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram785_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14081a25153a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_7_gram789_run0 : Option (Grid 11) := box17503_7_gram789_run0Rows.map Grid.ofRows
private theorem box17503_7_gram789_run0_eq : (box17503_7_gram785_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14081a25153a851a850a884a1a381a081)) = box17503_7_gram789_run0 := by decide +kernel

private def box17503_7_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram789_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a1))).map Grid.toRows)
private def box17503_7_gram789_run8 : Option (Grid 11) := box17503_7_gram789_run8Rows.map Grid.ofRows
private theorem box17503_7_gram789_run8_eq : (box17503_7_gram789_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a1)) = box17503_7_gram789_run8 := by decide +kernel

private def box17503_7_gram789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram789_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9419031))).map Grid.toRows)
private def box17503_7_gram789_run16 : Option (Grid 11) := box17503_7_gram789_run16Rows.map Grid.ofRows
private theorem box17503_7_gram789_run16_eq : (box17503_7_gram789_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9419031)) = box17503_7_gram789_run16 := by decide +kernel

private theorem box17503_7_gram789_run : box17503_7_gram785_right.bind (run row17503Orientation.signs 22 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14081a25153a851a850a884a1a381a081) = box17503_7_gram789_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14081a25153a851a850a884a1a381a081 box17503_7_gram789_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a1 box17503_7_gram789_run8_eq (box17503_7_gram789_run16_eq))

def box17503_7_gram789 : Tree 11 := .close 22 0x809490a2905292a1a941903191a221a0a28582a0a28582a0954354a14081a25153a851a850a884a1a381a081
private theorem box17503_7_gram789_checked : box17503_7_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram785_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram789_run (by decide +kernel)

def box17503_7_gram785 : Tree 11 := .split 9 0xa98191a451a4a041a9819381438191a484a1 8 10 (-108957103927982) box17503_7_gram786 box17503_7_gram789
private theorem box17503_7_gram785_checked : box17503_7_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram784_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram785_run box17503_7_gram785_left_eq box17503_7_gram785_right_eq box17503_7_gram786_checked box17503_7_gram789_checked

private def box17503_7_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram784_right.bind (run row17503Orientation.signs 8 0x903191a451a4504354a1a98193814381408153a891a851a891a451a484a1a381a031))).map Grid.toRows)
private def box17503_7_gram790_run0 : Option (Grid 11) := box17503_7_gram790_run0Rows.map Grid.ofRows
private theorem box17503_7_gram790_run0_eq : (box17503_7_gram784_right.bind (run row17503Orientation.signs 8 0x903191a451a4504354a1a98193814381408153a891a851a891a451a484a1a381a031)) = box17503_7_gram790_run0 := by decide +kernel

private def box17503_7_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram790_run0.bind (run row17503Orientation.signs 8 0x903191a451a4504354a1a981938143814081))).map Grid.toRows)
private def box17503_7_gram790_run8 : Option (Grid 11) := box17503_7_gram790_run8Rows.map Grid.ofRows
private theorem box17503_7_gram790_run8_eq : (box17503_7_gram790_run0.bind (run row17503Orientation.signs 8 0x903191a451a4504354a1a981938143814081)) = box17503_7_gram790_run8 := by decide +kernel

private def box17503_7_gram790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram790_run8.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_7_gram790_run16 : Option (Grid 11) := box17503_7_gram790_run16Rows.map Grid.ofRows
private theorem box17503_7_gram790_run16_eq : (box17503_7_gram790_run8.bind (run row17503Orientation.signs 1 0x9031)) = box17503_7_gram790_run16 := by decide +kernel

private theorem box17503_7_gram790_run : box17503_7_gram784_right.bind (run row17503Orientation.signs 17 0x903191a451a4504354a1a98193814381408153a891a851a891a451a484a1a381a031) = box17503_7_gram790_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x903191a451a4504354a1a98193814381408153a891a851a891a451a484a1a381a031 box17503_7_gram790_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x903191a451a4504354a1a981938143814081 box17503_7_gram790_run8_eq (box17503_7_gram790_run16_eq))

private def box17503_7_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram790_run16 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram790_left : Option (Grid 11) := box17503_7_gram790_leftRows.map Grid.ofRows
private theorem box17503_7_gram790_left_eq : splitChild? row17503Orientation.signs box17503_7_gram790_run16 0 0 8 10 (-108957103927982) false = box17503_7_gram790_left := by decide +kernel

private def box17503_7_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram790_run16 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram790_right : Option (Grid 11) := box17503_7_gram790_rightRows.map Grid.ofRows
private theorem box17503_7_gram790_right_eq : splitChild? row17503Orientation.signs box17503_7_gram790_run16 0 0 8 10 (-108957103927982) true = box17503_7_gram790_right := by decide +kernel

private def box17503_7_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram790_left.bind (run row17503Orientation.signs 2 0x91a882a5))).map Grid.toRows)
private def box17503_7_gram791_run0 : Option (Grid 11) := box17503_7_gram791_run0Rows.map Grid.ofRows
private theorem box17503_7_gram791_run0_eq : (box17503_7_gram790_left.bind (run row17503Orientation.signs 2 0x91a882a5)) = box17503_7_gram791_run0 := by decide +kernel

private theorem box17503_7_gram791_run : box17503_7_gram790_left.bind (run row17503Orientation.signs 2 0x91a882a5) = box17503_7_gram791_run0 :=
  box17503_7_gram791_run0_eq

private def box17503_7_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram791_run0 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram791_left : Option (Grid 11) := box17503_7_gram791_leftRows.map Grid.ofRows
private theorem box17503_7_gram791_left_eq : splitChild? row17503Orientation.signs box17503_7_gram791_run0 0 0 1 8 (111698619368893) false = box17503_7_gram791_left := by decide +kernel

private def box17503_7_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram791_run0 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram791_right : Option (Grid 11) := box17503_7_gram791_rightRows.map Grid.ofRows
private theorem box17503_7_gram791_right_eq : splitChild? row17503Orientation.signs box17503_7_gram791_run0 0 0 1 8 (111698619368893) true = box17503_7_gram791_right := by decide +kernel

private def box17503_7_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram791_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a25093a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram792_run0 : Option (Grid 11) := box17503_7_gram792_run0Rows.map Grid.ofRows
private theorem box17503_7_gram792_run0_eq : (box17503_7_gram791_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a25093a850a891a484a1a981a381a0818031)) = box17503_7_gram792_run0 := by decide +kernel

private def box17503_7_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram792_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a250))).map Grid.toRows)
private def box17503_7_gram792_run8 : Option (Grid 11) := box17503_7_gram792_run8Rows.map Grid.ofRows
private theorem box17503_7_gram792_run8_eq : (box17503_7_gram792_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a0a250)) = box17503_7_gram792_run8 := by decide +kernel

private def box17503_7_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram792_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_7_gram792_run16 : Option (Grid 11) := box17503_7_gram792_run16Rows.map Grid.ofRows
private theorem box17503_7_gram792_run16_eq : (box17503_7_gram792_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_7_gram792_run16 := by decide +kernel

private theorem box17503_7_gram792_run : box17503_7_gram791_left.bind (run row17503Orientation.signs 18 0x312032a921a9a28591a4a9439381438182a0a25093a850a891a484a1a981a381a0818031) = box17503_7_gram792_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a9a28591a4a9439381438182a0a25093a850a891a484a1a981a381a0818031 box17503_7_gram792_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a28591a4a9439381438182a0a250 box17503_7_gram792_run8_eq (box17503_7_gram792_run16_eq))

def box17503_7_gram792 : Tree 11 := .close 18 0x312032a921a9a28591a4a9439381438182a0a25093a850a891a484a1a981a381a0818031
private theorem box17503_7_gram792_checked : box17503_7_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram791_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram792_run (by decide +kernel)

private def box17503_7_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram791_right.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a851a890a850a8519886a795a354a387a1a981a38193814381a081908140818031))).map Grid.toRows)
private def box17503_7_gram793_run0 : Option (Grid 11) := box17503_7_gram793_run0Rows.map Grid.ofRows
private theorem box17503_7_gram793_run0_eq : (box17503_7_gram791_right.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a851a890a850a8519886a795a354a387a1a981a38193814381a081908140818031)) = box17503_7_gram793_run0 := by decide +kernel

private def box17503_7_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram793_run0.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a851a890a850a8519886a795a354a387a1))).map Grid.toRows)
private def box17503_7_gram793_run8 : Option (Grid 11) := box17503_7_gram793_run8Rows.map Grid.ofRows
private theorem box17503_7_gram793_run8_eq : (box17503_7_gram793_run0.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a851a890a850a8519886a795a354a387a1)) = box17503_7_gram793_run8 := by decide +kernel

private def box17503_7_gram793_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram793_run8.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a8))).map Grid.toRows)
private def box17503_7_gram793_run16 : Option (Grid 11) := box17503_7_gram793_run16Rows.map Grid.ofRows
private theorem box17503_7_gram793_run16_eq : (box17503_7_gram793_run8.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a8)) = box17503_7_gram793_run16 := by decide +kernel

private def box17503_7_gram793_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram793_run16.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543))).map Grid.toRows)
private def box17503_7_gram793_run24 : Option (Grid 11) := box17503_7_gram793_run24Rows.map Grid.ofRows
private theorem box17503_7_gram793_run24_eq : (box17503_7_gram793_run16.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543)) = box17503_7_gram793_run24 := by decide +kernel

private def box17503_7_gram793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram793_run24.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a94393814381))).map Grid.toRows)
private def box17503_7_gram793_run32 : Option (Grid 11) := box17503_7_gram793_run32Rows.map Grid.ofRows
private theorem box17503_7_gram793_run32_eq : (box17503_7_gram793_run24.bind (run row17503Orientation.signs 8 0x54324321218082403240213032a9429654a392a3a2534253a94393814381)) = box17503_7_gram793_run32 := by decide +kernel

private def box17503_7_gram793_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram793_run32.bind (run row17503Orientation.signs 7 0x54324321218082403240213032a9))).map Grid.toRows)
private def box17503_7_gram793_run40 : Option (Grid 11) := box17503_7_gram793_run40Rows.map Grid.ofRows
private theorem box17503_7_gram793_run40_eq : (box17503_7_gram793_run32.bind (run row17503Orientation.signs 7 0x54324321218082403240213032a9)) = box17503_7_gram793_run40 := by decide +kernel

private theorem box17503_7_gram793_run : box17503_7_gram791_right.bind (run row17503Orientation.signs 47 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a851a890a850a8519886a795a354a387a1a981a38193814381a081908140818031) = box17503_7_gram793_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a851a890a850a8519886a795a354a387a1a981a38193814381a081908140818031 box17503_7_gram793_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a851a890a850a8519886a795a354a387a1 box17503_7_gram793_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a8 box17503_7_gram793_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543 box17503_7_gram793_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x54324321218082403240213032a9429654a392a3a2534253a94393814381 box17503_7_gram793_run32_eq (box17503_7_gram793_run40_eq)))))

def box17503_7_gram793 : Tree 11 := .close 47 0x54324321218082403240213032a9429654a392a3a2534253a943938143814081a25164803210519891a454a39543605284a14251a9418490215053a891a851a890a850a8519886a795a354a387a1a981a38193814381a081908140818031
private theorem box17503_7_gram793_checked : box17503_7_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram791_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram793_run (by decide +kernel)

def box17503_7_gram791 : Tree 11 := .split 2 0x91a882a5 1 8 (111698619368893) box17503_7_gram792 box17503_7_gram793
private theorem box17503_7_gram791_checked : box17503_7_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram790_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram791_run box17503_7_gram791_left_eq box17503_7_gram791_right_eq box17503_7_gram792_checked box17503_7_gram793_checked

private def box17503_7_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram790_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a884a1))).map Grid.toRows)
private def box17503_7_gram794_run0 : Option (Grid 11) := box17503_7_gram794_run0Rows.map Grid.ofRows
private theorem box17503_7_gram794_run0_eq : (box17503_7_gram790_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a884a1)) = box17503_7_gram794_run0 := by decide +kernel

private theorem box17503_7_gram794_run : box17503_7_gram790_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a884a1) = box17503_7_gram794_run0 :=
  box17503_7_gram794_run0_eq

private def box17503_7_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram794_run0 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram794_left : Option (Grid 11) := box17503_7_gram794_leftRows.map Grid.ofRows
private theorem box17503_7_gram794_left_eq : splitChild? row17503Orientation.signs box17503_7_gram794_run0 0 0 1 8 (111698619368893) false = box17503_7_gram794_left := by decide +kernel

private def box17503_7_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram794_run0 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram794_right : Option (Grid 11) := box17503_7_gram794_rightRows.map Grid.ofRows
private theorem box17503_7_gram794_right_eq : splitChild? row17503Orientation.signs box17503_7_gram794_run0 0 0 1 8 (111698619368893) true = box17503_7_gram794_right := by decide +kernel

private def box17503_7_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram794_left.bind (run row17503Orientation.signs 8 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a851a850a891a4a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram795_run0 : Option (Grid 11) := box17503_7_gram795_run0Rows.map Grid.ofRows
private theorem box17503_7_gram795_run0_eq : (box17503_7_gram794_left.bind (run row17503Orientation.signs 8 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a851a850a891a4a94384a1a38193814381a0818031)) = box17503_7_gram795_run0 := by decide +kernel

private def box17503_7_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram795_run0.bind (run row17503Orientation.signs 8 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a851a850a8))).map Grid.toRows)
private def box17503_7_gram795_run8 : Option (Grid 11) := box17503_7_gram795_run8Rows.map Grid.ofRows
private theorem box17503_7_gram795_run8_eq : (box17503_7_gram795_run0.bind (run row17503Orientation.signs 8 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a851a850a8)) = box17503_7_gram795_run8 := by decide +kernel

private def box17503_7_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram795_run8.bind (run row17503Orientation.signs 8 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a193814381))).map Grid.toRows)
private def box17503_7_gram795_run16 : Option (Grid 11) := box17503_7_gram795_run16Rows.map Grid.ofRows
private theorem box17503_7_gram795_run16_eq : (box17503_7_gram795_run8.bind (run row17503Orientation.signs 8 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a193814381)) = box17503_7_gram795_run16 := by decide +kernel

private def box17503_7_gram795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram795_run16.bind (run row17503Orientation.signs 8 0xa092905292a12130a920321032a921a9a985a285928591a4))).map Grid.toRows)
private def box17503_7_gram795_run24 : Option (Grid 11) := box17503_7_gram795_run24Rows.map Grid.ofRows
private theorem box17503_7_gram795_run24_eq : (box17503_7_gram795_run16.bind (run row17503Orientation.signs 8 0xa092905292a12130a920321032a921a9a985a285928591a4)) = box17503_7_gram795_run24 := by decide +kernel

private def box17503_7_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram795_run24.bind (run row17503Orientation.signs 4 0xa092905292a12130))).map Grid.toRows)
private def box17503_7_gram795_run32 : Option (Grid 11) := box17503_7_gram795_run32Rows.map Grid.ofRows
private theorem box17503_7_gram795_run32_eq : (box17503_7_gram795_run24.bind (run row17503Orientation.signs 4 0xa092905292a12130)) = box17503_7_gram795_run32 := by decide +kernel

private theorem box17503_7_gram795_run : box17503_7_gram794_left.bind (run row17503Orientation.signs 36 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a851a850a891a4a94384a1a38193814381a0818031) = box17503_7_gram795_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a851a850a891a4a94384a1a38193814381a0818031 box17503_7_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a851a850a8 box17503_7_gram795_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a193814381 box17503_7_gram795_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a12130a920321032a921a9a985a285928591a4 box17503_7_gram795_run24_eq (box17503_7_gram795_run32_eq))))

def box17503_7_gram795 : Tree 11 := .close 36 0xa092905292a12130a920321032a921a9a985a285928591a4a94395439062605254a192a1938143819081a25182a0a250215053a851a850a891a4a94384a1a38193814381a0818031
private theorem box17503_7_gram795_checked : box17503_7_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram794_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram795_run (by decide +kernel)

private def box17503_7_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram794_right.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250215095a853a891a851a850a891a4a943954384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_7_gram796_run0 : Option (Grid 11) := box17503_7_gram796_run0Rows.map Grid.ofRows
private theorem box17503_7_gram796_run0_eq : (box17503_7_gram794_right.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250215095a853a891a851a850a891a4a943954384a1a38193814381a08140818031)) = box17503_7_gram796_run0 := by decide +kernel

private def box17503_7_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram796_run0.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250215095a853a891a851a850a891a4a943))).map Grid.toRows)
private def box17503_7_gram796_run8 : Option (Grid 11) := box17503_7_gram796_run8Rows.map Grid.ofRows
private theorem box17503_7_gram796_run8_eq : (box17503_7_gram796_run0.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250215095a853a891a851a850a891a4a943)) = box17503_7_gram796_run8 := by decide +kernel

private def box17503_7_gram796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram796_run8.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250))).map Grid.toRows)
private def box17503_7_gram796_run16 : Option (Grid 11) := box17503_7_gram796_run16Rows.map Grid.ofRows
private theorem box17503_7_gram796_run16_eq : (box17503_7_gram796_run8.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250)) = box17503_7_gram796_run16 := by decide +kernel

private def box17503_7_gram796_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram796_run16.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985))).map Grid.toRows)
private def box17503_7_gram796_run24 : Option (Grid 11) := box17503_7_gram796_run24Rows.map Grid.ofRows
private theorem box17503_7_gram796_run24_eq : (box17503_7_gram796_run16.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985)) = box17503_7_gram796_run24 := by decide +kernel

private def box17503_7_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram796_run24.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081))).map Grid.toRows)
private def box17503_7_gram796_run32 : Option (Grid 11) := box17503_7_gram796_run32Rows.map Grid.ofRows
private theorem box17503_7_gram796_run32_eq : (box17503_7_gram796_run24.bind (run row17503Orientation.signs 8 0x605454a34093659253926092905292a193819081)) = box17503_7_gram796_run32 := by decide +kernel

private def box17503_7_gram796_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram796_run32.bind (run row17503Orientation.signs 2 0x605454a3))).map Grid.toRows)
private def box17503_7_gram796_run40 : Option (Grid 11) := box17503_7_gram796_run40Rows.map Grid.ofRows
private theorem box17503_7_gram796_run40_eq : (box17503_7_gram796_run32.bind (run row17503Orientation.signs 2 0x605454a3)) = box17503_7_gram796_run40 := by decide +kernel

private theorem box17503_7_gram796_run : box17503_7_gram794_right.bind (run row17503Orientation.signs 42 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250215095a853a891a851a850a891a4a943954384a1a38193814381a08140818031) = box17503_7_gram796_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250215095a853a891a851a850a891a4a943954384a1a38193814381a08140818031 box17503_7_gram796_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250215095a853a891a851a850a891a4a943 box17503_7_gram796_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250 box17503_7_gram796_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985 box17503_7_gram796_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x605454a34093659253926092905292a193819081 box17503_7_gram796_run32_eq (box17503_7_gram796_run40_eq)))))

def box17503_7_gram796 : Tree 11 := .close 42 0x605454a34093659253926092905292a193819081a3212130321032a921a995a891a8a985a28591a4a94360529381438182a0a250215095a853a891a851a850a891a4a943954384a1a38193814381a08140818031
private theorem box17503_7_gram796_checked : box17503_7_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram794_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram796_run (by decide +kernel)

def box17503_7_gram794 : Tree 11 := .split 5 0x54a153a891a851a884a1 1 8 (111698619368893) box17503_7_gram795 box17503_7_gram796
private theorem box17503_7_gram794_checked : box17503_7_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram790_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram794_run box17503_7_gram794_left_eq box17503_7_gram794_right_eq box17503_7_gram795_checked box17503_7_gram796_checked

def box17503_7_gram790 : Tree 11 := .split 17 0x903191a451a4504354a1a98193814381408153a891a851a891a451a484a1a381a031 8 10 (-108957103927982) box17503_7_gram791 box17503_7_gram794
private theorem box17503_7_gram790_checked : box17503_7_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram784_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram790_run box17503_7_gram790_left_eq box17503_7_gram790_right_eq box17503_7_gram791_checked box17503_7_gram794_checked

def box17503_7_gram784 : Tree 11 := .split 1 0x8031 1 10 (159642561373885) box17503_7_gram785 box17503_7_gram790
private theorem box17503_7_gram784_checked : box17503_7_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram783_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram784_run box17503_7_gram784_left_eq box17503_7_gram784_right_eq box17503_7_gram785_checked box17503_7_gram790_checked

private def box17503_7_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram783_right.bind (run row17503Orientation.signs 6 0x903191a4938191a8a0818031))).map Grid.toRows)
private def box17503_7_gram797_run0 : Option (Grid 11) := box17503_7_gram797_run0Rows.map Grid.ofRows
private theorem box17503_7_gram797_run0_eq : (box17503_7_gram783_right.bind (run row17503Orientation.signs 6 0x903191a4938191a8a0818031)) = box17503_7_gram797_run0 := by decide +kernel

private theorem box17503_7_gram797_run : box17503_7_gram783_right.bind (run row17503Orientation.signs 6 0x903191a4938191a8a0818031) = box17503_7_gram797_run0 :=
  box17503_7_gram797_run0_eq

private def box17503_7_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram797_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram797_left : Option (Grid 11) := box17503_7_gram797_leftRows.map Grid.ofRows
private theorem box17503_7_gram797_left_eq : splitChild? row17503Orientation.signs box17503_7_gram797_run0 0 0 1 10 (159642561373885) false = box17503_7_gram797_left := by decide +kernel

private def box17503_7_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram797_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram797_right : Option (Grid 11) := box17503_7_gram797_rightRows.map Grid.ofRows
private theorem box17503_7_gram797_right_eq : splitChild? row17503Orientation.signs box17503_7_gram797_run0 0 0 1 10 (159642561373885) true = box17503_7_gram797_right := by decide +kernel

private def box17503_7_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram797_left.bind (run row17503Orientation.signs 8 0x4381a37153a851a851a4718387a184a140a1a371))).map Grid.toRows)
private def box17503_7_gram798_run0 : Option (Grid 11) := box17503_7_gram798_run0Rows.map Grid.ofRows
private theorem box17503_7_gram798_run0_eq : (box17503_7_gram797_left.bind (run row17503Orientation.signs 8 0x4381a37153a851a851a4718387a184a140a1a371)) = box17503_7_gram798_run0 := by decide +kernel

private def box17503_7_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram798_run0.bind (run row17503Orientation.signs 2 0x4381a371))).map Grid.toRows)
private def box17503_7_gram798_run8 : Option (Grid 11) := box17503_7_gram798_run8Rows.map Grid.ofRows
private theorem box17503_7_gram798_run8_eq : (box17503_7_gram798_run0.bind (run row17503Orientation.signs 2 0x4381a371)) = box17503_7_gram798_run8 := by decide +kernel

private theorem box17503_7_gram798_run : box17503_7_gram797_left.bind (run row17503Orientation.signs 10 0x4381a37153a851a851a4718387a184a140a1a371) = box17503_7_gram798_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4381a37153a851a851a4718387a184a140a1a371 box17503_7_gram798_run0_eq (box17503_7_gram798_run8_eq)

private def box17503_7_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram798_run8 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram798_left : Option (Grid 11) := box17503_7_gram798_leftRows.map Grid.ofRows
private theorem box17503_7_gram798_left_eq : splitChild? row17503Orientation.signs box17503_7_gram798_run8 0 0 8 10 (-108957103927982) false = box17503_7_gram798_left := by decide +kernel

private def box17503_7_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram798_run8 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram798_right : Option (Grid 11) := box17503_7_gram798_rightRows.map Grid.ofRows
private theorem box17503_7_gram798_right_eq : splitChild? row17503Orientation.signs box17503_7_gram798_run8 0 0 8 10 (-108957103927982) true = box17503_7_gram798_right := by decide +kernel

private def box17503_7_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram798_left.bind (run row17503Orientation.signs 8 0x95a891a495a39381a94175a853a891a891a454a1a981a381))).map Grid.toRows)
private def box17503_7_gram799_run0 : Option (Grid 11) := box17503_7_gram799_run0Rows.map Grid.ofRows
private theorem box17503_7_gram799_run0_eq : (box17503_7_gram798_left.bind (run row17503Orientation.signs 8 0x95a891a495a39381a94175a853a891a891a454a1a981a381)) = box17503_7_gram799_run0 := by decide +kernel

private def box17503_7_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram799_run0.bind (run row17503Orientation.signs 4 0x95a891a495a39381))).map Grid.toRows)
private def box17503_7_gram799_run8 : Option (Grid 11) := box17503_7_gram799_run8Rows.map Grid.ofRows
private theorem box17503_7_gram799_run8_eq : (box17503_7_gram799_run0.bind (run row17503Orientation.signs 4 0x95a891a495a39381)) = box17503_7_gram799_run8 := by decide +kernel

private theorem box17503_7_gram799_run : box17503_7_gram798_left.bind (run row17503Orientation.signs 12 0x95a891a495a39381a94175a853a891a891a454a1a981a381) = box17503_7_gram799_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x95a891a495a39381a94175a853a891a891a454a1a981a381 box17503_7_gram799_run0_eq (box17503_7_gram799_run8_eq)

private def box17503_7_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram799_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram799_left : Option (Grid 11) := box17503_7_gram799_leftRows.map Grid.ofRows
private theorem box17503_7_gram799_left_eq : splitChild? row17503Orientation.signs box17503_7_gram799_run8 0 0 1 8 (136258057965871) false = box17503_7_gram799_left := by decide +kernel

private def box17503_7_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram799_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram799_right : Option (Grid 11) := box17503_7_gram799_rightRows.map Grid.ofRows
private theorem box17503_7_gram799_right_eq : splitChild? row17503Orientation.signs box17503_7_gram799_run8 0 0 1 8 (136258057965871) true = box17503_7_gram799_right := by decide +kernel

private def box17503_7_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram799_left.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a143814081a37153a851a850a851987183504387a184a18491a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram800_run0 : Option (Grid 11) := box17503_7_gram800_run0Rows.map Grid.ofRows
private theorem box17503_7_gram800_run0_eq : (box17503_7_gram799_left.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a143814081a37153a851a850a851987183504387a184a18491a3819381a0818031)) = box17503_7_gram800_run0 := by decide +kernel

private def box17503_7_gram800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram800_run0.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a143814081a37153a851a850a851987183))).map Grid.toRows)
private def box17503_7_gram800_run8 : Option (Grid 11) := box17503_7_gram800_run8Rows.map Grid.ofRows
private theorem box17503_7_gram800_run8_eq : (box17503_7_gram800_run0.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a143814081a37153a851a850a851987183)) = box17503_7_gram800_run8 := by decide +kernel

private def box17503_7_gram800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram800_run8.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a1))).map Grid.toRows)
private def box17503_7_gram800_run16 : Option (Grid 11) := box17503_7_gram800_run16Rows.map Grid.ofRows
private theorem box17503_7_gram800_run16_eq : (box17503_7_gram800_run8.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a1)) = box17503_7_gram800_run16 := by decide +kernel

private def box17503_7_gram800_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram800_run16.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a9))).map Grid.toRows)
private def box17503_7_gram800_run24 : Option (Grid 11) := box17503_7_gram800_run24Rows.map Grid.ofRows
private theorem box17503_7_gram800_run24_eq : (box17503_7_gram800_run16.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a9)) = box17503_7_gram800_run24 := by decide +kernel

private def box17503_7_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram800_run24.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194))).map Grid.toRows)
private def box17503_7_gram800_run32 : Option (Grid 11) := box17503_7_gram800_run32Rows.map Grid.ofRows
private theorem box17503_7_gram800_run32_eq : (box17503_7_gram800_run24.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194)) = box17503_7_gram800_run32 := by decide +kernel

private def box17503_7_gram800_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram800_run32.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a253))).map Grid.toRows)
private def box17503_7_gram800_run40 : Option (Grid 11) := box17503_7_gram800_run40Rows.map Grid.ofRows
private theorem box17503_7_gram800_run40_eq : (box17503_7_gram800_run32.bind (run row17503Orientation.signs 8 0x321032a92176619461529381657172516480213032a951986194a253)) = box17503_7_gram800_run40 := by decide +kernel

private def box17503_7_gram800_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram800_run40.bind (run row17503Orientation.signs 6 0x321032a92176619461529381))).map Grid.toRows)
private def box17503_7_gram800_run48 : Option (Grid 11) := box17503_7_gram800_run48Rows.map Grid.ofRows
private theorem box17503_7_gram800_run48_eq : (box17503_7_gram800_run40.bind (run row17503Orientation.signs 6 0x321032a92176619461529381)) = box17503_7_gram800_run48 := by decide +kernel

private theorem box17503_7_gram800_run : box17503_7_gram799_left.bind (run row17503Orientation.signs 54 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a143814081a37153a851a850a851987183504387a184a18491a3819381a0818031) = box17503_7_gram800_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a143814081a37153a851a850a851987183504387a184a18491a3819381a0818031 box17503_7_gram800_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a143814081a37153a851a850a851987183 box17503_7_gram800_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a1 box17503_7_gram800_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a9 box17503_7_gram800_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194 box17503_7_gram800_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a92176619461529381657172516480213032a951986194a253 box17503_7_gram800_run40_eq (box17503_7_gram800_run48_eq))))))

def box17503_7_gram800 : Tree 11 := .close 54 0x321032a92176619461529381657172516480213032a951986194a25360528671a94191806120321064a96194a943905292a193819081a251215064a995a8519891a4a9435043605275a154a143814081a37153a851a850a851987183504387a184a18491a3819381a0818031
private theorem box17503_7_gram800_checked : box17503_7_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram799_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram800_run (by decide +kernel)

private def box17503_7_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram799_right.bind (run row17503Orientation.signs 8 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381a251a941215064a953a891a851a850a851987183504387a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram801_run0 : Option (Grid 11) := box17503_7_gram801_run0Rows.map Grid.ofRows
private theorem box17503_7_gram801_run0_eq : (box17503_7_gram799_right.bind (run row17503Orientation.signs 8 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381a251a941215064a953a891a851a850a851987183504387a1a981a381a0818031)) = box17503_7_gram801_run0 := by decide +kernel

private def box17503_7_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram801_run0.bind (run row17503Orientation.signs 8 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381a251a941215064a953a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram801_run8 : Option (Grid 11) := box17503_7_gram801_run8Rows.map Grid.ofRows
private theorem box17503_7_gram801_run8_eq : (box17503_7_gram801_run0.bind (run row17503Orientation.signs 8 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381a251a941215064a953a891a851a850a8)) = box17503_7_gram801_run8 := by decide +kernel

private def box17503_7_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram801_run8.bind (run row17503Orientation.signs 8 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381))).map Grid.toRows)
private def box17503_7_gram801_run16 : Option (Grid 11) := box17503_7_gram801_run16Rows.map Grid.ofRows
private theorem box17503_7_gram801_run16_eq : (box17503_7_gram801_run8.bind (run row17503Orientation.signs 8 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381)) = box17503_7_gram801_run16 := by decide +kernel

private def box17503_7_gram801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram801_run16.bind (run row17503Orientation.signs 8 0x715275a17291978192717261213061203210))).map Grid.toRows)
private def box17503_7_gram801_run24 : Option (Grid 11) := box17503_7_gram801_run24Rows.map Grid.ofRows
private theorem box17503_7_gram801_run24_eq : (box17503_7_gram801_run16.bind (run row17503Orientation.signs 8 0x715275a17291978192717261213061203210)) = box17503_7_gram801_run24 := by decide +kernel

private def box17503_7_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram801_run24.bind (run row17503Orientation.signs 1 0x7152))).map Grid.toRows)
private def box17503_7_gram801_run32 : Option (Grid 11) := box17503_7_gram801_run32Rows.map Grid.ofRows
private theorem box17503_7_gram801_run32_eq : (box17503_7_gram801_run24.bind (run row17503Orientation.signs 1 0x7152)) = box17503_7_gram801_run32 := by decide +kernel

private theorem box17503_7_gram801_run : box17503_7_gram799_right.bind (run row17503Orientation.signs 33 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381a251a941215064a953a891a851a850a851987183504387a1a981a381a0818031) = box17503_7_gram801_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381a251a941215064a953a891a851a850a851987183504387a1a981a381a0818031 box17503_7_gram801_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381a251a941215064a953a891a851a850a8 box17503_7_gram801_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381 box17503_7_gram801_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x715275a17291978192717261213061203210 box17503_7_gram801_run24_eq (box17503_7_gram801_run32_eq))))

def box17503_7_gram801 : Tree 11 := .close 33 0x715275a1729197819271726121306120321032a9519891a46194a253605297a19381a251a941215064a953a891a851a850a851987183504387a1a981a381a0818031
private theorem box17503_7_gram801_checked : box17503_7_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram799_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram801_run (by decide +kernel)

def box17503_7_gram799 : Tree 11 := .split 12 0x95a891a495a39381a94175a853a891a891a454a1a981a381 1 8 (136258057965871) box17503_7_gram800 box17503_7_gram801
private theorem box17503_7_gram799_checked : box17503_7_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram798_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram799_run box17503_7_gram799_left_eq box17503_7_gram799_right_eq box17503_7_gram800_checked box17503_7_gram801_checked

private def box17503_7_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram798_right.bind (run row17503Orientation.signs 6 0x91a4a94153a891a8504354a1))).map Grid.toRows)
private def box17503_7_gram802_run0 : Option (Grid 11) := box17503_7_gram802_run0Rows.map Grid.ofRows
private theorem box17503_7_gram802_run0_eq : (box17503_7_gram798_right.bind (run row17503Orientation.signs 6 0x91a4a94153a891a8504354a1)) = box17503_7_gram802_run0 := by decide +kernel

private theorem box17503_7_gram802_run : box17503_7_gram798_right.bind (run row17503Orientation.signs 6 0x91a4a94153a891a8504354a1) = box17503_7_gram802_run0 :=
  box17503_7_gram802_run0_eq

private def box17503_7_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram802_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram802_left : Option (Grid 11) := box17503_7_gram802_leftRows.map Grid.ofRows
private theorem box17503_7_gram802_left_eq : splitChild? row17503Orientation.signs box17503_7_gram802_run0 0 0 1 8 (136258057965871) false = box17503_7_gram802_left := by decide +kernel

private def box17503_7_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram802_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram802_right : Option (Grid 11) := box17503_7_gram802_rightRows.map Grid.ofRows
private theorem box17503_7_gram802_right_eq : splitChild? row17503Orientation.signs box17503_7_gram802_run0 0 0 1 8 (136258057965871) true = box17503_7_gram802_right := by decide +kernel

private def box17503_7_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram802_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a0a985a28591a4a943954354a19381438182a0a25051a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram803_run0 : Option (Grid 11) := box17503_7_gram803_run0Rows.map Grid.ofRows
private theorem box17503_7_gram803_run0_eq : (box17503_7_gram802_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a0a985a28591a4a943954354a19381438182a0a25051a850a884a1a381a0818031)) = box17503_7_gram803_run0 := by decide +kernel

private def box17503_7_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram803_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a0a985a28591a4a943954354a193814381))).map Grid.toRows)
private def box17503_7_gram803_run8 : Option (Grid 11) := box17503_7_gram803_run8Rows.map Grid.ofRows
private theorem box17503_7_gram803_run8_eq : (box17503_7_gram803_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a0a985a28591a4a943954354a193814381)) = box17503_7_gram803_run8 := by decide +kernel

private def box17503_7_gram803_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram803_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a0))).map Grid.toRows)
private def box17503_7_gram803_run16 : Option (Grid 11) := box17503_7_gram803_run16Rows.map Grid.ofRows
private theorem box17503_7_gram803_run16_eq : (box17503_7_gram803_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943938182a0)) = box17503_7_gram803_run16 := by decide +kernel

private theorem box17503_7_gram803_run : box17503_7_gram802_left.bind (run row17503Orientation.signs 24 0x312032a921a9a28591a4a943938182a0a985a28591a4a943954354a19381438182a0a25051a850a884a1a381a0818031) = box17503_7_gram803_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a9a28591a4a943938182a0a985a28591a4a943954354a19381438182a0a25051a850a884a1a381a0818031 box17503_7_gram803_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a9a28591a4a943938182a0a985a28591a4a943954354a193814381 box17503_7_gram803_run8_eq (box17503_7_gram803_run16_eq))

def box17503_7_gram803 : Tree 11 := .close 24 0x312032a921a9a28591a4a943938182a0a985a28591a4a943954354a19381438182a0a25051a850a884a1a381a0818031
private theorem box17503_7_gram803_checked : box17503_7_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram802_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram803_run (by decide +kernel)

private def box17503_7_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram802_right.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941703195a875a853a891a851a850a891a495a3718387a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram804_run0 : Option (Grid 11) := box17503_7_gram804_run0Rows.map Grid.ofRows
private theorem box17503_7_gram804_run0_eq : (box17503_7_gram802_right.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941703195a875a853a891a851a850a891a495a3718387a1a981a3819381a0818031)) = box17503_7_gram804_run0 := by decide +kernel

private def box17503_7_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram804_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941703195a875a853a891a851a850a891a4))).map Grid.toRows)
private def box17503_7_gram804_run8 : Option (Grid 11) := box17503_7_gram804_run8Rows.map Grid.ofRows
private theorem box17503_7_gram804_run8_eq : (box17503_7_gram804_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941703195a875a853a891a851a850a891a4)) = box17503_7_gram804_run8 := by decide +kernel

private def box17503_7_gram804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram804_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941))).map Grid.toRows)
private def box17503_7_gram804_run16 : Option (Grid 11) := box17503_7_gram804_run16Rows.map Grid.ofRows
private theorem box17503_7_gram804_run16_eq : (box17503_7_gram804_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941)) = box17503_7_gram804_run16 := by decide +kernel

private def box17503_7_gram804_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram804_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941))).map Grid.toRows)
private def box17503_7_gram804_run24 : Option (Grid 11) := box17503_7_gram804_run24Rows.map Grid.ofRows
private theorem box17503_7_gram804_run24_eq : (box17503_7_gram804_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941)) = box17503_7_gram804_run24 := by decide +kernel

private def box17503_7_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram804_run24.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a9419180))).map Grid.toRows)
private def box17503_7_gram804_run32 : Option (Grid 11) := box17503_7_gram804_run32Rows.map Grid.ofRows
private theorem box17503_7_gram804_run32_eq : (box17503_7_gram804_run24.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a9419180)) = box17503_7_gram804_run32 := by decide +kernel

private def box17503_7_gram804_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram804_run32.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a94191802150))).map Grid.toRows)
private def box17503_7_gram804_run40 : Option (Grid 11) := box17503_7_gram804_run40Rows.map Grid.ofRows
private theorem box17503_7_gram804_run40_eq : (box17503_7_gram804_run32.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a94191802150)) = box17503_7_gram804_run40 := by decide +kernel

private def box17503_7_gram804_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram804_run40.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194))).map Grid.toRows)
private def box17503_7_gram804_run48 : Option (Grid 11) := box17503_7_gram804_run48Rows.map Grid.ofRows
private theorem box17503_7_gram804_run48_eq : (box17503_7_gram804_run40.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194)) = box17503_7_gram804_run48 := by decide +kernel

private def box17503_7_gram804_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram804_run48.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a2517251918021802130))).map Grid.toRows)
private def box17503_7_gram804_run56 : Option (Grid 11) := box17503_7_gram804_run56Rows.map Grid.ofRows
private theorem box17503_7_gram804_run56_eq : (box17503_7_gram804_run48.bind (run row17503Orientation.signs 8 0x907370929762905292a193819081a2717261a2517251918021802130)) = box17503_7_gram804_run56 := by decide +kernel

private def box17503_7_gram804_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram804_run56.bind (run row17503Orientation.signs 6 0x907370929762905292a19381))).map Grid.toRows)
private def box17503_7_gram804_run64 : Option (Grid 11) := box17503_7_gram804_run64Rows.map Grid.ofRows
private theorem box17503_7_gram804_run64_eq : (box17503_7_gram804_run56.bind (run row17503Orientation.signs 6 0x907370929762905292a19381)) = box17503_7_gram804_run64 := by decide +kernel

private theorem box17503_7_gram804_run : box17503_7_gram802_right.bind (run row17503Orientation.signs 70 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941703195a875a853a891a851a850a891a495a3718387a1a981a3819381a0818031) = box17503_7_gram804_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941703195a875a853a891a851a850a891a495a3718387a1a981a3819381a0818031 box17503_7_gram804_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941703195a875a853a891a851a850a891a4 box17503_7_gram804_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941 box17503_7_gram804_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941 box17503_7_gram804_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a9419180 box17503_7_gram804_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a94191802150 box17503_7_gram804_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194 box17503_7_gram804_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x907370929762905292a193819081a2717261a2517251918021802130 box17503_7_gram804_run56_eq (box17503_7_gram804_run64_eq))))))))

def box17503_7_gram804 : Tree 11 := .close 70 0x907370929762905292a193819081a2717261a251725191802180213061205198729682a58295329591a46194905297a175a192a1a251a9419180215064a995a8519891a4905292a1a941918095a891a4905292a193819081a251a941215095a891a85198a98591a46052a941703195a875a853a891a851a850a891a495a3718387a1a981a3819381a0818031
private theorem box17503_7_gram804_checked : box17503_7_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram802_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram804_run (by decide +kernel)

def box17503_7_gram802 : Tree 11 := .split 6 0x91a4a94153a891a8504354a1 1 8 (136258057965871) box17503_7_gram803 box17503_7_gram804
private theorem box17503_7_gram802_checked : box17503_7_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram798_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram802_run box17503_7_gram802_left_eq box17503_7_gram802_right_eq box17503_7_gram803_checked box17503_7_gram804_checked

def box17503_7_gram798 : Tree 11 := .split 10 0x4381a37153a851a851a4718387a184a140a1a371 8 10 (-108957103927982) box17503_7_gram799 box17503_7_gram802
private theorem box17503_7_gram798_checked : box17503_7_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram797_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram798_run box17503_7_gram798_left_eq box17503_7_gram798_right_eq box17503_7_gram799_checked box17503_7_gram802_checked

private def box17503_7_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram797_right.bind (run row17503Orientation.signs 8 0x9381605295a853a850a891a495a3504354a193814381a371a94153a891a8519891a451a4718387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_7_gram805_run0 : Option (Grid 11) := box17503_7_gram805_run0Rows.map Grid.ofRows
private theorem box17503_7_gram805_run0_eq : (box17503_7_gram797_right.bind (run row17503Orientation.signs 8 0x9381605295a853a850a891a495a3504354a193814381a371a94153a891a8519891a451a4718387a184a140a1a981a081a371a031)) = box17503_7_gram805_run0 := by decide +kernel

private def box17503_7_gram805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram805_run0.bind (run row17503Orientation.signs 8 0x9381605295a853a850a891a495a3504354a193814381a371a94153a891a8519891a451a4))).map Grid.toRows)
private def box17503_7_gram805_run8 : Option (Grid 11) := box17503_7_gram805_run8Rows.map Grid.ofRows
private theorem box17503_7_gram805_run8_eq : (box17503_7_gram805_run0.bind (run row17503Orientation.signs 8 0x9381605295a853a850a891a495a3504354a193814381a371a94153a891a8519891a451a4)) = box17503_7_gram805_run8 := by decide +kernel

private def box17503_7_gram805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram805_run8.bind (run row17503Orientation.signs 8 0x9381605295a853a850a891a495a3504354a19381))).map Grid.toRows)
private def box17503_7_gram805_run16 : Option (Grid 11) := box17503_7_gram805_run16Rows.map Grid.ofRows
private theorem box17503_7_gram805_run16_eq : (box17503_7_gram805_run8.bind (run row17503Orientation.signs 8 0x9381605295a853a850a891a495a3504354a19381)) = box17503_7_gram805_run16 := by decide +kernel

private def box17503_7_gram805_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram805_run16.bind (run row17503Orientation.signs 2 0x93816052))).map Grid.toRows)
private def box17503_7_gram805_run24 : Option (Grid 11) := box17503_7_gram805_run24Rows.map Grid.ofRows
private theorem box17503_7_gram805_run24_eq : (box17503_7_gram805_run16.bind (run row17503Orientation.signs 2 0x93816052)) = box17503_7_gram805_run24 := by decide +kernel

private theorem box17503_7_gram805_run : box17503_7_gram797_right.bind (run row17503Orientation.signs 26 0x9381605295a853a850a891a495a3504354a193814381a371a94153a891a8519891a451a4718387a184a140a1a981a081a371a031) = box17503_7_gram805_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9381605295a853a850a891a495a3504354a193814381a371a94153a891a8519891a451a4718387a184a140a1a981a081a371a031 box17503_7_gram805_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9381605295a853a850a891a495a3504354a193814381a371a94153a891a8519891a451a4 box17503_7_gram805_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9381605295a853a850a891a495a3504354a19381 box17503_7_gram805_run16_eq (box17503_7_gram805_run24_eq)))

private def box17503_7_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram805_run24 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram805_left : Option (Grid 11) := box17503_7_gram805_leftRows.map Grid.ofRows
private theorem box17503_7_gram805_left_eq : splitChild? row17503Orientation.signs box17503_7_gram805_run24 0 0 8 10 (-108957103927982) false = box17503_7_gram805_left := by decide +kernel

private def box17503_7_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram805_run24 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram805_right : Option (Grid 11) := box17503_7_gram805_rightRows.map Grid.ofRows
private theorem box17503_7_gram805_right_eq : splitChild? row17503Orientation.signs box17503_7_gram805_run24 0 0 8 10 (-108957103927982) true = box17503_7_gram805_right := by decide +kernel

private def box17503_7_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram805_left.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a9416480215075a893a853a891a851a850a8519886a7a28591a495a3718387a184a1a981a081))).map Grid.toRows)
private def box17503_7_gram806_run0 : Option (Grid 11) := box17503_7_gram806_run0Rows.map Grid.ofRows
private theorem box17503_7_gram806_run0_eq : (box17503_7_gram805_left.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a9416480215075a893a853a891a851a850a8519886a7a28591a495a3718387a184a1a981a081)) = box17503_7_gram806_run0 := by decide +kernel

private def box17503_7_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram806_run0.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a9416480215075a893a853a891a851a850a8519886a7))).map Grid.toRows)
private def box17503_7_gram806_run8 : Option (Grid 11) := box17503_7_gram806_run8Rows.map Grid.ofRows
private theorem box17503_7_gram806_run8_eq : (box17503_7_gram806_run0.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a9416480215075a893a853a891a851a850a8519886a7)) = box17503_7_gram806_run8 := by decide +kernel

private def box17503_7_gram806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram806_run8.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a94164802150))).map Grid.toRows)
private def box17503_7_gram806_run16 : Option (Grid 11) := box17503_7_gram806_run16Rows.map Grid.ofRows
private theorem box17503_7_gram806_run16_eq : (box17503_7_gram806_run8.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a94164802150)) = box17503_7_gram806_run16 := by decide +kernel

private def box17503_7_gram806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram806_run16.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a3))).map Grid.toRows)
private def box17503_7_gram806_run24 : Option (Grid 11) := box17503_7_gram806_run24Rows.map Grid.ofRows
private theorem box17503_7_gram806_run24_eq : (box17503_7_gram806_run16.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a3)) = box17503_7_gram806_run24 := by decide +kernel

private def box17503_7_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram806_run24.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a25164802130))).map Grid.toRows)
private def box17503_7_gram806_run32 : Option (Grid 11) := box17503_7_gram806_run32Rows.map Grid.ofRows
private theorem box17503_7_gram806_run32_eq : (box17503_7_gram806_run24.bind (run row17503Orientation.signs 8 0x2096609492a34093a2539062605293814381908165719271a25164802130)) = box17503_7_gram806_run32 := by decide +kernel

private def box17503_7_gram806_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram806_run32.bind (run row17503Orientation.signs 7 0x2096609492a34093a25390626052))).map Grid.toRows)
private def box17503_7_gram806_run40 : Option (Grid 11) := box17503_7_gram806_run40Rows.map Grid.ofRows
private theorem box17503_7_gram806_run40_eq : (box17503_7_gram806_run32.bind (run row17503Orientation.signs 7 0x2096609492a34093a25390626052)) = box17503_7_gram806_run40 := by decide +kernel

private theorem box17503_7_gram806_run : box17503_7_gram805_left.bind (run row17503Orientation.signs 47 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a9416480215075a893a853a891a851a850a8519886a7a28591a495a3718387a184a1a981a081) = box17503_7_gram806_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a9416480215075a893a853a891a851a850a8519886a7a28591a495a3718387a184a1a981a081 box17503_7_gram806_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a9416480215075a893a853a891a851a850a8519886a7 box17503_7_gram806_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a94164802150 box17503_7_gram806_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a3 box17503_7_gram806_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x2096609492a34093a2539062605293814381908165719271a25164802130 box17503_7_gram806_run32_eq (box17503_7_gram806_run40_eq)))))

def box17503_7_gram806 : Tree 11 := .close 47 0x2096609492a34093a2539062605293814381908165719271a2516480213061203210329591a46194608495a392a36052849197819381a371a9416480215075a893a853a891a851a850a8519886a7a28591a495a3718387a184a1a981a081
private theorem box17503_7_gram806_checked : box17503_7_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram805_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram806_run (by decide +kernel)

private def box17503_7_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram805_right.bind (run row17503Orientation.signs 8 0x8491619464a991a4a94191a4605253a891a850a8a985))).map Grid.toRows)
private def box17503_7_gram807_run0 : Option (Grid 11) := box17503_7_gram807_run0Rows.map Grid.ofRows
private theorem box17503_7_gram807_run0_eq : (box17503_7_gram805_right.bind (run row17503Orientation.signs 8 0x8491619464a991a4a94191a4605253a891a850a8a985)) = box17503_7_gram807_run0 := by decide +kernel

private def box17503_7_gram807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram807_run0.bind (run row17503Orientation.signs 3 0x8491619464a9))).map Grid.toRows)
private def box17503_7_gram807_run8 : Option (Grid 11) := box17503_7_gram807_run8Rows.map Grid.ofRows
private theorem box17503_7_gram807_run8_eq : (box17503_7_gram807_run0.bind (run row17503Orientation.signs 3 0x8491619464a9)) = box17503_7_gram807_run8 := by decide +kernel

private theorem box17503_7_gram807_run : box17503_7_gram805_right.bind (run row17503Orientation.signs 11 0x8491619464a991a4a94191a4605253a891a850a8a985) = box17503_7_gram807_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8491619464a991a4a94191a4605253a891a850a8a985 box17503_7_gram807_run0_eq (box17503_7_gram807_run8_eq)

private def box17503_7_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram807_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram807_left : Option (Grid 11) := box17503_7_gram807_leftRows.map Grid.ofRows
private theorem box17503_7_gram807_left_eq : splitChild? row17503Orientation.signs box17503_7_gram807_run8 0 0 1 8 (136258057965871) false = box17503_7_gram807_left := by decide +kernel

private def box17503_7_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram807_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram807_right : Option (Grid 11) := box17503_7_gram807_rightRows.map Grid.ofRows
private theorem box17503_7_gram807_right_eq : splitChild? row17503Orientation.signs box17503_7_gram807_run8 0 0 1 8 (136258057965871) true = box17503_7_gram807_right := by decide +kernel

private def box17503_7_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram807_left.bind (run row17503Orientation.signs 8 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a25142516480215095a851a850a8519891a4a94384a1849193814381a081408186718031))).map Grid.toRows)
private def box17503_7_gram808_run0 : Option (Grid 11) := box17503_7_gram808_run0Rows.map Grid.ofRows
private theorem box17503_7_gram808_run0_eq : (box17503_7_gram807_left.bind (run row17503Orientation.signs 8 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a25142516480215095a851a850a8519891a4a94384a1849193814381a081408186718031)) = box17503_7_gram808_run0 := by decide +kernel

private def box17503_7_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram808_run0.bind (run row17503Orientation.signs 8 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a25142516480215095a851a850a8519891a4a943))).map Grid.toRows)
private def box17503_7_gram808_run8 : Option (Grid 11) := box17503_7_gram808_run8Rows.map Grid.ofRows
private theorem box17503_7_gram808_run8_eq : (box17503_7_gram808_run0.bind (run row17503Orientation.signs 8 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a25142516480215095a851a850a8519891a4a943)) = box17503_7_gram808_run8 := by decide +kernel

private def box17503_7_gram808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram808_run8.bind (run row17503Orientation.signs 8 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a2514251))).map Grid.toRows)
private def box17503_7_gram808_run16 : Option (Grid 11) := box17503_7_gram808_run16Rows.map Grid.ofRows
private theorem box17503_7_gram808_run16_eq : (box17503_7_gram808_run8.bind (run row17503Orientation.signs 8 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a2514251)) = box17503_7_gram808_run16 := by decide +kernel

private def box17503_7_gram808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram808_run16.bind (run row17503Orientation.signs 8 0x9321918021808240324042309320321032a921a94296829591a492a3a253))).map Grid.toRows)
private def box17503_7_gram808_run24 : Option (Grid 11) := box17503_7_gram808_run24Rows.map Grid.ofRows
private theorem box17503_7_gram808_run24_eq : (box17503_7_gram808_run16.bind (run row17503Orientation.signs 8 0x9321918021808240324042309320321032a921a94296829591a492a3a253)) = box17503_7_gram808_run24 := by decide +kernel

private def box17503_7_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram808_run24.bind (run row17503Orientation.signs 7 0x9321918021808240324042309320))).map Grid.toRows)
private def box17503_7_gram808_run32 : Option (Grid 11) := box17503_7_gram808_run32Rows.map Grid.ofRows
private theorem box17503_7_gram808_run32_eq : (box17503_7_gram808_run24.bind (run row17503Orientation.signs 7 0x9321918021808240324042309320)) = box17503_7_gram808_run32 := by decide +kernel

private theorem box17503_7_gram808_run : box17503_7_gram807_left.bind (run row17503Orientation.signs 39 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a25142516480215095a851a850a8519891a4a94384a1849193814381a081408186718031) = box17503_7_gram808_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a25142516480215095a851a850a8519891a4a94384a1849193814381a081408186718031 box17503_7_gram808_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a25142516480215095a851a850a8519891a4a943 box17503_7_gram808_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a2514251 box17503_7_gram808_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9321918021808240324042309320321032a921a94296829591a492a3a253 box17503_7_gram808_run24_eq (box17503_7_gram808_run32_eq))))

def box17503_7_gram808 : Tree 11 := .close 39 0x9321918021808240324042309320321032a921a94296829591a492a3a253a943905292a1938143819081a25142516480215095a851a850a8519891a4a94384a1849193814381a081408186718031
private theorem box17503_7_gram808_checked : box17503_7_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram807_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram808_run (by decide +kernel)

private def box17503_7_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram807_right.bind (run row17503Orientation.signs 8 0x321032a921a9a293a2539381a251a941215053a891a851a850a85198a381a0818031))).map Grid.toRows)
private def box17503_7_gram809_run0 : Option (Grid 11) := box17503_7_gram809_run0Rows.map Grid.ofRows
private theorem box17503_7_gram809_run0_eq : (box17503_7_gram807_right.bind (run row17503Orientation.signs 8 0x321032a921a9a293a2539381a251a941215053a891a851a850a85198a381a0818031)) = box17503_7_gram809_run0 := by decide +kernel

private def box17503_7_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram809_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a293a2539381a251a9412150))).map Grid.toRows)
private def box17503_7_gram809_run8 : Option (Grid 11) := box17503_7_gram809_run8Rows.map Grid.ofRows
private theorem box17503_7_gram809_run8_eq : (box17503_7_gram809_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a293a2539381a251a9412150)) = box17503_7_gram809_run8 := by decide +kernel

private def box17503_7_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram809_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram809_run16 : Option (Grid 11) := box17503_7_gram809_run16Rows.map Grid.ofRows
private theorem box17503_7_gram809_run16_eq : (box17503_7_gram809_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram809_run16 := by decide +kernel

private theorem box17503_7_gram809_run : box17503_7_gram807_right.bind (run row17503Orientation.signs 17 0x321032a921a9a293a2539381a251a941215053a891a851a850a85198a381a0818031) = box17503_7_gram809_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321032a921a9a293a2539381a251a941215053a891a851a850a85198a381a0818031 box17503_7_gram809_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9a293a2539381a251a9412150 box17503_7_gram809_run8_eq (box17503_7_gram809_run16_eq))

def box17503_7_gram809 : Tree 11 := .close 17 0x321032a921a9a293a2539381a251a941215053a891a851a850a85198a381a0818031
private theorem box17503_7_gram809_checked : box17503_7_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram807_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram809_run (by decide +kernel)

def box17503_7_gram807 : Tree 11 := .split 11 0x8491619464a991a4a94191a4605253a891a850a8a985 1 8 (136258057965871) box17503_7_gram808 box17503_7_gram809
private theorem box17503_7_gram807_checked : box17503_7_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram805_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram807_run box17503_7_gram807_left_eq box17503_7_gram807_right_eq box17503_7_gram808_checked box17503_7_gram809_checked

def box17503_7_gram805 : Tree 11 := .split 26 0x9381605295a853a850a891a495a3504354a193814381a371a94153a891a8519891a451a4718387a184a140a1a981a081a371a031 8 10 (-108957103927982) box17503_7_gram806 box17503_7_gram807
private theorem box17503_7_gram805_checked : box17503_7_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram797_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram805_run box17503_7_gram805_left_eq box17503_7_gram805_right_eq box17503_7_gram806_checked box17503_7_gram807_checked

def box17503_7_gram797 : Tree 11 := .split 6 0x903191a4938191a8a0818031 1 10 (159642561373885) box17503_7_gram798 box17503_7_gram805
private theorem box17503_7_gram797_checked : box17503_7_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram783_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram797_run box17503_7_gram797_left_eq box17503_7_gram797_right_eq box17503_7_gram798_checked box17503_7_gram805_checked

def box17503_7_gram783 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram784 box17503_7_gram797
theorem box17503_7_gram783_checked : box17503_7_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram765_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram783_run box17503_7_gram783_left_eq box17503_7_gram783_right_eq box17503_7_gram784_checked box17503_7_gram797_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
