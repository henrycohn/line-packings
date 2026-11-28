module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram513_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_3_gram514_run0 : Option (Grid 11) := box17503_3_gram514_run0Rows.map Grid.ofRows
private theorem box17503_3_gram514_run0_eq : (box17503_3_gram513_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_3_gram514_run0 := by decide +kernel

private theorem box17503_3_gram514_run : box17503_3_gram513_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_3_gram514_run0 :=
  box17503_3_gram514_run0_eq

private def box17503_3_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram514_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram514_left : Option (Grid 11) := box17503_3_gram514_leftRows.map Grid.ofRows
private theorem box17503_3_gram514_left_eq : splitChild? row17503Orientation.signs box17503_3_gram514_run0 0 0 1 8 (171043600849265) false = box17503_3_gram514_left := by decide +kernel

private def box17503_3_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram514_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram514_right : Option (Grid 11) := box17503_3_gram514_rightRows.map Grid.ofRows
private theorem box17503_3_gram514_right_eq : splitChild? row17503Orientation.signs box17503_3_gram514_run0 0 0 1 8 (171043600849265) true = box17503_3_gram514_right := by decide +kernel

private def box17503_3_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram514_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram515_run0 : Option (Grid 11) := box17503_3_gram515_run0Rows.map Grid.ofRows
private theorem box17503_3_gram515_run0_eq : (box17503_3_gram514_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram515_run0 := by decide +kernel

private theorem box17503_3_gram515_run : box17503_3_gram514_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram515_run0 :=
  box17503_3_gram515_run0_eq

private def box17503_3_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram515_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram515_left : Option (Grid 11) := box17503_3_gram515_leftRows.map Grid.ofRows
private theorem box17503_3_gram515_left_eq : splitChild? row17503Orientation.signs box17503_3_gram515_run0 0 0 1 10 (105890682301289) false = box17503_3_gram515_left := by decide +kernel

private def box17503_3_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram515_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram515_right : Option (Grid 11) := box17503_3_gram515_rightRows.map Grid.ofRows
private theorem box17503_3_gram515_right_eq : splitChild? row17503Orientation.signs box17503_3_gram515_run0 0 0 1 10 (105890682301289) true = box17503_3_gram515_right := by decide +kernel

private theorem box17503_3_gram516_run : box17503_3_gram515_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram515_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram515_left

private def box17503_3_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram515_left 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram516_left : Option (Grid 11) := box17503_3_gram516_leftRows.map Grid.ofRows
private theorem box17503_3_gram516_left_eq : splitChild? row17503Orientation.signs box17503_3_gram515_left 0 0 8 10 (-131618257127875) false = box17503_3_gram516_left := by decide +kernel

private def box17503_3_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram515_left 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram516_right : Option (Grid 11) := box17503_3_gram516_rightRows.map Grid.ofRows
private theorem box17503_3_gram516_right_eq : splitChild? row17503Orientation.signs box17503_3_gram515_left 0 0 8 10 (-131618257127875) true = box17503_3_gram516_right := by decide +kernel

private def box17503_3_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram516_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_3_gram517_run0 : Option (Grid 11) := box17503_3_gram517_run0Rows.map Grid.ofRows
private theorem box17503_3_gram517_run0_eq : (box17503_3_gram516_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a882a5a28584a1)) = box17503_3_gram517_run0 := by decide +kernel

private def box17503_3_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram517_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_3_gram517_run8 : Option (Grid 11) := box17503_3_gram517_run8Rows.map Grid.ofRows
private theorem box17503_3_gram517_run8_eq : (box17503_3_gram517_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_3_gram517_run8 := by decide +kernel

private theorem box17503_3_gram517_run : box17503_3_gram516_left.bind (run row17503Orientation.signs 9 0x97a154a1a94153a891a851a882a5a28584a1) = box17503_3_gram517_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a154a1a94153a891a851a882a5a28584a1 box17503_3_gram517_run0_eq (box17503_3_gram517_run8_eq)

private def box17503_3_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram517_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram517_left : Option (Grid 11) := box17503_3_gram517_leftRows.map Grid.ofRows
private theorem box17503_3_gram517_left_eq : splitChild? row17503Orientation.signs box17503_3_gram517_run8 0 0 1 8 (158596804176731) false = box17503_3_gram517_left := by decide +kernel

private def box17503_3_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram517_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram517_right : Option (Grid 11) := box17503_3_gram517_rightRows.map Grid.ofRows
private theorem box17503_3_gram517_right_eq : splitChild? row17503Orientation.signs box17503_3_gram517_run8 0 0 1 8 (158596804176731) true = box17503_3_gram517_right := by decide +kernel

private def box17503_3_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram517_left.bind (run row17503Orientation.signs 8 0x927692a1a25172512180213032a875a1a25151a851989543a381938143818031))).map Grid.toRows)
private def box17503_3_gram518_run0 : Option (Grid 11) := box17503_3_gram518_run0Rows.map Grid.ofRows
private theorem box17503_3_gram518_run0_eq : (box17503_3_gram517_left.bind (run row17503Orientation.signs 8 0x927692a1a25172512180213032a875a1a25151a851989543a381938143818031)) = box17503_3_gram518_run0 := by decide +kernel

private def box17503_3_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram518_run0.bind (run row17503Orientation.signs 8 0x927692a1a25172512180213032a875a1))).map Grid.toRows)
private def box17503_3_gram518_run8 : Option (Grid 11) := box17503_3_gram518_run8Rows.map Grid.ofRows
private theorem box17503_3_gram518_run8_eq : (box17503_3_gram518_run0.bind (run row17503Orientation.signs 8 0x927692a1a25172512180213032a875a1)) = box17503_3_gram518_run8 := by decide +kernel

private theorem box17503_3_gram518_run : box17503_3_gram517_left.bind (run row17503Orientation.signs 16 0x927692a1a25172512180213032a875a1a25151a851989543a381938143818031) = box17503_3_gram518_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927692a1a25172512180213032a875a1a25151a851989543a381938143818031 box17503_3_gram518_run0_eq (box17503_3_gram518_run8_eq)

def box17503_3_gram518 : Tree 11 := .close 16 0x927692a1a25172512180213032a875a1a25151a851989543a381938143818031
private theorem box17503_3_gram518_checked : box17503_3_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram517_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram518_run (by decide +kernel)

private def box17503_3_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram517_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a041403153a891a851a8519871a491847483954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_3_gram519_run0 : Option (Grid 11) := box17503_3_gram519_run0Rows.map Grid.ofRows
private theorem box17503_3_gram519_run0_eq : (box17503_3_gram517_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a041403153a891a851a8519871a491847483954387a184a1a38193814381a08184318031)) = box17503_3_gram519_run0 := by decide +kernel

private def box17503_3_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram519_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a041403153a891a851a8519871a4918474839543))).map Grid.toRows)
private def box17503_3_gram519_run8 : Option (Grid 11) := box17503_3_gram519_run8Rows.map Grid.ofRows
private theorem box17503_3_gram519_run8_eq : (box17503_3_gram519_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a041403153a891a851a8519871a4918474839543)) = box17503_3_gram519_run8 := by decide +kernel

private def box17503_3_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram519_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a0414031))).map Grid.toRows)
private def box17503_3_gram519_run16 : Option (Grid 11) := box17503_3_gram519_run16Rows.map Grid.ofRows
private theorem box17503_3_gram519_run16_eq : (box17503_3_gram519_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a0414031)) = box17503_3_gram519_run16 := by decide +kernel

private def box17503_3_gram519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram519_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a471839543))).map Grid.toRows)
private def box17503_3_gram519_run24 : Option (Grid 11) := box17503_3_gram519_run24Rows.map Grid.ofRows
private theorem box17503_3_gram519_run24_eq : (box17503_3_gram519_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a471839543)) = box17503_3_gram519_run24 := by decide +kernel

private def box17503_3_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram519_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251))).map Grid.toRows)
private def box17503_3_gram519_run32 : Option (Grid 11) := box17503_3_gram519_run32Rows.map Grid.ofRows
private theorem box17503_3_gram519_run32_eq : (box17503_3_gram519_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251)) = box17503_3_gram519_run32 := by decide +kernel

private def box17503_3_gram519_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram519_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a0321072964296))).map Grid.toRows)
private def box17503_3_gram519_run40 : Option (Grid 11) := box17503_3_gram519_run40Rows.map Grid.ofRows
private theorem box17503_3_gram519_run40_eq : (box17503_3_gram519_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a0321072964296)) = box17503_3_gram519_run40 := by decide +kernel

private def box17503_3_gram519_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram519_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1))).map Grid.toRows)
private def box17503_3_gram519_run48 : Option (Grid 11) := box17503_3_gram519_run48Rows.map Grid.ofRows
private theorem box17503_3_gram519_run48_eq : (box17503_3_gram519_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1)) = box17503_3_gram519_run48 := by decide +kernel

private def box17503_3_gram519_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram519_run48.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_3_gram519_run56 : Option (Grid 11) := box17503_3_gram519_run56Rows.map Grid.ofRows
private theorem box17503_3_gram519_run56_eq : (box17503_3_gram519_run48.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_3_gram519_run56 := by decide +kernel

private theorem box17503_3_gram519_run : box17503_3_gram517_right.bind (run row17503Orientation.signs 58 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a041403153a891a851a8519871a491847483954387a184a1a38193814381a08184318031) = box17503_3_gram519_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a041403153a891a851a8519871a491847483954387a184a1a38193814381a08184318031 box17503_3_gram519_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a041403153a891a851a8519871a4918474839543 box17503_3_gram519_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a0414031 box17503_3_gram519_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a471839543 box17503_3_gram519_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251 box17503_3_gram519_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a0321072964296 box17503_3_gram519_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a2858243976297a192a142a1 box17503_3_gram519_run48_eq (box17503_3_gram519_run56_eq)))))))

def box17503_3_gram519 : Tree 11 := .close 58 0x21a7219772969276a2858243976297a192a142a1a271a2517251425121a03210729642969276718397a187a175a192a1a2517251a041403121a0519864a771a47183954387a175a174a154a14381a941a041403153a891a851a8519871a491847483954387a184a1a38193814381a08184318031
private theorem box17503_3_gram519_checked : box17503_3_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram517_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram519_run (by decide +kernel)

def box17503_3_gram517 : Tree 11 := .split 9 0x97a154a1a94153a891a851a882a5a28584a1 1 8 (158596804176731) box17503_3_gram518 box17503_3_gram519
private theorem box17503_3_gram517_checked : box17503_3_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram516_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram517_run box17503_3_gram517_left_eq box17503_3_gram517_right_eq box17503_3_gram518_checked box17503_3_gram519_checked

private def box17503_3_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram516_right.bind (run row17503Orientation.signs 7 0xa041903140319381438191a884a1))).map Grid.toRows)
private def box17503_3_gram520_run0 : Option (Grid 11) := box17503_3_gram520_run0Rows.map Grid.ofRows
private theorem box17503_3_gram520_run0_eq : (box17503_3_gram516_right.bind (run row17503Orientation.signs 7 0xa041903140319381438191a884a1)) = box17503_3_gram520_run0 := by decide +kernel

private theorem box17503_3_gram520_run : box17503_3_gram516_right.bind (run row17503Orientation.signs 7 0xa041903140319381438191a884a1) = box17503_3_gram520_run0 :=
  box17503_3_gram520_run0_eq

private def box17503_3_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram520_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram520_left : Option (Grid 11) := box17503_3_gram520_leftRows.map Grid.ofRows
private theorem box17503_3_gram520_left_eq : splitChild? row17503Orientation.signs box17503_3_gram520_run0 0 0 1 8 (158596804176731) false = box17503_3_gram520_left := by decide +kernel

private def box17503_3_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram520_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram520_right : Option (Grid 11) := box17503_3_gram520_rightRows.map Grid.ofRows
private theorem box17503_3_gram520_right_eq : splitChild? row17503Orientation.signs box17503_3_gram520_run0 0 0 1 8 (158596804176731) true = box17503_3_gram520_right := by decide +kernel

private def box17503_3_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram520_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980215051a850a89184908484a190a1a981a08140818031))).map Grid.toRows)
private def box17503_3_gram521_run0 : Option (Grid 11) := box17503_3_gram521_run0Rows.map Grid.ofRows
private theorem box17503_3_gram521_run0_eq : (box17503_3_gram520_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980215051a850a89184908484a190a1a981a08140818031)) = box17503_3_gram521_run0 := by decide +kernel

private def box17503_3_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram521_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980215051a850a8))).map Grid.toRows)
private def box17503_3_gram521_run8 : Option (Grid 11) := box17503_3_gram521_run8Rows.map Grid.ofRows
private theorem box17503_3_gram521_run8_eq : (box17503_3_gram521_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980215051a850a8)) = box17503_3_gram521_run8 := by decide +kernel

private def box17503_3_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram521_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_3_gram521_run16 : Option (Grid 11) := box17503_3_gram521_run16Rows.map Grid.ofRows
private theorem box17503_3_gram521_run16_eq : (box17503_3_gram521_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_3_gram521_run16 := by decide +kernel

private theorem box17503_3_gram521_run : box17503_3_gram520_left.bind (run row17503Orientation.signs 19 0x21a77296a28597a192a1a25182a0a980215051a850a89184908484a190a1a981a08140818031) = box17503_3_gram521_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a28597a192a1a25182a0a980215051a850a89184908484a190a1a981a08140818031 box17503_3_gram521_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28597a192a1a25182a0a980215051a850a8 box17503_3_gram521_run8_eq (box17503_3_gram521_run16_eq))

def box17503_3_gram521 : Tree 11 := .close 19 0x21a77296a28597a192a1a25182a0a980215051a850a89184908484a190a1a981a08140818031
private theorem box17503_3_gram521_checked : box17503_3_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram520_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram521_run (by decide +kernel)

private def box17503_3_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram520_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1a25121a051a85198954397a154a14381a081a941a03153a891a851a8a3818031))).map Grid.toRows)
private def box17503_3_gram522_run0 : Option (Grid 11) := box17503_3_gram522_run0Rows.map Grid.ofRows
private theorem box17503_3_gram522_run0_eq : (box17503_3_gram520_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1a25121a051a85198954397a154a14381a081a941a03153a891a851a8a3818031)) = box17503_3_gram522_run0 := by decide +kernel

private def box17503_3_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram522_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1a25121a051a85198954397a154a14381))).map Grid.toRows)
private def box17503_3_gram522_run8 : Option (Grid 11) := box17503_3_gram522_run8Rows.map Grid.ofRows
private theorem box17503_3_gram522_run8_eq : (box17503_3_gram522_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1a25121a051a85198954397a154a14381)) = box17503_3_gram522_run8 := by decide +kernel

private def box17503_3_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram522_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1))).map Grid.toRows)
private def box17503_3_gram522_run16 : Option (Grid 11) := box17503_3_gram522_run16Rows.map Grid.ofRows
private theorem box17503_3_gram522_run16_eq : (box17503_3_gram522_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1)) = box17503_3_gram522_run16 := by decide +kernel

private def box17503_3_gram522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram522_run16.bind (run row17503Orientation.signs 6 0x927697a192a1a2517251a941))).map Grid.toRows)
private def box17503_3_gram522_run24 : Option (Grid 11) := box17503_3_gram522_run24Rows.map Grid.ofRows
private theorem box17503_3_gram522_run24_eq : (box17503_3_gram522_run16.bind (run row17503Orientation.signs 6 0x927697a192a1a2517251a941)) = box17503_3_gram522_run24 := by decide +kernel

private theorem box17503_3_gram522_run : box17503_3_gram520_right.bind (run row17503Orientation.signs 30 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1a25121a051a85198954397a154a14381a081a941a03153a891a851a8a3818031) = box17503_3_gram522_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1a25121a051a85198954397a154a14381a081a941a03153a891a851a8a3818031 box17503_3_gram522_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1a25121a051a85198954397a154a14381 box17503_3_gram522_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1 box17503_3_gram522_run16_eq (box17503_3_gram522_run24_eq)))

def box17503_3_gram522 : Tree 11 := .close 30 0x927697a192a1a2517251a94121a091a87296a985954375a154a192a1a25121a051a85198954397a154a14381a081a941a03153a891a851a8a3818031
private theorem box17503_3_gram522_checked : box17503_3_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram520_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram522_run (by decide +kernel)

def box17503_3_gram520 : Tree 11 := .split 7 0xa041903140319381438191a884a1 1 8 (158596804176731) box17503_3_gram521 box17503_3_gram522
private theorem box17503_3_gram520_checked : box17503_3_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram516_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram520_run box17503_3_gram520_left_eq box17503_3_gram520_right_eq box17503_3_gram521_checked box17503_3_gram522_checked

def box17503_3_gram516 : Tree 11 := .split 0 0x0 8 10 (-131618257127875) box17503_3_gram517 box17503_3_gram520
private theorem box17503_3_gram516_checked : box17503_3_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram515_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram516_run box17503_3_gram516_left_eq box17503_3_gram516_right_eq box17503_3_gram517_checked box17503_3_gram520_checked

private def box17503_3_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram515_right.bind (run row17503Orientation.signs 8 0x403197a14381a94175a891a891a451a487a184a1a371))).map Grid.toRows)
private def box17503_3_gram523_run0 : Option (Grid 11) := box17503_3_gram523_run0Rows.map Grid.ofRows
private theorem box17503_3_gram523_run0_eq : (box17503_3_gram515_right.bind (run row17503Orientation.signs 8 0x403197a14381a94175a891a891a451a487a184a1a371)) = box17503_3_gram523_run0 := by decide +kernel

private def box17503_3_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram523_run0.bind (run row17503Orientation.signs 3 0x403197a14381))).map Grid.toRows)
private def box17503_3_gram523_run8 : Option (Grid 11) := box17503_3_gram523_run8Rows.map Grid.ofRows
private theorem box17503_3_gram523_run8_eq : (box17503_3_gram523_run0.bind (run row17503Orientation.signs 3 0x403197a14381)) = box17503_3_gram523_run8 := by decide +kernel

private theorem box17503_3_gram523_run : box17503_3_gram515_right.bind (run row17503Orientation.signs 11 0x403197a14381a94175a891a891a451a487a184a1a371) = box17503_3_gram523_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x403197a14381a94175a891a891a451a487a184a1a371 box17503_3_gram523_run0_eq (box17503_3_gram523_run8_eq)

private def box17503_3_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram523_run8 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram523_left : Option (Grid 11) := box17503_3_gram523_leftRows.map Grid.ofRows
private theorem box17503_3_gram523_left_eq : splitChild? row17503Orientation.signs box17503_3_gram523_run8 0 0 8 10 (-131618257127875) false = box17503_3_gram523_left := by decide +kernel

private def box17503_3_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram523_run8 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram523_right : Option (Grid 11) := box17503_3_gram523_rightRows.map Grid.ofRows
private theorem box17503_3_gram523_right_eq : splitChild? row17503Orientation.signs box17503_3_gram523_run8 0 0 8 10 (-131618257127875) true = box17503_3_gram523_right := by decide +kernel

private def box17503_3_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram523_left.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a8519874839543504354a192a190a193814381a941903153a891a851a8a285718387a184a1a381a081))).map Grid.toRows)
private def box17503_3_gram524_run0 : Option (Grid 11) := box17503_3_gram524_run0Rows.map Grid.ofRows
private theorem box17503_3_gram524_run0_eq : (box17503_3_gram523_left.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a8519874839543504354a192a190a193814381a941903153a891a851a8a285718387a184a1a381a081)) = box17503_3_gram524_run0 := by decide +kernel

private def box17503_3_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram524_run0.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a8519874839543504354a192a190a193814381a941903153a8))).map Grid.toRows)
private def box17503_3_gram524_run8 : Option (Grid 11) := box17503_3_gram524_run8Rows.map Grid.ofRows
private theorem box17503_3_gram524_run8_eq : (box17503_3_gram524_run0.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a8519874839543504354a192a190a193814381a941903153a8)) = box17503_3_gram524_run8 := by decide +kernel

private def box17503_3_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram524_run8.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a85198748395435043))).map Grid.toRows)
private def box17503_3_gram524_run16 : Option (Grid 11) := box17503_3_gram524_run16Rows.map Grid.ofRows
private theorem box17503_3_gram524_run16_eq : (box17503_3_gram524_run8.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a85198748395435043)) = box17503_3_gram524_run16 := by decide +kernel

private def box17503_3_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram524_run16.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4))).map Grid.toRows)
private def box17503_3_gram524_run24 : Option (Grid 11) := box17503_3_gram524_run24Rows.map Grid.ofRows
private theorem box17503_3_gram524_run24_eq : (box17503_3_gram524_run16.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4)) = box17503_3_gram524_run24 := by decide +kernel

private def box17503_3_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram524_run24.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a8))).map Grid.toRows)
private def box17503_3_gram524_run32 : Option (Grid 11) := box17503_3_gram524_run32Rows.map Grid.ofRows
private theorem box17503_3_gram524_run32_eq : (box17503_3_gram524_run24.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a8)) = box17503_3_gram524_run32 := by decide +kernel

private def box17503_3_gram524_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram524_run32.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a85198))).map Grid.toRows)
private def box17503_3_gram524_run40 : Option (Grid 11) := box17503_3_gram524_run40Rows.map Grid.ofRows
private theorem box17503_3_gram524_run40_eq : (box17503_3_gram524_run32.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a85198)) = box17503_3_gram524_run40 := by decide +kernel

private def box17503_3_gram524_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram524_run40.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a2103210))).map Grid.toRows)
private def box17503_3_gram524_run48 : Option (Grid 11) := box17503_3_gram524_run48Rows.map Grid.ofRows
private theorem box17503_3_gram524_run48_eq : (box17503_3_gram524_run40.bind (run row17503Orientation.signs 8 0x935293425342953254a192a142a1a251425121305120a2103210)) = box17503_3_gram524_run48 := by decide +kernel

private def box17503_3_gram524_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram524_run48.bind (run row17503Orientation.signs 5 0x935293425342953254a1))).map Grid.toRows)
private def box17503_3_gram524_run56 : Option (Grid 11) := box17503_3_gram524_run56Rows.map Grid.ofRows
private theorem box17503_3_gram524_run56_eq : (box17503_3_gram524_run48.bind (run row17503Orientation.signs 5 0x935293425342953254a1)) = box17503_3_gram524_run56 := by decide +kernel

private theorem box17503_3_gram524_run : box17503_3_gram523_left.bind (run row17503Orientation.signs 61 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a8519874839543504354a192a190a193814381a941903153a891a851a8a285718387a184a1a381a081) = box17503_3_gram524_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a8519874839543504354a192a190a193814381a941903153a891a851a8a285718387a184a1a381a081 box17503_3_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a8519874839543504354a192a190a193814381a941903153a8 box17503_3_gram524_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a85198748395435043 box17503_3_gram524_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4 box17503_3_gram524_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a8 box17503_3_gram524_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a85198 box17503_3_gram524_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x935293425342953254a192a142a1a251425121305120a2103210 box17503_3_gram524_run48_eq (box17503_3_gram524_run56_eq)))))))

def box17503_3_gram524 : Tree 11 := .close 61 0x935293425342953254a192a142a1a251425121305120a210321021a95098429692769052725153a8519864a7927697a175a174a1a371725195a851987183954387a175a154a1519871a4954374a154a150a8519874839543504354a192a190a193814381a941903153a891a851a8a285718387a184a1a381a081
private theorem box17503_3_gram524_checked : box17503_3_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram523_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram524_run (by decide +kernel)

private def box17503_3_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram523_right.bind (run row17503Orientation.signs 5 0x504354a153a891a851a8))).map Grid.toRows)
private def box17503_3_gram525_run0 : Option (Grid 11) := box17503_3_gram525_run0Rows.map Grid.ofRows
private theorem box17503_3_gram525_run0_eq : (box17503_3_gram523_right.bind (run row17503Orientation.signs 5 0x504354a153a891a851a8)) = box17503_3_gram525_run0 := by decide +kernel

private theorem box17503_3_gram525_run : box17503_3_gram523_right.bind (run row17503Orientation.signs 5 0x504354a153a891a851a8) = box17503_3_gram525_run0 :=
  box17503_3_gram525_run0_eq

private def box17503_3_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram525_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram525_left : Option (Grid 11) := box17503_3_gram525_leftRows.map Grid.ofRows
private theorem box17503_3_gram525_left_eq : splitChild? row17503Orientation.signs box17503_3_gram525_run0 0 0 1 8 (158596804176731) false = box17503_3_gram525_left := by decide +kernel

private def box17503_3_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram525_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram525_right : Option (Grid 11) := box17503_3_gram525_rightRows.map Grid.ofRows
private theorem box17503_3_gram525_right_eq : splitChild? row17503Orientation.signs box17503_3_gram525_run0 0 0 1 8 (158596804176731) true = box17503_3_gram525_right := by decide +kernel

private def box17503_3_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram525_left.bind (run row17503Orientation.signs 8 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a154a192a14381a0817451a251215051a850a85198a0839543a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram526_run0 : Option (Grid 11) := box17503_3_gram526_run0Rows.map Grid.ofRows
private theorem box17503_3_gram526_run0_eq : (box17503_3_gram525_left.bind (run row17503Orientation.signs 8 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a154a192a14381a0817451a251215051a850a85198a0839543a3819381a0818031)) = box17503_3_gram526_run0 := by decide +kernel

private def box17503_3_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram526_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a154a192a14381a0817451a251215051a8))).map Grid.toRows)
private def box17503_3_gram526_run8 : Option (Grid 11) := box17503_3_gram526_run8Rows.map Grid.ofRows
private theorem box17503_3_gram526_run8_eq : (box17503_3_gram526_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a154a192a14381a0817451a251215051a8)) = box17503_3_gram526_run8 := by decide +kernel

private def box17503_3_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram526_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a1))).map Grid.toRows)
private def box17503_3_gram526_run16 : Option (Grid 11) := box17503_3_gram526_run16Rows.map Grid.ofRows
private theorem box17503_3_gram526_run16_eq : (box17503_3_gram526_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a1)) = box17503_3_gram526_run16 := by decide +kernel

private def box17503_3_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram526_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a47183976287a174a192a1a2517251a941))).map Grid.toRows)
private def box17503_3_gram526_run24 : Option (Grid 11) := box17503_3_gram526_run24Rows.map Grid.ofRows
private theorem box17503_3_gram526_run24_eq : (box17503_3_gram526_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a47183976287a174a192a1a2517251a941)) = box17503_3_gram526_run24 := by decide +kernel

private def box17503_3_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram526_run24.bind (run row17503Orientation.signs 5 0x21977296927697a491a4))).map Grid.toRows)
private def box17503_3_gram526_run32 : Option (Grid 11) := box17503_3_gram526_run32Rows.map Grid.ofRows
private theorem box17503_3_gram526_run32_eq : (box17503_3_gram526_run24.bind (run row17503Orientation.signs 5 0x21977296927697a491a4)) = box17503_3_gram526_run32 := by decide +kernel

private theorem box17503_3_gram526_run : box17503_3_gram525_left.bind (run row17503Orientation.signs 37 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a154a192a14381a0817451a251215051a850a85198a0839543a3819381a0818031) = box17503_3_gram526_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a154a192a14381a0817451a251215051a850a85198a0839543a3819381a0818031 box17503_3_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a154a192a14381a0817451a251215051a8 box17503_3_gram526_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a1 box17503_3_gram526_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21977296927697a491a47183976287a174a192a1a2517251a941 box17503_3_gram526_run24_eq (box17503_3_gram526_run32_eq))))

def box17503_3_gram526 : Tree 11 := .close 37 0x21977296927697a491a47183976287a174a192a1a2517251a94121a091a87296a98571a4954375a174a154a192a14381a0817451a251215051a850a85198a0839543a3819381a0818031
private theorem box17503_3_gram526_checked : box17503_3_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram525_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram526_run (by decide +kernel)

private def box17503_3_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram525_right.bind (run row17503Orientation.signs 8 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4954375a174a154a14381745153a891a851a85198954384a1a381938143818431))).map Grid.toRows)
private def box17503_3_gram527_run0 : Option (Grid 11) := box17503_3_gram527_run0Rows.map Grid.ofRows
private theorem box17503_3_gram527_run0_eq : (box17503_3_gram525_right.bind (run row17503Orientation.signs 8 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4954375a174a154a14381745153a891a851a85198954384a1a381938143818431)) = box17503_3_gram527_run0 := by decide +kernel

private def box17503_3_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram527_run0.bind (run row17503Orientation.signs 8 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4954375a174a154a14381745153a891a8))).map Grid.toRows)
private def box17503_3_gram527_run8 : Option (Grid 11) := box17503_3_gram527_run8Rows.map Grid.ofRows
private theorem box17503_3_gram527_run8_eq : (box17503_3_gram527_run0.bind (run row17503Orientation.signs 8 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4954375a174a154a14381745153a891a8)) = box17503_3_gram527_run8 := by decide +kernel

private def box17503_3_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram527_run8.bind (run row17503Orientation.signs 8 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4))).map Grid.toRows)
private def box17503_3_gram527_run16 : Option (Grid 11) := box17503_3_gram527_run16Rows.map Grid.ofRows
private theorem box17503_3_gram527_run16_eq : (box17503_3_gram527_run8.bind (run row17503Orientation.signs 8 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4)) = box17503_3_gram527_run16 := by decide +kernel

private def box17503_3_gram527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram527_run16.bind (run row17503Orientation.signs 8 0x5031502121305120321021a9927697a491a4504374a154a1))).map Grid.toRows)
private def box17503_3_gram527_run24 : Option (Grid 11) := box17503_3_gram527_run24Rows.map Grid.ofRows
private theorem box17503_3_gram527_run24_eq : (box17503_3_gram527_run16.bind (run row17503Orientation.signs 8 0x5031502121305120321021a9927697a491a4504374a154a1)) = box17503_3_gram527_run24 := by decide +kernel

private def box17503_3_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram527_run24.bind (run row17503Orientation.signs 4 0x5031502121305120))).map Grid.toRows)
private def box17503_3_gram527_run32 : Option (Grid 11) := box17503_3_gram527_run32Rows.map Grid.ofRows
private theorem box17503_3_gram527_run32_eq : (box17503_3_gram527_run24.bind (run row17503Orientation.signs 4 0x5031502121305120)) = box17503_3_gram527_run32 := by decide +kernel

private theorem box17503_3_gram527_run : box17503_3_gram525_right.bind (run row17503Orientation.signs 36 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4954375a174a154a14381745153a891a851a85198954384a1a381938143818431) = box17503_3_gram527_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4954375a174a154a14381745153a891a851a85198954384a1a381938143818431 box17503_3_gram527_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4954375a174a154a14381745153a891a8 box17503_3_gram527_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4 box17503_3_gram527_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x5031502121305120321021a9927697a491a4504374a154a1 box17503_3_gram527_run24_eq (box17503_3_gram527_run32_eq))))

def box17503_3_gram527 : Tree 11 := .close 36 0x5031502121305120321021a9927697a491a4504374a154a1a2517251a941403191a85198a98571a4954375a174a154a14381745153a891a851a85198954384a1a381938143818431
private theorem box17503_3_gram527_checked : box17503_3_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram525_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram527_run (by decide +kernel)

def box17503_3_gram525 : Tree 11 := .split 5 0x504354a153a891a851a8 1 8 (158596804176731) box17503_3_gram526 box17503_3_gram527
private theorem box17503_3_gram525_checked : box17503_3_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram523_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram525_run box17503_3_gram525_left_eq box17503_3_gram525_right_eq box17503_3_gram526_checked box17503_3_gram527_checked

def box17503_3_gram523 : Tree 11 := .split 11 0x403197a14381a94175a891a891a451a487a184a1a371 8 10 (-131618257127875) box17503_3_gram524 box17503_3_gram525
private theorem box17503_3_gram523_checked : box17503_3_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram515_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram523_run box17503_3_gram523_left_eq box17503_3_gram523_right_eq box17503_3_gram524_checked box17503_3_gram525_checked

def box17503_3_gram515 : Tree 11 := .split 1 0x8031 1 10 (105890682301289) box17503_3_gram516 box17503_3_gram523
private theorem box17503_3_gram515_checked : box17503_3_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram514_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram515_run box17503_3_gram515_left_eq box17503_3_gram515_right_eq box17503_3_gram516_checked box17503_3_gram523_checked

private def box17503_3_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram514_right.bind (run row17503Orientation.signs 4 0x438184a184318031))).map Grid.toRows)
private def box17503_3_gram528_run0 : Option (Grid 11) := box17503_3_gram528_run0Rows.map Grid.ofRows
private theorem box17503_3_gram528_run0_eq : (box17503_3_gram514_right.bind (run row17503Orientation.signs 4 0x438184a184318031)) = box17503_3_gram528_run0 := by decide +kernel

private theorem box17503_3_gram528_run : box17503_3_gram514_right.bind (run row17503Orientation.signs 4 0x438184a184318031) = box17503_3_gram528_run0 :=
  box17503_3_gram528_run0_eq

private def box17503_3_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram528_run0 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram528_left : Option (Grid 11) := box17503_3_gram528_leftRows.map Grid.ofRows
private theorem box17503_3_gram528_left_eq : splitChild? row17503Orientation.signs box17503_3_gram528_run0 0 0 1 10 (105890682301289) false = box17503_3_gram528_left := by decide +kernel

private def box17503_3_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram528_run0 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram528_right : Option (Grid 11) := box17503_3_gram528_rightRows.map Grid.ofRows
private theorem box17503_3_gram528_right_eq : splitChild? row17503Orientation.signs box17503_3_gram528_run0 0 0 1 10 (105890682301289) true = box17503_3_gram528_right := by decide +kernel

private def box17503_3_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram528_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_3_gram529_run0 : Option (Grid 11) := box17503_3_gram529_run0Rows.map Grid.ofRows
private theorem box17503_3_gram529_run0_eq : (box17503_3_gram528_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_3_gram529_run0 := by decide +kernel

private theorem box17503_3_gram529_run : box17503_3_gram528_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_3_gram529_run0 :=
  box17503_3_gram529_run0_eq

private def box17503_3_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram529_run0 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram529_left : Option (Grid 11) := box17503_3_gram529_leftRows.map Grid.ofRows
private theorem box17503_3_gram529_left_eq : splitChild? row17503Orientation.signs box17503_3_gram529_run0 0 0 8 10 (-131618257127875) false = box17503_3_gram529_left := by decide +kernel

private def box17503_3_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram529_run0 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram529_right : Option (Grid 11) := box17503_3_gram529_rightRows.map Grid.ofRows
private theorem box17503_3_gram529_right_eq : splitChild? row17503Orientation.signs box17503_3_gram529_run0 0 0 8 10 (-131618257127875) true = box17503_3_gram529_right := by decide +kernel

private def box17503_3_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram529_left.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a193814381a94121a0a310a21053a891a851a8a285748387a184a140a1a381a081))).map Grid.toRows)
private def box17503_3_gram530_run0 : Option (Grid 11) := box17503_3_gram530_run0Rows.map Grid.ofRows
private theorem box17503_3_gram530_run0_eq : (box17503_3_gram529_left.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a193814381a94121a0a310a21053a891a851a8a285748387a184a140a1a381a081)) = box17503_3_gram530_run0 := by decide +kernel

private def box17503_3_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram530_run0.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a193814381a94121a0a310a21053a891a8))).map Grid.toRows)
private def box17503_3_gram530_run8 : Option (Grid 11) := box17503_3_gram530_run8Rows.map Grid.ofRows
private theorem box17503_3_gram530_run8_eq : (box17503_3_gram530_run0.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a193814381a94121a0a310a21053a891a8)) = box17503_3_gram530_run8 := by decide +kernel

private def box17503_3_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram530_run8.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a1))).map Grid.toRows)
private def box17503_3_gram530_run16 : Option (Grid 11) := box17503_3_gram530_run16Rows.map Grid.ofRows
private theorem box17503_3_gram530_run16_eq : (box17503_3_gram530_run8.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a1)) = box17503_3_gram530_run16 := by decide +kernel

private def box17503_3_gram530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram530_run16.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a8))).map Grid.toRows)
private def box17503_3_gram530_run24 : Option (Grid 11) := box17503_3_gram530_run24Rows.map Grid.ofRows
private theorem box17503_3_gram530_run24_eq : (box17503_3_gram530_run16.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a8)) = box17503_3_gram530_run24 := by decide +kernel

private def box17503_3_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram530_run24.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1))).map Grid.toRows)
private def box17503_3_gram530_run32 : Option (Grid 11) := box17503_3_gram530_run32Rows.map Grid.ofRows
private theorem box17503_3_gram530_run32_eq : (box17503_3_gram530_run24.bind (run row17503Orientation.signs 8 0xa2858243a271428032107296427674a192a1)) = box17503_3_gram530_run32 := by decide +kernel

private def box17503_3_gram530_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram530_run32.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_3_gram530_run40 : Option (Grid 11) := box17503_3_gram530_run40Rows.map Grid.ofRows
private theorem box17503_3_gram530_run40_eq : (box17503_3_gram530_run32.bind (run row17503Orientation.signs 1 0xa285)) = box17503_3_gram530_run40 := by decide +kernel

private theorem box17503_3_gram530_run : box17503_3_gram529_left.bind (run row17503Orientation.signs 41 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a193814381a94121a0a310a21053a891a851a8a285748387a184a140a1a381a081) = box17503_3_gram530_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a193814381a94121a0a310a21053a891a851a8a285748387a184a140a1a381a081 box17503_3_gram530_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a193814381a94121a0a310a21053a891a8 box17503_3_gram530_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a1 box17503_3_gram530_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a8 box17503_3_gram530_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa2858243a271428032107296427674a192a1 box17503_3_gram530_run32_eq (box17503_3_gram530_run40_eq)))))

def box17503_3_gram530 : Tree 11 := .close 41 0xa2858243a271428032107296427674a192a1a251725142512130321064a975a832a85198729682a571a4954397a154a192a193814381a94121a0a310a21053a891a851a8a285748387a184a140a1a381a081
private theorem box17503_3_gram530_checked : box17503_3_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram529_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram530_run (by decide +kernel)

private def box17503_3_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram529_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a475a191a85198a98595a8954354a19381a94153a891a851a8))).map Grid.toRows)
private def box17503_3_gram531_run0 : Option (Grid 11) := box17503_3_gram531_run0Rows.map Grid.ofRows
private theorem box17503_3_gram531_run0_eq : (box17503_3_gram529_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a475a191a85198a98595a8954354a19381a94153a891a851a8)) = box17503_3_gram531_run0 := by decide +kernel

private def box17503_3_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram531_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a475a191a85198a985))).map Grid.toRows)
private def box17503_3_gram531_run8 : Option (Grid 11) := box17503_3_gram531_run8Rows.map Grid.ofRows
private theorem box17503_3_gram531_run8_eq : (box17503_3_gram531_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941519891a475a191a85198a985)) = box17503_3_gram531_run8 := by decide +kernel

private def box17503_3_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram531_run8.bind (run row17503Orientation.signs 7 0x321032a921a9927697a19381a251))).map Grid.toRows)
private def box17503_3_gram531_run16 : Option (Grid 11) := box17503_3_gram531_run16Rows.map Grid.ofRows
private theorem box17503_3_gram531_run16_eq : (box17503_3_gram531_run8.bind (run row17503Orientation.signs 7 0x321032a921a9927697a19381a251)) = box17503_3_gram531_run16 := by decide +kernel

private theorem box17503_3_gram531_run : box17503_3_gram529_right.bind (run row17503Orientation.signs 23 0x321032a921a9927697a19381a2517251a941519891a475a191a85198a98595a8954354a19381a94153a891a851a8) = box17503_3_gram531_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a9927697a19381a2517251a941519891a475a191a85198a98595a8954354a19381a94153a891a851a8 box17503_3_gram531_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9927697a19381a2517251a941519891a475a191a85198a985 box17503_3_gram531_run8_eq (box17503_3_gram531_run16_eq))

def box17503_3_gram531 : Tree 11 := .close 23 0x321032a921a9927697a19381a2517251a941519891a475a191a85198a98595a8954354a19381a94153a891a851a8
private theorem box17503_3_gram531_checked : box17503_3_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram529_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram531_run (by decide +kernel)

def box17503_3_gram529 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-131618257127875) box17503_3_gram530 box17503_3_gram531
private theorem box17503_3_gram529_checked : box17503_3_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram528_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram529_run box17503_3_gram529_left_eq box17503_3_gram529_right_eq box17503_3_gram530_checked box17503_3_gram531_checked

private def box17503_3_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram528_right.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a193814381a9419041a31053a891a851a891a451a4748387a184a140a1a381a081))).map Grid.toRows)
private def box17503_3_gram532_run0 : Option (Grid 11) := box17503_3_gram532_run0Rows.map Grid.ofRows
private theorem box17503_3_gram532_run0_eq : (box17503_3_gram528_right.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a193814381a9419041a31053a891a851a891a451a4748387a184a140a1a381a081)) = box17503_3_gram532_run0 := by decide +kernel

private def box17503_3_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram532_run0.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a193814381a9419041a31053a891a851a8))).map Grid.toRows)
private def box17503_3_gram532_run8 : Option (Grid 11) := box17503_3_gram532_run8Rows.map Grid.ofRows
private theorem box17503_3_gram532_run8_eq : (box17503_3_gram532_run0.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a193814381a9419041a31053a891a851a8)) = box17503_3_gram532_run8 := by decide +kernel

private def box17503_3_gram532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram532_run8.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a1))).map Grid.toRows)
private def box17503_3_gram532_run16 : Option (Grid 11) := box17503_3_gram532_run16Rows.map Grid.ofRows
private theorem box17503_3_gram532_run16_eq : (box17503_3_gram532_run8.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a1)) = box17503_3_gram532_run16 := by decide +kernel

private def box17503_3_gram532_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram532_run16.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a9))).map Grid.toRows)
private def box17503_3_gram532_run24 : Option (Grid 11) := box17503_3_gram532_run24Rows.map Grid.ofRows
private theorem box17503_3_gram532_run24_eq : (box17503_3_gram532_run16.bind (run row17503Orientation.signs 8 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a9)) = box17503_3_gram532_run24 := by decide +kernel

private def box17503_3_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram532_run24.bind (run row17503Orientation.signs 8 0x8064605265718690612050989076605286716571519861945043))).map Grid.toRows)
private def box17503_3_gram532_run32 : Option (Grid 11) := box17503_3_gram532_run32Rows.map Grid.ofRows
private theorem box17503_3_gram532_run32_eq : (box17503_3_gram532_run24.bind (run row17503Orientation.signs 8 0x8064605265718690612050989076605286716571519861945043)) = box17503_3_gram532_run32 := by decide +kernel

private def box17503_3_gram532_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram532_run32.bind (run row17503Orientation.signs 5 0x80646052657186906120))).map Grid.toRows)
private def box17503_3_gram532_run40 : Option (Grid 11) := box17503_3_gram532_run40Rows.map Grid.ofRows
private theorem box17503_3_gram532_run40_eq : (box17503_3_gram532_run32.bind (run row17503Orientation.signs 5 0x80646052657186906120)) = box17503_3_gram532_run40 := by decide +kernel

private theorem box17503_3_gram532_run : box17503_3_gram528_right.bind (run row17503Orientation.signs 45 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a193814381a9419041a31053a891a851a891a451a4748387a184a140a1a381a081) = box17503_3_gram532_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a193814381a9419041a31053a891a851a891a451a4748387a184a140a1a381a081 box17503_3_gram532_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a193814381a9419041a31053a891a851a8 box17503_3_gram532_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a1 box17503_3_gram532_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a9 box17503_3_gram532_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x8064605265718690612050989076605286716571519861945043 box17503_3_gram532_run32_eq (box17503_3_gram532_run40_eq)))))

def box17503_3_gram532 : Tree 11 := .close 45 0x806460526571869061205098907660528671657151986194504397a187a175a154a170a1403164a961a995a853a8519871a4954374a154a190a193814381a9419041a31053a891a851a891a451a4748387a184a140a1a381a081
private theorem box17503_3_gram532_checked : box17503_3_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram528_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram532_run (by decide +kernel)

def box17503_3_gram528 : Tree 11 := .split 4 0x438184a184318031 1 10 (105890682301289) box17503_3_gram529 box17503_3_gram532
private theorem box17503_3_gram528_checked : box17503_3_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram514_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram528_run box17503_3_gram528_left_eq box17503_3_gram528_right_eq box17503_3_gram529_checked box17503_3_gram532_checked

def box17503_3_gram514 : Tree 11 := .split 1 0xa285 1 8 (171043600849265) box17503_3_gram515 box17503_3_gram528
theorem box17503_3_gram514_checked : box17503_3_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram513_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram514_run box17503_3_gram514_left_eq box17503_3_gram514_right_eq box17503_3_gram515_checked box17503_3_gram528_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
