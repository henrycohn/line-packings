module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram203_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_15_gram204_run0 : Option (Grid 12) := box5620_15_gram204_run0Rows.map Grid.ofRows
private theorem box5620_15_gram204_run0_eq : (box5620_15_gram203_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_15_gram204_run0 := by decide +kernel

private theorem box5620_15_gram204_run : box5620_15_gram203_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_15_gram204_run0 :=
  box5620_15_gram204_run0_eq

private def box5620_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram204_run0 0 0 1 9 (49814668364048) false).map Grid.toRows)
private def box5620_15_gram204_left : Option (Grid 12) := box5620_15_gram204_leftRows.map Grid.ofRows
private theorem box5620_15_gram204_left_eq : splitChild? row5620Orientation.signs box5620_15_gram204_run0 0 0 1 9 (49814668364048) false = box5620_15_gram204_left := by decide +kernel

private def box5620_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram204_run0 0 0 1 9 (49814668364048) true).map Grid.toRows)
private def box5620_15_gram204_right : Option (Grid 12) := box5620_15_gram204_rightRows.map Grid.ofRows
private theorem box5620_15_gram204_right_eq : splitChild? row5620Orientation.signs box5620_15_gram204_run0 0 0 1 9 (49814668364048) true = box5620_15_gram204_right := by decide +kernel

private def box5620_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram204_left.bind (run row5620Orientation.signs 3 0xa063a6977691))).map Grid.toRows)
private def box5620_15_gram205_run0 : Option (Grid 12) := box5620_15_gram205_run0Rows.map Grid.ofRows
private theorem box5620_15_gram205_run0_eq : (box5620_15_gram204_left.bind (run row5620Orientation.signs 3 0xa063a6977691)) = box5620_15_gram205_run0 := by decide +kernel

private theorem box5620_15_gram205_run : box5620_15_gram204_left.bind (run row5620Orientation.signs 3 0xa063a6977691) = box5620_15_gram205_run0 :=
  box5620_15_gram205_run0_eq

private def box5620_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram205_run0 0 0 3 9 (-147209565876112) false).map Grid.toRows)
private def box5620_15_gram205_left : Option (Grid 12) := box5620_15_gram205_leftRows.map Grid.ofRows
private theorem box5620_15_gram205_left_eq : splitChild? row5620Orientation.signs box5620_15_gram205_run0 0 0 3 9 (-147209565876112) false = box5620_15_gram205_left := by decide +kernel

private def box5620_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram205_run0 0 0 3 9 (-147209565876112) true).map Grid.toRows)
private def box5620_15_gram205_right : Option (Grid 12) := box5620_15_gram205_rightRows.map Grid.ofRows
private theorem box5620_15_gram205_right_eq : splitChild? row5620Orientation.signs box5620_15_gram205_run0 0 0 3 9 (-147209565876112) true = box5620_15_gram205_right := by decide +kernel

private def box5620_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram205_left.bind (run row5620Orientation.signs 8 0x5062219065a7a07676937093609390739063))).map Grid.toRows)
private def box5620_15_gram206_run0 : Option (Grid 12) := box5620_15_gram206_run0Rows.map Grid.ofRows
private theorem box5620_15_gram206_run0_eq : (box5620_15_gram205_left.bind (run row5620Orientation.signs 8 0x5062219065a7a07676937093609390739063)) = box5620_15_gram206_run0 := by decide +kernel

private def box5620_15_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram206_run0.bind (run row5620Orientation.signs 1 0x5062))).map Grid.toRows)
private def box5620_15_gram206_run8 : Option (Grid 12) := box5620_15_gram206_run8Rows.map Grid.ofRows
private theorem box5620_15_gram206_run8_eq : (box5620_15_gram206_run0.bind (run row5620Orientation.signs 1 0x5062)) = box5620_15_gram206_run8 := by decide +kernel

private theorem box5620_15_gram206_run : box5620_15_gram205_left.bind (run row5620Orientation.signs 9 0x5062219065a7a07676937093609390739063) = box5620_15_gram206_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x5062219065a7a07676937093609390739063 box5620_15_gram206_run0_eq (box5620_15_gram206_run8_eq)

private def box5620_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram206_run8 0 0 7 9 (-63593088021572) false).map Grid.toRows)
private def box5620_15_gram206_left : Option (Grid 12) := box5620_15_gram206_leftRows.map Grid.ofRows
private theorem box5620_15_gram206_left_eq : splitChild? row5620Orientation.signs box5620_15_gram206_run8 0 0 7 9 (-63593088021572) false = box5620_15_gram206_left := by decide +kernel

private def box5620_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram206_run8 0 0 7 9 (-63593088021572) true).map Grid.toRows)
private def box5620_15_gram206_right : Option (Grid 12) := box5620_15_gram206_rightRows.map Grid.ofRows
private theorem box5620_15_gram206_right_eq : splitChild? row5620Orientation.signs box5620_15_gram206_run8 0 0 7 9 (-63593088021572) true = box5620_15_gram206_right := by decide +kernel

private def box5620_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram206_left.bind (run row5620Orientation.signs 8 0x976292709720927672a5a295a291926195a0759072902190a1735062926195a065a7a697a3976197a09771967693))).map Grid.toRows)
private def box5620_15_gram207_run0 : Option (Grid 12) := box5620_15_gram207_run0Rows.map Grid.ofRows
private theorem box5620_15_gram207_run0_eq : (box5620_15_gram206_left.bind (run row5620Orientation.signs 8 0x976292709720927672a5a295a291926195a0759072902190a1735062926195a065a7a697a3976197a09771967693)) = box5620_15_gram207_run0 := by decide +kernel

private def box5620_15_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram207_run0.bind (run row5620Orientation.signs 8 0x976292709720927672a5a295a291926195a0759072902190a17350629261))).map Grid.toRows)
private def box5620_15_gram207_run8 : Option (Grid 12) := box5620_15_gram207_run8Rows.map Grid.ofRows
private theorem box5620_15_gram207_run8_eq : (box5620_15_gram207_run0.bind (run row5620Orientation.signs 8 0x976292709720927672a5a295a291926195a0759072902190a17350629261)) = box5620_15_gram207_run8 := by decide +kernel

private def box5620_15_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram207_run8.bind (run row5620Orientation.signs 7 0x976292709720927672a5a295a291))).map Grid.toRows)
private def box5620_15_gram207_run16 : Option (Grid 12) := box5620_15_gram207_run16Rows.map Grid.ofRows
private theorem box5620_15_gram207_run16_eq : (box5620_15_gram207_run8.bind (run row5620Orientation.signs 7 0x976292709720927672a5a295a291)) = box5620_15_gram207_run16 := by decide +kernel

private theorem box5620_15_gram207_run : box5620_15_gram206_left.bind (run row5620Orientation.signs 23 0x976292709720927672a5a295a291926195a0759072902190a1735062926195a065a7a697a3976197a09771967693) = box5620_15_gram207_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x976292709720927672a5a295a291926195a0759072902190a1735062926195a065a7a697a3976197a09771967693 box5620_15_gram207_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x976292709720927672a5a295a291926195a0759072902190a17350629261 box5620_15_gram207_run8_eq (box5620_15_gram207_run16_eq))

def box5620_15_gram207 : Tree 12 := .close 23 0x976292709720927672a5a295a291926195a0759072902190a1735062926195a065a7a697a3976197a09771967693
private theorem box5620_15_gram207_checked : box5620_15_gram207.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram206_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram207_run (by decide +kernel)

private def box5620_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram206_right.bind (run row5620Orientation.signs 8 0x72a5a29595a075907290a297a07350629261726195a0a290729065a7a697a3976197a097719690767093609390737691))).map Grid.toRows)
private def box5620_15_gram208_run0 : Option (Grid 12) := box5620_15_gram208_run0Rows.map Grid.ofRows
private theorem box5620_15_gram208_run0_eq : (box5620_15_gram206_right.bind (run row5620Orientation.signs 8 0x72a5a29595a075907290a297a07350629261726195a0a290729065a7a697a3976197a097719690767093609390737691)) = box5620_15_gram208_run0 := by decide +kernel

private def box5620_15_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram208_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a075907290a297a07350629261726195a0a290729065a7a697a397))).map Grid.toRows)
private def box5620_15_gram208_run8 : Option (Grid 12) := box5620_15_gram208_run8Rows.map Grid.ofRows
private theorem box5620_15_gram208_run8_eq : (box5620_15_gram208_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a075907290a297a07350629261726195a0a290729065a7a697a397)) = box5620_15_gram208_run8 := by decide +kernel

private def box5620_15_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram208_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a075907290a297a0735062))).map Grid.toRows)
private def box5620_15_gram208_run16 : Option (Grid 12) := box5620_15_gram208_run16Rows.map Grid.ofRows
private theorem box5620_15_gram208_run16_eq : (box5620_15_gram208_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a075907290a297a0735062)) = box5620_15_gram208_run16 := by decide +kernel

private theorem box5620_15_gram208_run : box5620_15_gram206_right.bind (run row5620Orientation.signs 24 0x72a5a29595a075907290a297a07350629261726195a0a290729065a7a697a3976197a097719690767093609390737691) = box5620_15_gram208_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x72a5a29595a075907290a297a07350629261726195a0a290729065a7a697a3976197a097719690767093609390737691 box5620_15_gram208_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x72a5a29595a075907290a297a07350629261726195a0a290729065a7a697a397 box5620_15_gram208_run8_eq (box5620_15_gram208_run16_eq))

def box5620_15_gram208 : Tree 12 := .close 24 0x72a5a29595a075907290a297a07350629261726195a0a290729065a7a697a3976197a097719690767093609390737691
private theorem box5620_15_gram208_checked : box5620_15_gram208.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram206_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram208_run (by decide +kernel)

def box5620_15_gram206 : Tree 12 := .split 9 0x5062219065a7a07676937093609390739063 7 9 (-63593088021572) box5620_15_gram207 box5620_15_gram208
private theorem box5620_15_gram206_checked : box5620_15_gram206.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram205_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram206_run box5620_15_gram206_left_eq box5620_15_gram206_right_eq box5620_15_gram207_checked box5620_15_gram208_checked

private def box5620_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram205_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_15_gram209_run0 : Option (Grid 12) := box5620_15_gram209_run0Rows.map Grid.ofRows
private theorem box5620_15_gram209_run0_eq : (box5620_15_gram205_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_15_gram209_run0 := by decide +kernel

private theorem box5620_15_gram209_run : box5620_15_gram205_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_15_gram209_run0 :=
  box5620_15_gram209_run0_eq

private def box5620_15_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram209_run0 0 0 7 9 (-63593088021572) false).map Grid.toRows)
private def box5620_15_gram209_left : Option (Grid 12) := box5620_15_gram209_leftRows.map Grid.ofRows
private theorem box5620_15_gram209_left_eq : splitChild? row5620Orientation.signs box5620_15_gram209_run0 0 0 7 9 (-63593088021572) false = box5620_15_gram209_left := by decide +kernel

private def box5620_15_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram209_run0 0 0 7 9 (-63593088021572) true).map Grid.toRows)
private def box5620_15_gram209_right : Option (Grid 12) := box5620_15_gram209_rightRows.map Grid.ofRows
private theorem box5620_15_gram209_right_eq : splitChild? row5620Orientation.signs box5620_15_gram209_run0 0 0 7 9 (-63593088021572) true = box5620_15_gram209_right := by decide +kernel

private def box5620_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram209_left.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0213051a96197a09760973296a173a0635062703165a7a697a397609771967693))).map Grid.toRows)
private def box5620_15_gram210_run0 : Option (Grid 12) := box5620_15_gram210_run0Rows.map Grid.ofRows
private theorem box5620_15_gram210_run0_eq : (box5620_15_gram209_left.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0213051a96197a09760973296a173a0635062703165a7a697a397609771967693)) = box5620_15_gram210_run0 := by decide +kernel

private def box5620_15_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram210_run0.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0213051a96197a09760973296a173a063))).map Grid.toRows)
private def box5620_15_gram210_run8 : Option (Grid 12) := box5620_15_gram210_run8Rows.map Grid.ofRows
private theorem box5620_15_gram210_run8_eq : (box5620_15_gram210_run0.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0213051a96197a09760973296a173a063)) = box5620_15_gram210_run8 := by decide +kernel

private def box5620_15_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram210_run8.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0))).map Grid.toRows)
private def box5620_15_gram210_run16 : Option (Grid 12) := box5620_15_gram210_run16Rows.map Grid.ofRows
private theorem box5620_15_gram210_run16_eq : (box5620_15_gram210_run8.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0)) = box5620_15_gram210_run16 := by decide +kernel

private def box5620_15_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram210_run16.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a07590))).map Grid.toRows)
private def box5620_15_gram210_run24 : Option (Grid 12) := box5620_15_gram210_run24Rows.map Grid.ofRows
private theorem box5620_15_gram210_run24_eq : (box5620_15_gram210_run16.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a07590)) = box5620_15_gram210_run24 := by decide +kernel

private def box5620_15_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram210_run24.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130))).map Grid.toRows)
private def box5620_15_gram210_run32 : Option (Grid 12) := box5620_15_gram210_run32Rows.map Grid.ofRows
private theorem box5620_15_gram210_run32_eq : (box5620_15_gram210_run24.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130)) = box5620_15_gram210_run32 := by decide +kernel

private def box5620_15_gram210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram210_run32.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297))).map Grid.toRows)
private def box5620_15_gram210_run40 : Option (Grid 12) := box5620_15_gram210_run40Rows.map Grid.ofRows
private theorem box5620_15_gram210_run40_eq : (box5620_15_gram210_run32.bind (run row5620Orientation.signs 8 0x72a5a295a29195a0759072909270213032103297)) = box5620_15_gram210_run40 := by decide +kernel

private def box5620_15_gram210_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram210_run40.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_15_gram210_run48 : Option (Grid 12) := box5620_15_gram210_run48Rows.map Grid.ofRows
private theorem box5620_15_gram210_run48_eq : (box5620_15_gram210_run40.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_15_gram210_run48 := by decide +kernel

private theorem box5620_15_gram210_run : box5620_15_gram209_left.bind (run row5620Orientation.signs 50 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0213051a96197a09760973296a173a0635062703165a7a697a397609771967693) = box5620_15_gram210_run48 :=
  run_from_eq row5620Orientation.signs 8 42 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0213051a96197a09760973296a173a0635062703165a7a697a397609771967693 box5620_15_gram210_run0_eq (run_from_eq row5620Orientation.signs 8 34 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0213051a96197a09760973296a173a063 box5620_15_gram210_run8_eq (run_from_eq row5620Orientation.signs 8 26 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0 box5620_15_gram210_run16_eq (run_from_eq row5620Orientation.signs 8 18 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a07590 box5620_15_gram210_run24_eq (run_from_eq row5620Orientation.signs 8 10 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130 box5620_15_gram210_run32_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a295a29195a0759072909270213032103297 box5620_15_gram210_run40_eq (box5620_15_gram210_run48_eq))))))

def box5620_15_gram210 : Tree 12 := .close 50 0x72a5a295a29195a0759072909270213032103297a09772a59072a2919261759092702130329772a5a29595a1a291926151a075907290213032103296506295a1926151a0213051a96197a09760973296a173a0635062703165a7a697a397609771967693
private theorem box5620_15_gram210_checked : box5620_15_gram210.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram209_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram210_run (by decide +kernel)

private def box5620_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram209_right.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295a2917590729095a021303210a0973296a173a0635062926170316031219065a7a697a3976197719690737691))).map Grid.toRows)
private def box5620_15_gram211_run0 : Option (Grid 12) := box5620_15_gram211_run0Rows.map Grid.ofRows
private theorem box5620_15_gram211_run0_eq : (box5620_15_gram209_right.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295a2917590729095a021303210a0973296a173a0635062926170316031219065a7a697a3976197719690737691)) = box5620_15_gram211_run0 := by decide +kernel

private def box5620_15_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram211_run0.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295a2917590729095a021303210a0973296a173a0635062926170316031))).map Grid.toRows)
private def box5620_15_gram211_run8 : Option (Grid 12) := box5620_15_gram211_run8Rows.map Grid.ofRows
private theorem box5620_15_gram211_run8_eq : (box5620_15_gram211_run0.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295a2917590729095a021303210a0973296a173a0635062926170316031)) = box5620_15_gram211_run8 := by decide +kernel

private def box5620_15_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram211_run8.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295a2917590729095a021303210))).map Grid.toRows)
private def box5620_15_gram211_run16 : Option (Grid 12) := box5620_15_gram211_run16Rows.map Grid.ofRows
private theorem box5620_15_gram211_run16_eq : (box5620_15_gram211_run8.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295a2917590729095a021303210)) = box5620_15_gram211_run16 := by decide +kernel

private def box5620_15_gram211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram211_run16.bind (run row5620Orientation.signs 4 0x3210329721979276))).map Grid.toRows)
private def box5620_15_gram211_run24 : Option (Grid 12) := box5620_15_gram211_run24Rows.map Grid.ofRows
private theorem box5620_15_gram211_run24_eq : (box5620_15_gram211_run16.bind (run row5620Orientation.signs 4 0x3210329721979276)) = box5620_15_gram211_run24 := by decide +kernel

private theorem box5620_15_gram211_run : box5620_15_gram209_right.bind (run row5620Orientation.signs 28 0x321032972197927672a5a295a2917590729095a021303210a0973296a173a0635062926170316031219065a7a697a3976197719690737691) = box5620_15_gram211_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x321032972197927672a5a295a2917590729095a021303210a0973296a173a0635062926170316031219065a7a697a3976197719690737691 box5620_15_gram211_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x321032972197927672a5a295a2917590729095a021303210a0973296a173a0635062926170316031 box5620_15_gram211_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x321032972197927672a5a295a2917590729095a021303210 box5620_15_gram211_run16_eq (box5620_15_gram211_run24_eq)))

def box5620_15_gram211 : Tree 12 := .close 28 0x321032972197927672a5a295a2917590729095a021303210a0973296a173a0635062926170316031219065a7a697a3976197719690737691
private theorem box5620_15_gram211_checked : box5620_15_gram211.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram209_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram211_run (by decide +kernel)

def box5620_15_gram209 : Tree 12 := .split 1 0x9063 7 9 (-63593088021572) box5620_15_gram210 box5620_15_gram211
private theorem box5620_15_gram209_checked : box5620_15_gram209.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram205_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram209_run box5620_15_gram209_left_eq box5620_15_gram209_right_eq box5620_15_gram210_checked box5620_15_gram211_checked

def box5620_15_gram205 : Tree 12 := .split 3 0xa063a6977691 3 9 (-147209565876112) box5620_15_gram206 box5620_15_gram209
private theorem box5620_15_gram205_checked : box5620_15_gram205.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram204_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram205_run box5620_15_gram205_left_eq box5620_15_gram205_right_eq box5620_15_gram206_checked box5620_15_gram209_checked

private def box5620_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram204_right.bind (run row5620Orientation.signs 4 0x4290819443914091))).map Grid.toRows)
private def box5620_15_gram212_run0 : Option (Grid 12) := box5620_15_gram212_run0Rows.map Grid.ofRows
private theorem box5620_15_gram212_run0_eq : (box5620_15_gram204_right.bind (run row5620Orientation.signs 4 0x4290819443914091)) = box5620_15_gram212_run0 := by decide +kernel

private theorem box5620_15_gram212_run : box5620_15_gram204_right.bind (run row5620Orientation.signs 4 0x4290819443914091) = box5620_15_gram212_run0 :=
  box5620_15_gram212_run0_eq

private def box5620_15_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram212_run0 0 0 3 9 (-147209565876112) false).map Grid.toRows)
private def box5620_15_gram212_left : Option (Grid 12) := box5620_15_gram212_leftRows.map Grid.ofRows
private theorem box5620_15_gram212_left_eq : splitChild? row5620Orientation.signs box5620_15_gram212_run0 0 0 3 9 (-147209565876112) false = box5620_15_gram212_left := by decide +kernel

private def box5620_15_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram212_run0 0 0 3 9 (-147209565876112) true).map Grid.toRows)
private def box5620_15_gram212_right : Option (Grid 12) := box5620_15_gram212_rightRows.map Grid.ofRows
private theorem box5620_15_gram212_right_eq : splitChild? row5620Orientation.signs box5620_15_gram212_run0 0 0 3 9 (-147209565876112) true = box5620_15_gram212_right := by decide +kernel

private def box5620_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram212_left.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b4834283408380438062829142914091326142902190b3878796839681947693619370936093907390639843439140919031))).map Grid.toRows)
private def box5620_15_gram213_run0 : Option (Grid 12) := box5620_15_gram213_run0Rows.map Grid.ofRows
private theorem box5620_15_gram213_run0_eq : (box5620_15_gram212_left.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b4834283408380438062829142914091326142902190b3878796839681947693619370936093907390639843439140919031)) = box5620_15_gram213_run0 := by decide +kernel

private def box5620_15_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram213_run0.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b4834283408380438062829142914091326142902190b38787968396819476936193))).map Grid.toRows)
private def box5620_15_gram213_run8 : Option (Grid 12) := box5620_15_gram213_run8Rows.map Grid.ofRows
private theorem box5620_15_gram213_run8_eq : (box5620_15_gram213_run0.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b4834283408380438062829142914091326142902190b38787968396819476936193)) = box5620_15_gram213_run8 := by decide +kernel

private def box5620_15_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram213_run8.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b48342834083804380628291429140913261))).map Grid.toRows)
private def box5620_15_gram213_run16 : Option (Grid 12) := box5620_15_gram213_run16Rows.map Grid.ofRows
private theorem box5620_15_gram213_run16_eq : (box5620_15_gram213_run8.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b48342834083804380628291429140913261)) = box5620_15_gram213_run16 := by decide +kernel

private def box5620_15_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram213_run16.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b483))).map Grid.toRows)
private def box5620_15_gram213_run24 : Option (Grid 12) := box5620_15_gram213_run24Rows.map Grid.ofRows
private theorem box5620_15_gram213_run24_eq : (box5620_15_gram213_run16.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b483)) = box5620_15_gram213_run24 := by decide +kernel

private def box5620_15_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram213_run24.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062))).map Grid.toRows)
private def box5620_15_gram213_run32 : Option (Grid 12) := box5620_15_gram213_run32Rows.map Grid.ofRows
private theorem box5620_15_gram213_run32_eq : (box5620_15_gram213_run24.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062)) = box5620_15_gram213_run32 := by decide +kernel

private def box5620_15_gram213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram213_run32.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b38787968396))).map Grid.toRows)
private def box5620_15_gram213_run40 : Option (Grid 12) := box5620_15_gram213_run40Rows.map Grid.ofRows
private theorem box5620_15_gram213_run40_eq : (box5620_15_gram213_run32.bind (run row5620Orientation.signs 8 0xb984b483b492b9724291b981984172902190813072b8b38787968396)) = box5620_15_gram213_run40 := by decide +kernel

private def box5620_15_gram213_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram213_run40.bind (run row5620Orientation.signs 6 0xb984b483b492b9724291b981))).map Grid.toRows)
private def box5620_15_gram213_run48 : Option (Grid 12) := box5620_15_gram213_run48Rows.map Grid.ofRows
private theorem box5620_15_gram213_run48_eq : (box5620_15_gram213_run40.bind (run row5620Orientation.signs 6 0xb984b483b492b9724291b981)) = box5620_15_gram213_run48 := by decide +kernel

private theorem box5620_15_gram213_run : box5620_15_gram212_left.bind (run row5620Orientation.signs 54 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b4834283408380438062829142914091326142902190b3878796839681947693619370936093907390639843439140919031) = box5620_15_gram213_run48 :=
  run_from_eq row5620Orientation.signs 8 46 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b4834283408380438062829142914091326142902190b3878796839681947693619370936093907390639843439140919031 box5620_15_gram213_run0_eq (run_from_eq row5620Orientation.signs 8 38 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b4834283408380438062829142914091326142902190b38787968396819476936193 box5620_15_gram213_run8_eq (run_from_eq row5620Orientation.signs 8 30 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b48342834083804380628291429140913261 box5620_15_gram213_run16_eq (run_from_eq row5620Orientation.signs 8 22 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b483 box5620_15_gram213_run24_eq (run_from_eq row5620Orientation.signs 8 14 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062 box5620_15_gram213_run32_eq (run_from_eq row5620Orientation.signs 8 6 0xb984b483b492b9724291b981984172902190813072b8b38787968396 box5620_15_gram213_run40_eq (box5620_15_gram213_run48_eq))))))

def box5620_15_gram213 : Tree 12 := .close 54 0xb984b483b492b9724291b981984172902190813072b8b387879683969286829481944283b183b973b2438062984132408130b3878294b98487b3b4834283408380438062829142914091326142902190b3878796839681947693619370936093907390639843439140919031
private theorem box5620_15_gram213_checked : box5620_15_gram213.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram212_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram213_run (by decide +kernel)

private def box5620_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram212_right.bind (run row5620Orientation.signs 8 0x803121303210423021303210a063409172902130a697a397329670939063))).map Grid.toRows)
private def box5620_15_gram214_run0 : Option (Grid 12) := box5620_15_gram214_run0Rows.map Grid.ofRows
private theorem box5620_15_gram214_run0_eq : (box5620_15_gram212_right.bind (run row5620Orientation.signs 8 0x803121303210423021303210a063409172902130a697a397329670939063)) = box5620_15_gram214_run0 := by decide +kernel

private def box5620_15_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram214_run0.bind (run row5620Orientation.signs 7 0x803121303210423021303210a063))).map Grid.toRows)
private def box5620_15_gram214_run8 : Option (Grid 12) := box5620_15_gram214_run8Rows.map Grid.ofRows
private theorem box5620_15_gram214_run8_eq : (box5620_15_gram214_run0.bind (run row5620Orientation.signs 7 0x803121303210423021303210a063)) = box5620_15_gram214_run8 := by decide +kernel

private theorem box5620_15_gram214_run : box5620_15_gram212_right.bind (run row5620Orientation.signs 15 0x803121303210423021303210a063409172902130a697a397329670939063) = box5620_15_gram214_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x803121303210423021303210a063409172902130a697a397329670939063 box5620_15_gram214_run0_eq (box5620_15_gram214_run8_eq)

private def box5620_15_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram214_run8 0 0 7 9 (-63593088021572) false).map Grid.toRows)
private def box5620_15_gram214_left : Option (Grid 12) := box5620_15_gram214_leftRows.map Grid.ofRows
private theorem box5620_15_gram214_left_eq : splitChild? row5620Orientation.signs box5620_15_gram214_run8 0 0 7 9 (-63593088021572) false = box5620_15_gram214_left := by decide +kernel

private def box5620_15_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram214_run8 0 0 7 9 (-63593088021572) true).map Grid.toRows)
private def box5620_15_gram214_right : Option (Grid 12) := box5620_15_gram214_rightRows.map Grid.ofRows
private theorem box5620_15_gram214_right_eq : splitChild? row5620Orientation.signs box5620_15_gram214_run8 0 0 7 9 (-63593088021572) true = box5620_15_gram214_right := by decide +kernel

private def box5620_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram214_left.bind (run row5620Orientation.signs 8 0xa29772a5b9737590b387a29595a0a29772a5a063506265a7a697a397a097609787967693))).map Grid.toRows)
private def box5620_15_gram215_run0 : Option (Grid 12) := box5620_15_gram215_run0Rows.map Grid.ofRows
private theorem box5620_15_gram215_run0_eq : (box5620_15_gram214_left.bind (run row5620Orientation.signs 8 0xa29772a5b9737590b387a29595a0a29772a5a063506265a7a697a397a097609787967693)) = box5620_15_gram215_run0 := by decide +kernel

private def box5620_15_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram215_run0.bind (run row5620Orientation.signs 8 0xa29772a5b9737590b387a29595a0a29772a5a063))).map Grid.toRows)
private def box5620_15_gram215_run8 : Option (Grid 12) := box5620_15_gram215_run8Rows.map Grid.ofRows
private theorem box5620_15_gram215_run8_eq : (box5620_15_gram215_run0.bind (run row5620Orientation.signs 8 0xa29772a5b9737590b387a29595a0a29772a5a063)) = box5620_15_gram215_run8 := by decide +kernel

private def box5620_15_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram215_run8.bind (run row5620Orientation.signs 2 0xa29772a5))).map Grid.toRows)
private def box5620_15_gram215_run16 : Option (Grid 12) := box5620_15_gram215_run16Rows.map Grid.ofRows
private theorem box5620_15_gram215_run16_eq : (box5620_15_gram215_run8.bind (run row5620Orientation.signs 2 0xa29772a5)) = box5620_15_gram215_run16 := by decide +kernel

private theorem box5620_15_gram215_run : box5620_15_gram214_left.bind (run row5620Orientation.signs 18 0xa29772a5b9737590b387a29595a0a29772a5a063506265a7a697a397a097609787967693) = box5620_15_gram215_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0xa29772a5b9737590b387a29595a0a29772a5a063506265a7a697a397a097609787967693 box5620_15_gram215_run0_eq (run_from_eq row5620Orientation.signs 8 2 0xa29772a5b9737590b387a29595a0a29772a5a063 box5620_15_gram215_run8_eq (box5620_15_gram215_run16_eq))

private def box5620_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram215_run16 0 0 1 9 (59783816569271) false).map Grid.toRows)
private def box5620_15_gram215_left : Option (Grid 12) := box5620_15_gram215_leftRows.map Grid.ofRows
private theorem box5620_15_gram215_left_eq : splitChild? row5620Orientation.signs box5620_15_gram215_run16 0 0 1 9 (59783816569271) false = box5620_15_gram215_left := by decide +kernel

private def box5620_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram215_run16 0 0 1 9 (59783816569271) true).map Grid.toRows)
private def box5620_15_gram215_right : Option (Grid 12) := box5620_15_gram215_rightRows.map Grid.ofRows
private theorem box5620_15_gram215_right_eq : splitChild? row5620Orientation.signs box5620_15_gram215_run16 0 0 1 9 (59783816569271) true = box5620_15_gram215_right := by decide +kernel

private def box5620_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram215_left.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a582944283a17380627491a297719672a58294b4834283824380434391829142914091))).map Grid.toRows)
private def box5620_15_gram216_run0 : Option (Grid 12) := box5620_15_gram216_run0Rows.map Grid.ofRows
private theorem box5620_15_gram216_run0_eq : (box5620_15_gram215_left.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a582944283a17380627491a297719672a58294b4834283824380434391829142914091)) = box5620_15_gram216_run0 := by decide +kernel

private def box5620_15_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram216_run0.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a582944283a17380627491a297719672a58294))).map Grid.toRows)
private def box5620_15_gram216_run8 : Option (Grid 12) := box5620_15_gram216_run8Rows.map Grid.ofRows
private theorem box5620_15_gram216_run8_eq : (box5620_15_gram216_run0.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a582944283a17380627491a297719672a58294)) = box5620_15_gram216_run8 := by decide +kernel

private def box5620_15_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram216_run8.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a58294))).map Grid.toRows)
private def box5620_15_gram216_run16 : Option (Grid 12) := box5620_15_gram216_run16Rows.map Grid.ofRows
private theorem box5620_15_gram216_run16_eq : (box5620_15_gram216_run8.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a58294)) = box5620_15_gram216_run16 := by decide +kernel

private def box5620_15_gram216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram216_run16.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a582948194))).map Grid.toRows)
private def box5620_15_gram216_run24 : Option (Grid 12) := box5620_15_gram216_run24Rows.map Grid.ofRows
private theorem box5620_15_gram216_run24_eq : (box5620_15_gram216_run16.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a582948194)) = box5620_15_gram216_run24 := by decide +kernel

private def box5620_15_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram216_run24.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130))).map Grid.toRows)
private def box5620_15_gram216_run32 : Option (Grid 12) := box5620_15_gram216_run32Rows.map Grid.ofRows
private theorem box5620_15_gram216_run32_eq : (box5620_15_gram216_run24.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130)) = box5620_15_gram216_run32 := by decide +kernel

private def box5620_15_gram216_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram216_run32.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b9728162))).map Grid.toRows)
private def box5620_15_gram216_run40 : Option (Grid 12) := box5620_15_gram216_run40Rows.map Grid.ofRows
private theorem box5620_15_gram216_run40_eq : (box5620_15_gram216_run32.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b9728162)) = box5620_15_gram216_run40 := by decide +kernel

private def box5620_15_gram216_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram216_run40.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194))).map Grid.toRows)
private def box5620_15_gram216_run48 : Option (Grid 12) := box5620_15_gram216_run48Rows.map Grid.ofRows
private theorem box5620_15_gram216_run48_eq : (box5620_15_gram216_run40.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194)) = box5620_15_gram216_run48 := by decide +kernel

private def box5620_15_gram216_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram216_run48.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297))).map Grid.toRows)
private def box5620_15_gram216_run56 : Option (Grid 12) := box5620_15_gram216_run56Rows.map Grid.ofRows
private theorem box5620_15_gram216_run56_eq : (box5620_15_gram216_run48.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297)) = box5620_15_gram216_run56 := by decide +kernel

private def box5620_15_gram216_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram216_run56.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291))).map Grid.toRows)
private def box5620_15_gram216_run64 : Option (Grid 12) := box5620_15_gram216_run64Rows.map Grid.ofRows
private theorem box5620_15_gram216_run64_eq : (box5620_15_gram216_run56.bind (run row5620Orientation.signs 8 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291)) = box5620_15_gram216_run64 := by decide +kernel

private def box5620_15_gram216_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram216_run64.bind (run row5620Orientation.signs 7 0x82b7b2978796928672a5a29598b4))).map Grid.toRows)
private def box5620_15_gram216_run72 : Option (Grid 12) := box5620_15_gram216_run72Rows.map Grid.ofRows
private theorem box5620_15_gram216_run72_eq : (box5620_15_gram216_run64.bind (run row5620Orientation.signs 7 0x82b7b2978796928672a5a29598b4)) = box5620_15_gram216_run72 := by decide +kernel

private theorem box5620_15_gram216_run : box5620_15_gram215_left.bind (run row5620Orientation.signs 79 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a582944283a17380627491a297719672a58294b4834283824380434391829142914091) = box5620_15_gram216_run72 :=
  run_from_eq row5620Orientation.signs 8 71 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a582944283a17380627491a297719672a58294b4834283824380434391829142914091 box5620_15_gram216_run0_eq (run_from_eq row5620Orientation.signs 8 63 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a582944283a17380627491a297719672a58294 box5620_15_gram216_run8_eq (run_from_eq row5620Orientation.signs 8 55 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a58294 box5620_15_gram216_run16_eq (run_from_eq row5620Orientation.signs 8 47 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a582948194 box5620_15_gram216_run24_eq (run_from_eq row5620Orientation.signs 8 39 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130 box5620_15_gram216_run32_eq (run_from_eq row5620Orientation.signs 8 31 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b9728162 box5620_15_gram216_run40_eq (run_from_eq row5620Orientation.signs 8 23 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194 box5620_15_gram216_run48_eq (run_from_eq row5620Orientation.signs 8 15 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297 box5620_15_gram216_run56_eq (run_from_eq row5620Orientation.signs 8 7 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291 box5620_15_gram216_run64_eq (box5620_15_gram216_run72_eq)))))))))

def box5620_15_gram216 : Tree 12 := .close 79 0x82b7b2978796928672a5a29598b4b98487b3b48395a2b492b97298324291984143217590729021303210b397b297a29783963296928672a5a29582948194b984b274b483428395a27492b97281629832a291429198414321729081302130b387879683963296928672a5829481944283b243806298418130a29772a582944283a17380627491a297719672a58294b4834283824380434391829142914091
private theorem box5620_15_gram216_checked : box5620_15_gram216.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram215_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram216_run (by decide +kernel)

private def box5620_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram215_right.bind (run row5620Orientation.signs 8 0x98428291429192819841982181302130839632969286829481948062984181308294819442838243804380624391829142914091))).map Grid.toRows)
private def box5620_15_gram217_run0 : Option (Grid 12) := box5620_15_gram217_run0Rows.map Grid.ofRows
private theorem box5620_15_gram217_run0_eq : (box5620_15_gram215_right.bind (run row5620Orientation.signs 8 0x98428291429192819841982181302130839632969286829481948062984181308294819442838243804380624391829142914091)) = box5620_15_gram217_run0 := by decide +kernel

private def box5620_15_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram217_run0.bind (run row5620Orientation.signs 8 0x984282914291928198419821813021308396329692868294819480629841813082948194))).map Grid.toRows)
private def box5620_15_gram217_run8 : Option (Grid 12) := box5620_15_gram217_run8Rows.map Grid.ofRows
private theorem box5620_15_gram217_run8_eq : (box5620_15_gram217_run0.bind (run row5620Orientation.signs 8 0x984282914291928198419821813021308396329692868294819480629841813082948194)) = box5620_15_gram217_run8 := by decide +kernel

private def box5620_15_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram217_run8.bind (run row5620Orientation.signs 8 0x9842829142919281984198218130213083963296))).map Grid.toRows)
private def box5620_15_gram217_run16 : Option (Grid 12) := box5620_15_gram217_run16Rows.map Grid.ofRows
private theorem box5620_15_gram217_run16_eq : (box5620_15_gram217_run8.bind (run row5620Orientation.signs 8 0x9842829142919281984198218130213083963296)) = box5620_15_gram217_run16 := by decide +kernel

private def box5620_15_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram217_run16.bind (run row5620Orientation.signs 2 0x98428291))).map Grid.toRows)
private def box5620_15_gram217_run24 : Option (Grid 12) := box5620_15_gram217_run24Rows.map Grid.ofRows
private theorem box5620_15_gram217_run24_eq : (box5620_15_gram217_run16.bind (run row5620Orientation.signs 2 0x98428291)) = box5620_15_gram217_run24 := by decide +kernel

private theorem box5620_15_gram217_run : box5620_15_gram215_right.bind (run row5620Orientation.signs 26 0x98428291429192819841982181302130839632969286829481948062984181308294819442838243804380624391829142914091) = box5620_15_gram217_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x98428291429192819841982181302130839632969286829481948062984181308294819442838243804380624391829142914091 box5620_15_gram217_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x984282914291928198419821813021308396329692868294819480629841813082948194 box5620_15_gram217_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x9842829142919281984198218130213083963296 box5620_15_gram217_run16_eq (box5620_15_gram217_run24_eq)))

def box5620_15_gram217 : Tree 12 := .close 26 0x98428291429192819841982181302130839632969286829481948062984181308294819442838243804380624391829142914091
private theorem box5620_15_gram217_checked : box5620_15_gram217.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram215_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram217_run (by decide +kernel)

def box5620_15_gram215 : Tree 12 := .split 18 0xa29772a5b9737590b387a29595a0a29772a5a063506265a7a697a397a097609787967693 1 9 (59783816569271) box5620_15_gram216 box5620_15_gram217
private theorem box5620_15_gram215_checked : box5620_15_gram215.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram214_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram215_run box5620_15_gram215_left_eq box5620_15_gram215_right_eq box5620_15_gram216_checked box5620_15_gram217_checked

private def box5620_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram214_right.bind (run row5620Orientation.signs 8 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973a173a0635062729065a7a697a397a0976097b387879671967693a09370939073))).map Grid.toRows)
private def box5620_15_gram218_run0 : Option (Grid 12) := box5620_15_gram218_run0Rows.map Grid.ofRows
private theorem box5620_15_gram218_run0_eq : (box5620_15_gram214_right.bind (run row5620Orientation.signs 8 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973a173a0635062729065a7a697a397a0976097b387879671967693a09370939073)) = box5620_15_gram218_run0 := by decide +kernel

private def box5620_15_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram218_run0.bind (run row5620Orientation.signs 8 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973a173a0635062729065a7a697a397a097))).map Grid.toRows)
private def box5620_15_gram218_run8 : Option (Grid 12) := box5620_15_gram218_run8Rows.map Grid.ofRows
private theorem box5620_15_gram218_run8_eq : (box5620_15_gram218_run0.bind (run row5620Orientation.signs 8 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973a173a0635062729065a7a697a397a097)) = box5620_15_gram218_run8 := by decide +kernel

private def box5620_15_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram218_run8.bind (run row5620Orientation.signs 8 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973))).map Grid.toRows)
private def box5620_15_gram218_run16 : Option (Grid 12) := box5620_15_gram218_run16Rows.map Grid.ofRows
private theorem box5620_15_gram218_run16_eq : (box5620_15_gram218_run8.bind (run row5620Orientation.signs 8 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973)) = box5620_15_gram218_run16 := by decide +kernel

private def box5620_15_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram218_run16.bind (run row5620Orientation.signs 7 0xb38787b3506265a7b387759095a0))).map Grid.toRows)
private def box5620_15_gram218_run24 : Option (Grid 12) := box5620_15_gram218_run24Rows.map Grid.ofRows
private theorem box5620_15_gram218_run24_eq : (box5620_15_gram218_run16.bind (run row5620Orientation.signs 7 0xb38787b3506265a7b387759095a0)) = box5620_15_gram218_run24 := by decide +kernel

private theorem box5620_15_gram218_run : box5620_15_gram214_right.bind (run row5620Orientation.signs 31 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973a173a0635062729065a7a697a397a0976097b387879671967693a09370939073) = box5620_15_gram218_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973a173a0635062729065a7a697a397a0976097b387879671967693a09370939073 box5620_15_gram218_run0_eq (run_from_eq row5620Orientation.signs 8 15 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973a173a0635062729065a7a697a397a097 box5620_15_gram218_run8_eq (run_from_eq row5620Orientation.signs 8 7 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973 box5620_15_gram218_run16_eq (box5620_15_gram218_run24_eq)))

private def box5620_15_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram218_run24 0 0 1 9 (59783816569271) false).map Grid.toRows)
private def box5620_15_gram218_left : Option (Grid 12) := box5620_15_gram218_leftRows.map Grid.ofRows
private theorem box5620_15_gram218_left_eq : splitChild? row5620Orientation.signs box5620_15_gram218_run24 0 0 1 9 (59783816569271) false = box5620_15_gram218_left := by decide +kernel

private def box5620_15_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram218_run24 0 0 1 9 (59783816569271) true).map Grid.toRows)
private def box5620_15_gram218_right : Option (Grid 12) := box5620_15_gram218_rightRows.map Grid.ofRows
private theorem box5620_15_gram218_right_eq : splitChild? row5620Orientation.signs box5620_15_gram218_run24 0 0 1 9 (59783816569271) true = box5620_15_gram218_right := by decide +kernel

private def box5620_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram218_left.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590a29772a5a295829487b3b4834283b073824380434391a2914291409195a07590))).map Grid.toRows)
private def box5620_15_gram219_run0 : Option (Grid 12) := box5620_15_gram219_run0Rows.map Grid.ofRows
private theorem box5620_15_gram219_run0_eq : (box5620_15_gram218_left.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590a29772a5a295829487b3b4834283b073824380434391a2914291409195a07590)) = box5620_15_gram219_run0 := by decide +kernel

private def box5620_15_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram219_run0.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590a29772a5a295829487b3b4834283b073))).map Grid.toRows)
private def box5620_15_gram219_run8 : Option (Grid 12) := box5620_15_gram219_run8Rows.map Grid.ofRows
private theorem box5620_15_gram219_run8_eq : (box5620_15_gram219_run0.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590a29772a5a295829487b3b4834283b073)) = box5620_15_gram219_run8 := by decide +kernel

private def box5620_15_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram219_run8.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590))).map Grid.toRows)
private def box5620_15_gram219_run16 : Option (Grid 12) := box5620_15_gram219_run16Rows.map Grid.ofRows
private theorem box5620_15_gram219_run16_eq : (box5620_15_gram219_run8.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590)) = box5620_15_gram219_run16 := by decide +kernel

private def box5620_15_gram219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram219_run16.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297))).map Grid.toRows)
private def box5620_15_gram219_run24 : Option (Grid 12) := box5620_15_gram219_run24Rows.map Grid.ofRows
private theorem box5620_15_gram219_run24_eq : (box5620_15_gram219_run16.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297)) = box5620_15_gram219_run24 := by decide +kernel

private def box5620_15_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram219_run24.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b97290728062))).map Grid.toRows)
private def box5620_15_gram219_run32 : Option (Grid 12) := box5620_15_gram219_run32Rows.map Grid.ofRows
private theorem box5620_15_gram219_run32_eq : (box5620_15_gram219_run24.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b97290728062)) = box5620_15_gram219_run32 := by decide +kernel

private def box5620_15_gram219_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram219_run32.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194))).map Grid.toRows)
private def box5620_15_gram219_run40 : Option (Grid 12) := box5620_15_gram219_run40Rows.map Grid.ofRows
private theorem box5620_15_gram219_run40_eq : (box5620_15_gram219_run32.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194)) = box5620_15_gram219_run40 := by decide +kernel

private def box5620_15_gram219_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram219_run40.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b297))).map Grid.toRows)
private def box5620_15_gram219_run48 : Option (Grid 12) := box5620_15_gram219_run48Rows.map Grid.ofRows
private theorem box5620_15_gram219_run48_eq : (box5620_15_gram219_run40.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b297)) = box5620_15_gram219_run48 := by decide +kernel

private def box5620_15_gram219_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram219_run48.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b9729072986242914091984174214321))).map Grid.toRows)
private def box5620_15_gram219_run56 : Option (Grid 12) := box5620_15_gram219_run56Rows.map Grid.ofRows
private theorem box5620_15_gram219_run56_eq : (box5620_15_gram219_run48.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092b9729072986242914091984174214321)) = box5620_15_gram219_run56 := by decide +kernel

private def box5620_15_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram219_run56.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092))).map Grid.toRows)
private def box5620_15_gram219_run64 : Option (Grid 12) := box5620_15_gram219_run64Rows.map Grid.ofRows
private theorem box5620_15_gram219_run64_eq : (box5620_15_gram219_run56.bind (run row5620Orientation.signs 8 0xb084b074b483b4927492b09280924092)) = box5620_15_gram219_run64 := by decide +kernel

private theorem box5620_15_gram219_run : box5620_15_gram218_left.bind (run row5620Orientation.signs 72 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590a29772a5a295829487b3b4834283b073824380434391a2914291409195a07590) = box5620_15_gram219_run64 :=
  run_from_eq row5620Orientation.signs 8 64 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590a29772a5a295829487b3b4834283b073824380434391a2914291409195a07590 box5620_15_gram219_run0_eq (run_from_eq row5620Orientation.signs 8 56 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590a29772a5a295829487b3b4834283b073 box5620_15_gram219_run8_eq (run_from_eq row5620Orientation.signs 8 48 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590 box5620_15_gram219_run16_eq (run_from_eq row5620Orientation.signs 8 40 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297 box5620_15_gram219_run24_eq (run_from_eq row5620Orientation.signs 8 32 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b97290728062 box5620_15_gram219_run32_eq (run_from_eq row5620Orientation.signs 8 24 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194 box5620_15_gram219_run40_eq (run_from_eq row5620Orientation.signs 8 16 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b297 box5620_15_gram219_run48_eq (run_from_eq row5620Orientation.signs 8 8 0xb084b074b483b4927492b09280924092b9729072986242914091984174214321 box5620_15_gram219_run56_eq (box5620_15_gram219_run64_eq))))))))

def box5620_15_gram219 : Tree 12 := .close 72 0xb084b074b483b4927492b09280924092b972907298624291409198417421432172902190b98092708130321083b7b2973297b097b3878796928672a582948194b984b0934283b0437092b972907280629832749142919841927081302130a297329772a5829442834083b24380627590a29772a5a295829487b3b4834283b073824380434391a2914291409195a07590
private theorem box5620_15_gram219_checked : box5620_15_gram219.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram218_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram219_run (by decide +kernel)

private def box5620_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram218_right.bind (run row5620Orientation.signs 8 0x9841982181302130321083b78796329692868294819421944283806298324291984132408130213083963296928682944283408382438043806243918291429140919841))).map Grid.toRows)
private def box5620_15_gram220_run0 : Option (Grid 12) := box5620_15_gram220_run0Rows.map Grid.ofRows
private theorem box5620_15_gram220_run0_eq : (box5620_15_gram218_right.bind (run row5620Orientation.signs 8 0x9841982181302130321083b78796329692868294819421944283806298324291984132408130213083963296928682944283408382438043806243918291429140919841)) = box5620_15_gram220_run0 := by decide +kernel

private def box5620_15_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram220_run0.bind (run row5620Orientation.signs 8 0x9841982181302130321083b787963296928682948194219442838062983242919841324081302130839632969286829442834083))).map Grid.toRows)
private def box5620_15_gram220_run8 : Option (Grid 12) := box5620_15_gram220_run8Rows.map Grid.ofRows
private theorem box5620_15_gram220_run8_eq : (box5620_15_gram220_run0.bind (run row5620Orientation.signs 8 0x9841982181302130321083b787963296928682948194219442838062983242919841324081302130839632969286829442834083)) = box5620_15_gram220_run8 := by decide +kernel

private def box5620_15_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram220_run8.bind (run row5620Orientation.signs 8 0x9841982181302130321083b7879632969286829481942194428380629832429198413240))).map Grid.toRows)
private def box5620_15_gram220_run16 : Option (Grid 12) := box5620_15_gram220_run16Rows.map Grid.ofRows
private theorem box5620_15_gram220_run16_eq : (box5620_15_gram220_run8.bind (run row5620Orientation.signs 8 0x9841982181302130321083b7879632969286829481942194428380629832429198413240)) = box5620_15_gram220_run16 := by decide +kernel

private def box5620_15_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram220_run16.bind (run row5620Orientation.signs 8 0x9841982181302130321083b78796329692868294))).map Grid.toRows)
private def box5620_15_gram220_run24 : Option (Grid 12) := box5620_15_gram220_run24Rows.map Grid.ofRows
private theorem box5620_15_gram220_run24_eq : (box5620_15_gram220_run16.bind (run row5620Orientation.signs 8 0x9841982181302130321083b78796329692868294)) = box5620_15_gram220_run24 := by decide +kernel

private def box5620_15_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram220_run24.bind (run row5620Orientation.signs 2 0x98419821))).map Grid.toRows)
private def box5620_15_gram220_run32 : Option (Grid 12) := box5620_15_gram220_run32Rows.map Grid.ofRows
private theorem box5620_15_gram220_run32_eq : (box5620_15_gram220_run24.bind (run row5620Orientation.signs 2 0x98419821)) = box5620_15_gram220_run32 := by decide +kernel

private theorem box5620_15_gram220_run : box5620_15_gram218_right.bind (run row5620Orientation.signs 34 0x9841982181302130321083b78796329692868294819421944283806298324291984132408130213083963296928682944283408382438043806243918291429140919841) = box5620_15_gram220_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x9841982181302130321083b78796329692868294819421944283806298324291984132408130213083963296928682944283408382438043806243918291429140919841 box5620_15_gram220_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x9841982181302130321083b787963296928682948194219442838062983242919841324081302130839632969286829442834083 box5620_15_gram220_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x9841982181302130321083b7879632969286829481942194428380629832429198413240 box5620_15_gram220_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x9841982181302130321083b78796329692868294 box5620_15_gram220_run24_eq (box5620_15_gram220_run32_eq))))

def box5620_15_gram220 : Tree 12 := .close 34 0x9841982181302130321083b78796329692868294819421944283806298324291984132408130213083963296928682944283408382438043806243918291429140919841
private theorem box5620_15_gram220_checked : box5620_15_gram220.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram218_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram220_run (by decide +kernel)

def box5620_15_gram218 : Tree 12 := .split 31 0xb38787b3506265a7b387759095a0506265a77590816295a0827687b3b973a173a0635062729065a7a697a397a0976097b387879671967693a09370939073 1 9 (59783816569271) box5620_15_gram219 box5620_15_gram220
private theorem box5620_15_gram218_checked : box5620_15_gram218.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram214_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram218_run box5620_15_gram218_left_eq box5620_15_gram218_right_eq box5620_15_gram219_checked box5620_15_gram220_checked

def box5620_15_gram214 : Tree 12 := .split 15 0x803121303210423021303210a063409172902130a697a397329670939063 7 9 (-63593088021572) box5620_15_gram215 box5620_15_gram218
private theorem box5620_15_gram214_checked : box5620_15_gram214.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram212_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram214_run box5620_15_gram214_left_eq box5620_15_gram214_right_eq box5620_15_gram215_checked box5620_15_gram218_checked

def box5620_15_gram212 : Tree 12 := .split 4 0x4290819443914091 3 9 (-147209565876112) box5620_15_gram213 box5620_15_gram214
private theorem box5620_15_gram212_checked : box5620_15_gram212.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram204_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram212_run box5620_15_gram212_left_eq box5620_15_gram212_right_eq box5620_15_gram213_checked box5620_15_gram214_checked

def box5620_15_gram204 : Tree 12 := .split 1 0xa397 1 9 (49814668364048) box5620_15_gram205 box5620_15_gram212
theorem box5620_15_gram204_checked : box5620_15_gram204.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram203_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram204_run box5620_15_gram204_left_eq box5620_15_gram204_right_eq box5620_15_gram205_checked box5620_15_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
