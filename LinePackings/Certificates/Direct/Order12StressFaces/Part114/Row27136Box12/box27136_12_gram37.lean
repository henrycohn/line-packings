module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

/-! # Gram checks for row 27136 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_12_gram37_run : box27136_12_gram36_left.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram36_left :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram36_left

private def box27136_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram36_left 0 0 4 7 (-68603882421915) false).map Grid.toRows)
private def box27136_12_gram37_left : Option (Grid 12) := box27136_12_gram37_leftRows.map Grid.ofRows
private theorem box27136_12_gram37_left_eq : splitChild? row27136Orientation.signs box27136_12_gram36_left 0 0 4 7 (-68603882421915) false = box27136_12_gram37_left := by decide +kernel

private def box27136_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram36_left 0 0 4 7 (-68603882421915) true).map Grid.toRows)
private def box27136_12_gram37_right : Option (Grid 12) := box27136_12_gram37_rightRows.map Grid.ofRows
private theorem box27136_12_gram37_right_eq : splitChild? row27136Orientation.signs box27136_12_gram36_left 0 0 4 7 (-68603882421915) true = box27136_12_gram37_right := by decide +kernel

private def box27136_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram37_left.bind (run row27136Orientation.signs 10 0x9043b1a571a46394a1947194a094a97493747043))).map Grid.toRows)
private def box27136_12_gram38_run0 : Option (Grid 12) := box27136_12_gram38_run0Rows.map Grid.ofRows
private theorem box27136_12_gram38_run0_eq : (box27136_12_gram37_left.bind (run row27136Orientation.signs 10 0x9043b1a571a46394a1947194a094a97493747043)) = box27136_12_gram38_run0 := by decide +kernel

private theorem box27136_12_gram38_run : box27136_12_gram37_left.bind (run row27136Orientation.signs 10 0x9043b1a571a46394a1947194a094a97493747043) = box27136_12_gram38_run0 :=
  box27136_12_gram38_run0_eq

private def box27136_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram38_run0 0 0 3 7 (130742704493633) false).map Grid.toRows)
private def box27136_12_gram38_left : Option (Grid 12) := box27136_12_gram38_leftRows.map Grid.ofRows
private theorem box27136_12_gram38_left_eq : splitChild? row27136Orientation.signs box27136_12_gram38_run0 0 0 3 7 (130742704493633) false = box27136_12_gram38_left := by decide +kernel

private def box27136_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram38_run0 0 0 3 7 (130742704493633) true).map Grid.toRows)
private def box27136_12_gram38_right : Option (Grid 12) := box27136_12_gram38_rightRows.map Grid.ofRows
private theorem box27136_12_gram38_right_eq : splitChild? row27136Orientation.signs box27136_12_gram38_run0 0 0 3 7 (130742704493633) true = box27136_12_gram38_right := by decide +kernel

private theorem box27136_12_gram39_run : box27136_12_gram38_left.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram38_left :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram38_left

private def box27136_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram38_left 0 0 4 7 (-75606502578158) false).map Grid.toRows)
private def box27136_12_gram39_left : Option (Grid 12) := box27136_12_gram39_leftRows.map Grid.ofRows
private theorem box27136_12_gram39_left_eq : splitChild? row27136Orientation.signs box27136_12_gram38_left 0 0 4 7 (-75606502578158) false = box27136_12_gram39_left := by decide +kernel

private def box27136_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram38_left 0 0 4 7 (-75606502578158) true).map Grid.toRows)
private def box27136_12_gram39_right : Option (Grid 12) := box27136_12_gram39_rightRows.map Grid.ofRows
private theorem box27136_12_gram39_right_eq : splitChild? row27136Orientation.signs box27136_12_gram38_left 0 0 4 7 (-75606502578158) true = box27136_12_gram39_right := by decide +kernel

private def box27136_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram39_left.bind (run row27136Orientation.signs 32 0x20b6b296b0966094b9a3607270629271219076a964a9b0a9a69764979276a6b3ba53ba51b051a34150416370762063a960a9b198a697a974a174a074b9a397837692607254a19271219097a471947094a9749374a1749174907471437043))).map Grid.toRows)
private def box27136_12_gram40_run0 : Option (Grid 12) := box27136_12_gram40_run0Rows.map Grid.ofRows
private theorem box27136_12_gram40_run0_eq : (box27136_12_gram39_left.bind (run row27136Orientation.signs 32 0x20b6b296b0966094b9a3607270629271219076a964a9b0a9a69764979276a6b3ba53ba51b051a34150416370762063a960a9b198a697a974a174a074b9a397837692607254a19271219097a471947094a9749374a1749174907471437043)) = box27136_12_gram40_run0 := by decide +kernel

private def box27136_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram40_run0.bind (run row27136Orientation.signs 15 0x20b6b296b0966094b9a3607270629271219076a964a9b0a9a69764979276))).map Grid.toRows)
private def box27136_12_gram40_run32 : Option (Grid 12) := box27136_12_gram40_run32Rows.map Grid.ofRows
private theorem box27136_12_gram40_run32_eq : (box27136_12_gram40_run0.bind (run row27136Orientation.signs 15 0x20b6b296b0966094b9a3607270629271219076a964a9b0a9a69764979276)) = box27136_12_gram40_run32 := by decide +kernel

private theorem box27136_12_gram40_run : box27136_12_gram39_left.bind (run row27136Orientation.signs 47 0x20b6b296b0966094b9a3607270629271219076a964a9b0a9a69764979276a6b3ba53ba51b051a34150416370762063a960a9b198a697a974a174a074b9a397837692607254a19271219097a471947094a9749374a1749174907471437043) = box27136_12_gram40_run32 :=
  run_from_eq row27136Orientation.signs 32 15 0x20b6b296b0966094b9a3607270629271219076a964a9b0a9a69764979276a6b3ba53ba51b051a34150416370762063a960a9b198a697a974a174a074b9a397837692607254a19271219097a471947094a9749374a1749174907471437043 box27136_12_gram40_run0_eq (box27136_12_gram40_run32_eq)

def box27136_12_gram40 : Tree 12 := .close 47 0x20b6b296b0966094b9a3607270629271219076a964a9b0a9a69764979276a6b3ba53ba51b051a34150416370762063a960a9b198a697a974a174a074b9a397837692607254a19271219097a471947094a9749374a1749174907471437043
private theorem box27136_12_gram40_checked : box27136_12_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram40_run (by decide +kernel)

private def box27136_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram39_right.bind (run row27136Orientation.signs 9 0xb05150419276769254a171a4a1749174a074))).map Grid.toRows)
private def box27136_12_gram41_run0 : Option (Grid 12) := box27136_12_gram41_run0Rows.map Grid.ofRows
private theorem box27136_12_gram41_run0_eq : (box27136_12_gram39_right.bind (run row27136Orientation.signs 9 0xb05150419276769254a171a4a1749174a074)) = box27136_12_gram41_run0 := by decide +kernel

private theorem box27136_12_gram41_run : box27136_12_gram39_right.bind (run row27136Orientation.signs 9 0xb05150419276769254a171a4a1749174a074) = box27136_12_gram41_run0 :=
  box27136_12_gram41_run0_eq

private def box27136_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram41_run0 0 0 3 7 (125182144105418) false).map Grid.toRows)
private def box27136_12_gram41_left : Option (Grid 12) := box27136_12_gram41_leftRows.map Grid.ofRows
private theorem box27136_12_gram41_left_eq : splitChild? row27136Orientation.signs box27136_12_gram41_run0 0 0 3 7 (125182144105418) false = box27136_12_gram41_left := by decide +kernel

private def box27136_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram41_run0 0 0 3 7 (125182144105418) true).map Grid.toRows)
private def box27136_12_gram41_right : Option (Grid 12) := box27136_12_gram41_rightRows.map Grid.ofRows
private theorem box27136_12_gram41_right_eq : splitChild? row27136Orientation.signs box27136_12_gram41_run0 0 0 3 7 (125182144105418) true = box27136_12_gram41_right := by decide +kernel

private def box27136_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram41_left.bind (run row27136Orientation.signs 21 0xb9a0b4a0b0a9b498a974b9a3b0a3b073ba5384919781ba51a341a041b198a174b783b973847381737143))).map Grid.toRows)
private def box27136_12_gram42_run0 : Option (Grid 12) := box27136_12_gram42_run0Rows.map Grid.ofRows
private theorem box27136_12_gram42_run0_eq : (box27136_12_gram41_left.bind (run row27136Orientation.signs 21 0xb9a0b4a0b0a9b498a974b9a3b0a3b073ba5384919781ba51a341a041b198a174b783b973847381737143)) = box27136_12_gram42_run0 := by decide +kernel

private theorem box27136_12_gram42_run : box27136_12_gram41_left.bind (run row27136Orientation.signs 21 0xb9a0b4a0b0a9b498a974b9a3b0a3b073ba5384919781ba51a341a041b198a174b783b973847381737143) = box27136_12_gram42_run0 :=
  box27136_12_gram42_run0_eq

private def box27136_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram42_run0 0 0 4 7 (-72105192500037) false).map Grid.toRows)
private def box27136_12_gram42_left : Option (Grid 12) := box27136_12_gram42_leftRows.map Grid.ofRows
private theorem box27136_12_gram42_left_eq : splitChild? row27136Orientation.signs box27136_12_gram42_run0 0 0 4 7 (-72105192500037) false = box27136_12_gram42_left := by decide +kernel

private def box27136_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram42_run0 0 0 4 7 (-72105192500037) true).map Grid.toRows)
private def box27136_12_gram42_right : Option (Grid 12) := box27136_12_gram42_rightRows.map Grid.ofRows
private theorem box27136_12_gram42_right_eq : splitChild? row27136Orientation.signs box27136_12_gram42_run0 0 0 4 7 (-72105192500037) true = box27136_12_gram42_right := by decide +kernel

private def box27136_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram42_left.bind (run row27136Orientation.signs 19 0xb1a5ba74b4a0b740b0a9b498b198b4a7ba97b784a974a174907484738173b07371437043b740))).map Grid.toRows)
private def box27136_12_gram43_run0 : Option (Grid 12) := box27136_12_gram43_run0Rows.map Grid.ofRows
private theorem box27136_12_gram43_run0_eq : (box27136_12_gram42_left.bind (run row27136Orientation.signs 19 0xb1a5ba74b4a0b740b0a9b498b198b4a7ba97b784a974a174907484738173b07371437043b740)) = box27136_12_gram43_run0 := by decide +kernel

private theorem box27136_12_gram43_run : box27136_12_gram42_left.bind (run row27136Orientation.signs 19 0xb1a5ba74b4a0b740b0a9b498b198b4a7ba97b784a974a174907484738173b07371437043b740) = box27136_12_gram43_run0 :=
  box27136_12_gram43_run0_eq

def box27136_12_gram43 : Tree 12 := .close 19 0xb1a5ba74b4a0b740b0a9b498b198b4a7ba97b784a974a174907484738173b07371437043b740
private theorem box27136_12_gram43_checked : box27136_12_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram43_run (by decide +kernel)

private def box27136_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram42_right.bind (run row27136Orientation.signs 12 0xb1a5ba74b7a0b4a0b0a9b498b198a0748173714370438471))).map Grid.toRows)
private def box27136_12_gram44_run0 : Option (Grid 12) := box27136_12_gram44_run0Rows.map Grid.ofRows
private theorem box27136_12_gram44_run0_eq : (box27136_12_gram42_right.bind (run row27136Orientation.signs 12 0xb1a5ba74b7a0b4a0b0a9b498b198a0748173714370438471)) = box27136_12_gram44_run0 := by decide +kernel

private theorem box27136_12_gram44_run : box27136_12_gram42_right.bind (run row27136Orientation.signs 12 0xb1a5ba74b7a0b4a0b0a9b498b198a0748173714370438471) = box27136_12_gram44_run0 :=
  box27136_12_gram44_run0_eq

def box27136_12_gram44 : Tree 12 := .close 12 0xb1a5ba74b7a0b4a0b0a9b498b198a0748173714370438471
private theorem box27136_12_gram44_checked : box27136_12_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram44_run (by decide +kernel)

def box27136_12_gram42 : Tree 12 := .split 21 0xb9a0b4a0b0a9b498a974b9a3b0a3b073ba5384919781ba51a341a041b198a174b783b973847381737143 4 7 (-72105192500037) box27136_12_gram43 box27136_12_gram44
private theorem box27136_12_gram42_checked : box27136_12_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram42_run box27136_12_gram42_left_eq box27136_12_gram42_right_eq box27136_12_gram43_checked box27136_12_gram44_checked

private def box27136_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram41_right.bind (run row27136Orientation.signs 32 0x20b6b296b09660946072706276a964a9a6976497a6b39271762161b063a02190b0a960a9a69761979276b1a56174a6b3b9a3b0a3ba5376929271ba512190612063a960a9b198a69764979276a974b9a39783b0738143904376926072849192712190a974937491749074b7839783847371437043))).map Grid.toRows)
private def box27136_12_gram45_run0 : Option (Grid 12) := box27136_12_gram45_run0Rows.map Grid.ofRows
private theorem box27136_12_gram45_run0_eq : (box27136_12_gram41_right.bind (run row27136Orientation.signs 32 0x20b6b296b09660946072706276a964a9a6976497a6b39271762161b063a02190b0a960a9a69761979276b1a56174a6b3b9a3b0a3ba5376929271ba512190612063a960a9b198a69764979276a974b9a39783b0738143904376926072849192712190a974937491749074b7839783847371437043)) = box27136_12_gram45_run0 := by decide +kernel

private def box27136_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram45_run0.bind (run row27136Orientation.signs 26 0x20b6b296b09660946072706276a964a9a6976497a6b39271762161b063a02190b0a960a9a69761979276b1a56174a6b3b9a3b0a3))).map Grid.toRows)
private def box27136_12_gram45_run32 : Option (Grid 12) := box27136_12_gram45_run32Rows.map Grid.ofRows
private theorem box27136_12_gram45_run32_eq : (box27136_12_gram45_run0.bind (run row27136Orientation.signs 26 0x20b6b296b09660946072706276a964a9a6976497a6b39271762161b063a02190b0a960a9a69761979276b1a56174a6b3b9a3b0a3)) = box27136_12_gram45_run32 := by decide +kernel

private theorem box27136_12_gram45_run : box27136_12_gram41_right.bind (run row27136Orientation.signs 58 0x20b6b296b09660946072706276a964a9a6976497a6b39271762161b063a02190b0a960a9a69761979276b1a56174a6b3b9a3b0a3ba5376929271ba512190612063a960a9b198a69764979276a974b9a39783b0738143904376926072849192712190a974937491749074b7839783847371437043) = box27136_12_gram45_run32 :=
  run_from_eq row27136Orientation.signs 32 26 0x20b6b296b09660946072706276a964a9a6976497a6b39271762161b063a02190b0a960a9a69761979276b1a56174a6b3b9a3b0a3ba5376929271ba512190612063a960a9b198a69764979276a974b9a39783b0738143904376926072849192712190a974937491749074b7839783847371437043 box27136_12_gram45_run0_eq (box27136_12_gram45_run32_eq)

def box27136_12_gram45 : Tree 12 := .close 58 0x20b6b296b09660946072706276a964a9a6976497a6b39271762161b063a02190b0a960a9a69761979276b1a56174a6b3b9a3b0a3ba5376929271ba512190612063a960a9b198a69764979276a974b9a39783b0738143904376926072849192712190a974937491749074b7839783847371437043
private theorem box27136_12_gram45_checked : box27136_12_gram45.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram45_run (by decide +kernel)

def box27136_12_gram41 : Tree 12 := .split 9 0xb05150419276769254a171a4a1749174a074 3 7 (125182144105418) box27136_12_gram42 box27136_12_gram45
private theorem box27136_12_gram41_checked : box27136_12_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram41_run box27136_12_gram41_left_eq box27136_12_gram41_right_eq box27136_12_gram42_checked box27136_12_gram45_checked

def box27136_12_gram39 : Tree 12 := .split 0 0x0 4 7 (-75606502578158) box27136_12_gram40 box27136_12_gram41
private theorem box27136_12_gram39_checked : box27136_12_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram39_run box27136_12_gram39_left_eq box27136_12_gram39_right_eq box27136_12_gram40_checked box27136_12_gram41_checked

private def box27136_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram38_right.bind (run row27136Orientation.signs 21 0x732032baa297b2969276a974b9a3ba537692978192712190a974a3749374917490748173974371437043))).map Grid.toRows)
private def box27136_12_gram46_run0 : Option (Grid 12) := box27136_12_gram46_run0Rows.map Grid.ofRows
private theorem box27136_12_gram46_run0_eq : (box27136_12_gram38_right.bind (run row27136Orientation.signs 21 0x732032baa297b2969276a974b9a3ba537692978192712190a974a3749374917490748173974371437043)) = box27136_12_gram46_run0 := by decide +kernel

private theorem box27136_12_gram46_run : box27136_12_gram38_right.bind (run row27136Orientation.signs 21 0x732032baa297b2969276a974b9a3ba537692978192712190a974a3749374917490748173974371437043) = box27136_12_gram46_run0 :=
  box27136_12_gram46_run0_eq

def box27136_12_gram46 : Tree 12 := .close 21 0x732032baa297b2969276a974b9a3ba537692978192712190a974a3749374917490748173974371437043
private theorem box27136_12_gram46_checked : box27136_12_gram46.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram46_run (by decide +kernel)

def box27136_12_gram38 : Tree 12 := .split 10 0x9043b1a571a46394a1947194a094a97493747043 3 7 (130742704493633) box27136_12_gram39 box27136_12_gram46
private theorem box27136_12_gram38_checked : box27136_12_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram38_run box27136_12_gram38_left_eq box27136_12_gram38_right_eq box27136_12_gram39_checked box27136_12_gram46_checked

private def box27136_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram37_right.bind (run row27136Orientation.signs 3 0x71a4a194a974))).map Grid.toRows)
private def box27136_12_gram47_run0 : Option (Grid 12) := box27136_12_gram47_run0Rows.map Grid.ofRows
private theorem box27136_12_gram47_run0_eq : (box27136_12_gram37_right.bind (run row27136Orientation.signs 3 0x71a4a194a974)) = box27136_12_gram47_run0 := by decide +kernel

private theorem box27136_12_gram47_run : box27136_12_gram37_right.bind (run row27136Orientation.signs 3 0x71a4a194a974) = box27136_12_gram47_run0 :=
  box27136_12_gram47_run0_eq

private def box27136_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram47_run0 0 0 3 7 (130742704493633) false).map Grid.toRows)
private def box27136_12_gram47_left : Option (Grid 12) := box27136_12_gram47_leftRows.map Grid.ofRows
private theorem box27136_12_gram47_left_eq : splitChild? row27136Orientation.signs box27136_12_gram47_run0 0 0 3 7 (130742704493633) false = box27136_12_gram47_left := by decide +kernel

private def box27136_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram47_run0 0 0 3 7 (130742704493633) true).map Grid.toRows)
private def box27136_12_gram47_right : Option (Grid 12) := box27136_12_gram47_rightRows.map Grid.ofRows
private theorem box27136_12_gram47_right_eq : splitChild? row27136Orientation.signs box27136_12_gram47_run0 0 0 3 7 (130742704493633) true = box27136_12_gram47_right := by decide +kernel

private def box27136_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram47_left.bind (run row27136Orientation.signs 5 0x80432180847382738073))).map Grid.toRows)
private def box27136_12_gram48_run0 : Option (Grid 12) := box27136_12_gram48_run0Rows.map Grid.ofRows
private theorem box27136_12_gram48_run0_eq : (box27136_12_gram47_left.bind (run row27136Orientation.signs 5 0x80432180847382738073)) = box27136_12_gram48_run0 := by decide +kernel

private theorem box27136_12_gram48_run : box27136_12_gram47_left.bind (run row27136Orientation.signs 5 0x80432180847382738073) = box27136_12_gram48_run0 :=
  box27136_12_gram48_run0_eq

private def box27136_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram48_run0 0 0 4 7 (-61601262265672) false).map Grid.toRows)
private def box27136_12_gram48_left : Option (Grid 12) := box27136_12_gram48_leftRows.map Grid.ofRows
private theorem box27136_12_gram48_left_eq : splitChild? row27136Orientation.signs box27136_12_gram48_run0 0 0 4 7 (-61601262265672) false = box27136_12_gram48_left := by decide +kernel

private def box27136_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram48_run0 0 0 4 7 (-61601262265672) true).map Grid.toRows)
private def box27136_12_gram48_right : Option (Grid 12) := box27136_12_gram48_rightRows.map Grid.ofRows
private theorem box27136_12_gram48_right_eq : splitChild? row27136Orientation.signs box27136_12_gram48_run0 0 0 4 7 (-61601262265672) true = box27136_12_gram48_right := by decide +kernel

private def box27136_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram48_left.bind (run row27136Orientation.signs 9 0x32109174a041b1a571a47194a9749374a174))).map Grid.toRows)
private def box27136_12_gram49_run0 : Option (Grid 12) := box27136_12_gram49_run0Rows.map Grid.ofRows
private theorem box27136_12_gram49_run0_eq : (box27136_12_gram48_left.bind (run row27136Orientation.signs 9 0x32109174a041b1a571a47194a9749374a174)) = box27136_12_gram49_run0 := by decide +kernel

private theorem box27136_12_gram49_run : box27136_12_gram48_left.bind (run row27136Orientation.signs 9 0x32109174a041b1a571a47194a9749374a174) = box27136_12_gram49_run0 :=
  box27136_12_gram49_run0_eq

private def box27136_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram49_run0 0 0 3 7 (125182144105418) false).map Grid.toRows)
private def box27136_12_gram49_left : Option (Grid 12) := box27136_12_gram49_leftRows.map Grid.ofRows
private theorem box27136_12_gram49_left_eq : splitChild? row27136Orientation.signs box27136_12_gram49_run0 0 0 3 7 (125182144105418) false = box27136_12_gram49_left := by decide +kernel

private def box27136_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram49_run0 0 0 3 7 (125182144105418) true).map Grid.toRows)
private def box27136_12_gram49_right : Option (Grid 12) := box27136_12_gram49_rightRows.map Grid.ofRows
private theorem box27136_12_gram49_right_eq : splitChild? row27136Orientation.signs box27136_12_gram49_run0 0 0 3 7 (125182144105418) true = box27136_12_gram49_right := by decide +kernel

private def box27136_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram49_left.bind (run row27136Orientation.signs 32 0xb2a9a9b8a2b8b9a8ba98a297b2969276a974a874b9a38473ba5376929781928184718271ba5121808270a840a340b19870a4a074b97384738173807371437043))).map Grid.toRows)
private def box27136_12_gram50_run0 : Option (Grid 12) := box27136_12_gram50_run0Rows.map Grid.ofRows
private theorem box27136_12_gram50_run0_eq : (box27136_12_gram49_left.bind (run row27136Orientation.signs 32 0xb2a9a9b8a2b8b9a8ba98a297b2969276a974a874b9a38473ba5376929781928184718271ba5121808270a840a340b19870a4a074b97384738173807371437043)) = box27136_12_gram50_run0 := by decide +kernel

private theorem box27136_12_gram50_run : box27136_12_gram49_left.bind (run row27136Orientation.signs 32 0xb2a9a9b8a2b8b9a8ba98a297b2969276a974a874b9a38473ba5376929781928184718271ba5121808270a840a340b19870a4a074b97384738173807371437043) = box27136_12_gram50_run0 :=
  box27136_12_gram50_run0_eq

def box27136_12_gram50 : Tree 12 := .close 32 0xb2a9a9b8a2b8b9a8ba98a297b2969276a974a874b9a38473ba5376929781928184718271ba5121808270a840a340b19870a4a074b97384738173807371437043
private theorem box27136_12_gram50_checked : box27136_12_gram50.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram50_run (by decide +kernel)

private def box27136_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram49_right.bind (run row27136Orientation.signs 32 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a063a961a9a6976197a974a6b39781762161b02180637063a9b0a960a9b198a6976197a9746174b073814361b27692b78197819281827121808430b7a8b198b2969276b1a5a874b9a38273ba538143904380437692607292818271ba5121803270a840a3408430b19863949374a174a074b083b973847382738173807371437043))).map Grid.toRows)
private def box27136_12_gram51_run0 : Option (Grid 12) := box27136_12_gram51_run0Rows.map Grid.ofRows
private theorem box27136_12_gram51_run0_eq : (box27136_12_gram49_right.bind (run row27136Orientation.signs 32 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a063a961a9a6976197a974a6b39781762161b02180637063a9b0a960a9b198a6976197a9746174b073814361b27692b78197819281827121808430b7a8b198b2969276b1a5a874b9a38273ba538143904380437692607292818271ba5121803270a840a3408430b19863949374a174a074b083b973847382738173807371437043)) = box27136_12_gram51_run0 := by decide +kernel

private def box27136_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram51_run0.bind (run row27136Orientation.signs 32 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a063a961a9a6976197a974a6b39781762161b02180637063a9b0a960a9b198a6976197a9746174b073814361b27692b78197819281827121808430b7a8b198b296))).map Grid.toRows)
private def box27136_12_gram51_run32 : Option (Grid 12) := box27136_12_gram51_run32Rows.map Grid.ofRows
private theorem box27136_12_gram51_run32_eq : (box27136_12_gram51_run0.bind (run row27136Orientation.signs 32 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a063a961a9a6976197a974a6b39781762161b02180637063a9b0a960a9b198a6976197a9746174b073814361b27692b78197819281827121808430b7a8b198b296)) = box27136_12_gram51_run32 := by decide +kernel

private def box27136_12_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram51_run32.bind (run row27136Orientation.signs 14 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a0))).map Grid.toRows)
private def box27136_12_gram51_run64 : Option (Grid 12) := box27136_12_gram51_run64Rows.map Grid.ofRows
private theorem box27136_12_gram51_run64_eq : (box27136_12_gram51_run32.bind (run row27136Orientation.signs 14 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a0)) = box27136_12_gram51_run64 := by decide +kernel

private theorem box27136_12_gram51_run : box27136_12_gram49_right.bind (run row27136Orientation.signs 78 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a063a961a9a6976197a974a6b39781762161b02180637063a9b0a960a9b198a6976197a9746174b073814361b27692b78197819281827121808430b7a8b198b2969276b1a5a874b9a38273ba538143904380437692607292818271ba5121803270a840a3408430b19863949374a174a074b083b973847382738173807371437043) = box27136_12_gram51_run64 :=
  run_from_eq row27136Orientation.signs 32 46 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a063a961a9a6976197a974a6b39781762161b02180637063a9b0a960a9b198a6976197a9746174b073814361b27692b78197819281827121808430b7a8b198b2969276b1a5a874b9a38273ba538143904380437692607292818271ba5121803270a840a3408430b19863949374a174a074b083b973847382738173807371437043 box27136_12_gram51_run0_eq (run_from_eq row27136Orientation.signs 32 14 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a063a961a9a6976197a974a6b39781762161b02180637063a9b0a960a9b198a6976197a9746174b073814361b27692b78197819281827121808430b7a8b198b296 box27136_12_gram51_run32_eq (box27136_12_gram51_run64_eq))

def box27136_12_gram51 : Tree 12 := .close 78 0xa1b5ba96a6b363a0a697a6b3762163a061a9a6976197a6b3762163a063a961a9a6976197a974a6b39781762161b02180637063a9b0a960a9b198a6976197a9746174b073814361b27692b78197819281827121808430b7a8b198b2969276b1a5a874b9a38273ba538143904380437692607292818271ba5121803270a840a3408430b19863949374a174a074b083b973847382738173807371437043
private theorem box27136_12_gram51_checked : box27136_12_gram51.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram51_run (by decide +kernel)

def box27136_12_gram49 : Tree 12 := .split 9 0x32109174a041b1a571a47194a9749374a174 3 7 (125182144105418) box27136_12_gram50 box27136_12_gram51
private theorem box27136_12_gram49_checked : box27136_12_gram49.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram49_run box27136_12_gram49_left_eq box27136_12_gram49_right_eq box27136_12_gram50_checked box27136_12_gram51_checked

private def box27136_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram48_right.bind (run row27136Orientation.signs 32 0x905454b395a3b4a395b2b962906252b150b1b98192818271b25152b02180b410521060a995b8b498b398b198a697b2969276b1a5a974937491749074b9a3b0a350a3ba5385438143804376926072978192818271ba51b05153412180b198a37493749174a07454a384738143b98254a19781928184718271a341a0417041218071a4a1748173807371437043))).map Grid.toRows)
private def box27136_12_gram52_run0 : Option (Grid 12) := box27136_12_gram52_run0Rows.map Grid.ofRows
private theorem box27136_12_gram52_run0_eq : (box27136_12_gram48_right.bind (run row27136Orientation.signs 32 0x905454b395a3b4a395b2b962906252b150b1b98192818271b25152b02180b410521060a995b8b498b398b198a697b2969276b1a5a974937491749074b9a3b0a350a3ba5385438143804376926072978192818271ba51b05153412180b198a37493749174a07454a384738143b98254a19781928184718271a341a0417041218071a4a1748173807371437043)) = box27136_12_gram52_run0 := by decide +kernel

private def box27136_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram52_run0.bind (run row27136Orientation.signs 32 0x905454b395a3b4a395b2b962906252b150b1b98192818271b25152b02180b410521060a995b8b498b398b198a697b2969276b1a5a974937491749074b9a3b0a350a3ba538543814380437692))).map Grid.toRows)
private def box27136_12_gram52_run32 : Option (Grid 12) := box27136_12_gram52_run32Rows.map Grid.ofRows
private theorem box27136_12_gram52_run32_eq : (box27136_12_gram52_run0.bind (run row27136Orientation.signs 32 0x905454b395a3b4a395b2b962906252b150b1b98192818271b25152b02180b410521060a995b8b498b398b198a697b2969276b1a5a974937491749074b9a3b0a350a3ba538543814380437692)) = box27136_12_gram52_run32 := by decide +kernel

private def box27136_12_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram52_run32.bind (run row27136Orientation.signs 6 0x905454b395a3b4a395b2b962))).map Grid.toRows)
private def box27136_12_gram52_run64 : Option (Grid 12) := box27136_12_gram52_run64Rows.map Grid.ofRows
private theorem box27136_12_gram52_run64_eq : (box27136_12_gram52_run32.bind (run row27136Orientation.signs 6 0x905454b395a3b4a395b2b962)) = box27136_12_gram52_run64 := by decide +kernel

private theorem box27136_12_gram52_run : box27136_12_gram48_right.bind (run row27136Orientation.signs 70 0x905454b395a3b4a395b2b962906252b150b1b98192818271b25152b02180b410521060a995b8b498b398b198a697b2969276b1a5a974937491749074b9a3b0a350a3ba5385438143804376926072978192818271ba51b05153412180b198a37493749174a07454a384738143b98254a19781928184718271a341a0417041218071a4a1748173807371437043) = box27136_12_gram52_run64 :=
  run_from_eq row27136Orientation.signs 32 38 0x905454b395a3b4a395b2b962906252b150b1b98192818271b25152b02180b410521060a995b8b498b398b198a697b2969276b1a5a974937491749074b9a3b0a350a3ba5385438143804376926072978192818271ba51b05153412180b198a37493749174a07454a384738143b98254a19781928184718271a341a0417041218071a4a1748173807371437043 box27136_12_gram52_run0_eq (run_from_eq row27136Orientation.signs 32 6 0x905454b395a3b4a395b2b962906252b150b1b98192818271b25152b02180b410521060a995b8b498b398b198a697b2969276b1a5a974937491749074b9a3b0a350a3ba538543814380437692 box27136_12_gram52_run32_eq (box27136_12_gram52_run64_eq))

def box27136_12_gram52 : Tree 12 := .close 70 0x905454b395a3b4a395b2b962906252b150b1b98192818271b25152b02180b410521060a995b8b498b398b198a697b2969276b1a5a974937491749074b9a3b0a350a3ba5385438143804376926072978192818271ba51b05153412180b198a37493749174a07454a384738143b98254a19781928184718271a341a0417041218071a4a1748173807371437043
private theorem box27136_12_gram52_checked : box27136_12_gram52.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram52_run (by decide +kernel)

def box27136_12_gram48 : Tree 12 := .split 5 0x80432180847382738073 4 7 (-61601262265672) box27136_12_gram49 box27136_12_gram52
private theorem box27136_12_gram48_checked : box27136_12_gram48.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram48_run box27136_12_gram48_left_eq box27136_12_gram48_right_eq box27136_12_gram49_checked box27136_12_gram52_checked

private def box27136_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram47_right.bind (run row27136Orientation.signs 6 0x6072a0416394937482737043))).map Grid.toRows)
private def box27136_12_gram53_run0 : Option (Grid 12) := box27136_12_gram53_run0Rows.map Grid.ofRows
private theorem box27136_12_gram53_run0_eq : (box27136_12_gram47_right.bind (run row27136Orientation.signs 6 0x6072a0416394937482737043)) = box27136_12_gram53_run0 := by decide +kernel

private theorem box27136_12_gram53_run : box27136_12_gram47_right.bind (run row27136Orientation.signs 6 0x6072a0416394937482737043) = box27136_12_gram53_run0 :=
  box27136_12_gram53_run0_eq

private def box27136_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram53_run0 0 0 4 7 (-61601262265672) false).map Grid.toRows)
private def box27136_12_gram53_left : Option (Grid 12) := box27136_12_gram53_leftRows.map Grid.ofRows
private theorem box27136_12_gram53_left_eq : splitChild? row27136Orientation.signs box27136_12_gram53_run0 0 0 4 7 (-61601262265672) false = box27136_12_gram53_left := by decide +kernel

private def box27136_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram53_run0 0 0 4 7 (-61601262265672) true).map Grid.toRows)
private def box27136_12_gram53_right : Option (Grid 12) := box27136_12_gram53_rightRows.map Grid.ofRows
private theorem box27136_12_gram53_right_eq : splitChild? row27136Orientation.signs box27136_12_gram53_run0 0 0 4 7 (-61601262265672) true = box27136_12_gram53_right := by decide +kernel

private def box27136_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram53_left.bind (run row27136Orientation.signs 7 0x9043607221807194937480737043))).map Grid.toRows)
private def box27136_12_gram54_run0 : Option (Grid 12) := box27136_12_gram54_run0Rows.map Grid.ofRows
private theorem box27136_12_gram54_run0_eq : (box27136_12_gram53_left.bind (run row27136Orientation.signs 7 0x9043607221807194937480737043)) = box27136_12_gram54_run0 := by decide +kernel

private theorem box27136_12_gram54_run : box27136_12_gram53_left.bind (run row27136Orientation.signs 7 0x9043607221807194937480737043) = box27136_12_gram54_run0 :=
  box27136_12_gram54_run0_eq

private def box27136_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram54_run0 0 0 3 7 (136303264881848) false).map Grid.toRows)
private def box27136_12_gram54_left : Option (Grid 12) := box27136_12_gram54_leftRows.map Grid.ofRows
private theorem box27136_12_gram54_left_eq : splitChild? row27136Orientation.signs box27136_12_gram54_run0 0 0 3 7 (136303264881848) false = box27136_12_gram54_left := by decide +kernel

private def box27136_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram54_run0 0 0 3 7 (136303264881848) true).map Grid.toRows)
private def box27136_12_gram54_right : Option (Grid 12) := box27136_12_gram54_rightRows.map Grid.ofRows
private theorem box27136_12_gram54_right_eq : splitChild? row27136Orientation.signs box27136_12_gram54_run0 0 0 3 7 (136303264881848) true = box27136_12_gram54_right := by decide +kernel

private def box27136_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram54_left.bind (run row27136Orientation.signs 10 0x76929271b051b198b9a3a9749174978384737143))).map Grid.toRows)
private def box27136_12_gram55_run0 : Option (Grid 12) := box27136_12_gram55_run0Rows.map Grid.ofRows
private theorem box27136_12_gram55_run0_eq : (box27136_12_gram54_left.bind (run row27136Orientation.signs 10 0x76929271b051b198b9a3a9749174978384737143)) = box27136_12_gram55_run0 := by decide +kernel

private theorem box27136_12_gram55_run : box27136_12_gram54_left.bind (run row27136Orientation.signs 10 0x76929271b051b198b9a3a9749174978384737143) = box27136_12_gram55_run0 :=
  box27136_12_gram55_run0_eq

private def box27136_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram55_run0 0 0 4 7 (-65102572343794) false).map Grid.toRows)
private def box27136_12_gram55_left : Option (Grid 12) := box27136_12_gram55_leftRows.map Grid.ofRows
private theorem box27136_12_gram55_left_eq : splitChild? row27136Orientation.signs box27136_12_gram55_run0 0 0 4 7 (-65102572343794) false = box27136_12_gram55_left := by decide +kernel

private def box27136_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram55_run0 0 0 4 7 (-65102572343794) true).map Grid.toRows)
private def box27136_12_gram55_right : Option (Grid 12) := box27136_12_gram55_rightRows.map Grid.ofRows
private theorem box27136_12_gram55_right_eq : splitChild? row27136Orientation.signs box27136_12_gram55_run0 0 0 4 7 (-65102572343794) true = box27136_12_gram55_right := by decide +kernel

private def box27136_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram55_left.bind (run row27136Orientation.signs 22 0x706276a960a9a697a974a6b39783ba53769297819271219063a9a6977194a974a37493749074817371437043))).map Grid.toRows)
private def box27136_12_gram56_run0 : Option (Grid 12) := box27136_12_gram56_run0Rows.map Grid.ofRows
private theorem box27136_12_gram56_run0_eq : (box27136_12_gram55_left.bind (run row27136Orientation.signs 22 0x706276a960a9a697a974a6b39783ba53769297819271219063a9a6977194a974a37493749074817371437043)) = box27136_12_gram56_run0 := by decide +kernel

private theorem box27136_12_gram56_run : box27136_12_gram55_left.bind (run row27136Orientation.signs 22 0x706276a960a9a697a974a6b39783ba53769297819271219063a9a6977194a974a37493749074817371437043) = box27136_12_gram56_run0 :=
  box27136_12_gram56_run0_eq

def box27136_12_gram56 : Tree 12 := .close 22 0x706276a960a9a697a974a6b39783ba53769297819271219063a9a6977194a974a37493749074817371437043
private theorem box27136_12_gram56_checked : box27136_12_gram56.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram56_run (by decide +kernel)

private def box27136_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram55_right.bind (run row27136Orientation.signs 32 0x10b8b0966094807360729062706264a0a69076a96094a6b3607263a076a963a9a69764977620609464a964977692a690a6b3b9a3b0a3ba539271ba512190637063a960a9b198a6979276b9a381437692849192712190b1a5a974a374a1749174a07490747143))).map Grid.toRows)
private def box27136_12_gram57_run0 : Option (Grid 12) := box27136_12_gram57_run0Rows.map Grid.ofRows
private theorem box27136_12_gram57_run0_eq : (box27136_12_gram55_right.bind (run row27136Orientation.signs 32 0x10b8b0966094807360729062706264a0a69076a96094a6b3607263a076a963a9a69764977620609464a964977692a690a6b3b9a3b0a3ba539271ba512190637063a960a9b198a6979276b9a381437692849192712190b1a5a974a374a1749174a07490747143)) = box27136_12_gram57_run0 := by decide +kernel

private def box27136_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram57_run0.bind (run row27136Orientation.signs 19 0x10b8b0966094807360729062706264a0a69076a96094a6b3607263a076a963a9a69764977620))).map Grid.toRows)
private def box27136_12_gram57_run32 : Option (Grid 12) := box27136_12_gram57_run32Rows.map Grid.ofRows
private theorem box27136_12_gram57_run32_eq : (box27136_12_gram57_run0.bind (run row27136Orientation.signs 19 0x10b8b0966094807360729062706264a0a69076a96094a6b3607263a076a963a9a69764977620)) = box27136_12_gram57_run32 := by decide +kernel

private theorem box27136_12_gram57_run : box27136_12_gram55_right.bind (run row27136Orientation.signs 51 0x10b8b0966094807360729062706264a0a69076a96094a6b3607263a076a963a9a69764977620609464a964977692a690a6b3b9a3b0a3ba539271ba512190637063a960a9b198a6979276b9a381437692849192712190b1a5a974a374a1749174a07490747143) = box27136_12_gram57_run32 :=
  run_from_eq row27136Orientation.signs 32 19 0x10b8b0966094807360729062706264a0a69076a96094a6b3607263a076a963a9a69764977620609464a964977692a690a6b3b9a3b0a3ba539271ba512190637063a960a9b198a6979276b9a381437692849192712190b1a5a974a374a1749174a07490747143 box27136_12_gram57_run0_eq (box27136_12_gram57_run32_eq)

def box27136_12_gram57 : Tree 12 := .close 51 0x10b8b0966094807360729062706264a0a69076a96094a6b3607263a076a963a9a69764977620609464a964977692a690a6b3b9a3b0a3ba539271ba512190637063a960a9b198a6979276b9a381437692849192712190b1a5a974a374a1749174a07490747143
private theorem box27136_12_gram57_checked : box27136_12_gram57.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram57_run (by decide +kernel)

def box27136_12_gram55 : Tree 12 := .split 10 0x76929271b051b198b9a3a9749174978384737143 4 7 (-65102572343794) box27136_12_gram56 box27136_12_gram57
private theorem box27136_12_gram55_checked : box27136_12_gram55.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram55_run box27136_12_gram55_left_eq box27136_12_gram55_right_eq box27136_12_gram56_checked box27136_12_gram57_checked

private def box27136_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram54_right.bind (run row27136Orientation.signs 26 0x632063ba32ba63a960a9a697a297b2969276a974b9a3ba537692607297819281827121803270a3749174a0748173807371437043))).map Grid.toRows)
private def box27136_12_gram58_run0 : Option (Grid 12) := box27136_12_gram58_run0Rows.map Grid.ofRows
private theorem box27136_12_gram58_run0_eq : (box27136_12_gram54_right.bind (run row27136Orientation.signs 26 0x632063ba32ba63a960a9a697a297b2969276a974b9a3ba537692607297819281827121803270a3749174a0748173807371437043)) = box27136_12_gram58_run0 := by decide +kernel

private theorem box27136_12_gram58_run : box27136_12_gram54_right.bind (run row27136Orientation.signs 26 0x632063ba32ba63a960a9a697a297b2969276a974b9a3ba537692607297819281827121803270a3749174a0748173807371437043) = box27136_12_gram58_run0 :=
  box27136_12_gram58_run0_eq

def box27136_12_gram58 : Tree 12 := .close 26 0x632063ba32ba63a960a9a697a297b2969276a974b9a3ba537692607297819281827121803270a3749174a0748173807371437043
private theorem box27136_12_gram58_checked : box27136_12_gram58.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram58_run (by decide +kernel)

def box27136_12_gram54 : Tree 12 := .split 7 0x9043607221807194937480737043 3 7 (136303264881848) box27136_12_gram55 box27136_12_gram58
private theorem box27136_12_gram54_checked : box27136_12_gram54.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram54_run box27136_12_gram54_left_eq box27136_12_gram54_right_eq box27136_12_gram55_checked box27136_12_gram58_checked

private def box27136_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram53_right.bind (run row27136Orientation.signs 2 0xa041a174))).map Grid.toRows)
private def box27136_12_gram59_run0 : Option (Grid 12) := box27136_12_gram59_run0Rows.map Grid.ofRows
private theorem box27136_12_gram59_run0_eq : (box27136_12_gram53_right.bind (run row27136Orientation.signs 2 0xa041a174)) = box27136_12_gram59_run0 := by decide +kernel

private theorem box27136_12_gram59_run : box27136_12_gram53_right.bind (run row27136Orientation.signs 2 0xa041a174) = box27136_12_gram59_run0 :=
  box27136_12_gram59_run0_eq

private def box27136_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram59_run0 0 0 3 7 (136303264881848) false).map Grid.toRows)
private def box27136_12_gram59_left : Option (Grid 12) := box27136_12_gram59_leftRows.map Grid.ofRows
private theorem box27136_12_gram59_left_eq : splitChild? row27136Orientation.signs box27136_12_gram59_run0 0 0 3 7 (136303264881848) false = box27136_12_gram59_left := by decide +kernel

private def box27136_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram59_run0 0 0 3 7 (136303264881848) true).map Grid.toRows)
private def box27136_12_gram59_right : Option (Grid 12) := box27136_12_gram59_rightRows.map Grid.ofRows
private theorem box27136_12_gram59_right_eq : splitChild? row27136Orientation.signs box27136_12_gram59_run0 0 0 3 7 (136303264881848) true = box27136_12_gram59_right := by decide +kernel

private def box27136_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram59_left.bind (run row27136Orientation.signs 32 0x642042ba60a942a7a6976497a2974297b296a2969276a974a6b37692978192819081827163a02180b498a6979276a6b3b9a3ba538143804376929062978192818271ba512180637063a960a9b198a6979276a9748473814380437692b9829781928190818271a34121808430a1749174a0748473827381738073714370433270))).map Grid.toRows)
private def box27136_12_gram60_run0 : Option (Grid 12) := box27136_12_gram60_run0Rows.map Grid.ofRows
private theorem box27136_12_gram60_run0_eq : (box27136_12_gram59_left.bind (run row27136Orientation.signs 32 0x642042ba60a942a7a6976497a2974297b296a2969276a974a6b37692978192819081827163a02180b498a6979276a6b3b9a3ba538143804376929062978192818271ba512180637063a960a9b198a6979276a9748473814380437692b9829781928190818271a34121808430a1749174a0748473827381738073714370433270)) = box27136_12_gram60_run0 := by decide +kernel

private def box27136_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram60_run0.bind (run row27136Orientation.signs 32 0x642042ba60a942a7a6976497a2974297b296a2969276a974a6b37692978192819081827163a02180b498a6979276a6b3b9a3ba53814380437692906297819281))).map Grid.toRows)
private def box27136_12_gram60_run32 : Option (Grid 12) := box27136_12_gram60_run32Rows.map Grid.ofRows
private theorem box27136_12_gram60_run32_eq : (box27136_12_gram60_run0.bind (run row27136Orientation.signs 32 0x642042ba60a942a7a6976497a2974297b296a2969276a974a6b37692978192819081827163a02180b498a6979276a6b3b9a3ba53814380437692906297819281)) = box27136_12_gram60_run32 := by decide +kernel

private theorem box27136_12_gram60_run : box27136_12_gram59_left.bind (run row27136Orientation.signs 64 0x642042ba60a942a7a6976497a2974297b296a2969276a974a6b37692978192819081827163a02180b498a6979276a6b3b9a3ba538143804376929062978192818271ba512180637063a960a9b198a6979276a9748473814380437692b9829781928190818271a34121808430a1749174a0748473827381738073714370433270) = box27136_12_gram60_run32 :=
  run_from_eq row27136Orientation.signs 32 32 0x642042ba60a942a7a6976497a2974297b296a2969276a974a6b37692978192819081827163a02180b498a6979276a6b3b9a3ba538143804376929062978192818271ba512180637063a960a9b198a6979276a9748473814380437692b9829781928190818271a34121808430a1749174a0748473827381738073714370433270 box27136_12_gram60_run0_eq (box27136_12_gram60_run32_eq)

def box27136_12_gram60 : Tree 12 := .close 64 0x642042ba60a942a7a6976497a2974297b296a2969276a974a6b37692978192819081827163a02180b498a6979276a6b3b9a3ba538143804376929062978192818271ba512180637063a960a9b198a6979276a9748473814380437692b9829781928190818271a34121808430a1749174a0748473827381738073714370433270
private theorem box27136_12_gram60_checked : box27136_12_gram60.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram60_run (by decide +kernel)

private def box27136_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram59_right.bind (run row27136Orientation.signs 11 0x21809783827390438043607293748473807371437043))).map Grid.toRows)
private def box27136_12_gram61_run0 : Option (Grid 12) := box27136_12_gram61_run0Rows.map Grid.ofRows
private theorem box27136_12_gram61_run0_eq : (box27136_12_gram59_right.bind (run row27136Orientation.signs 11 0x21809783827390438043607293748473807371437043)) = box27136_12_gram61_run0 := by decide +kernel

private theorem box27136_12_gram61_run : box27136_12_gram59_right.bind (run row27136Orientation.signs 11 0x21809783827390438043607293748473807371437043) = box27136_12_gram61_run0 :=
  box27136_12_gram61_run0_eq

private def box27136_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram61_run0 0 0 4 7 (-58099952187551) false).map Grid.toRows)
private def box27136_12_gram61_left : Option (Grid 12) := box27136_12_gram61_leftRows.map Grid.ofRows
private theorem box27136_12_gram61_left_eq : splitChild? row27136Orientation.signs box27136_12_gram61_run0 0 0 4 7 (-58099952187551) false = box27136_12_gram61_left := by decide +kernel

private def box27136_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram61_run0 0 0 4 7 (-58099952187551) true).map Grid.toRows)
private def box27136_12_gram61_right : Option (Grid 12) := box27136_12_gram61_rightRows.map Grid.ofRows
private theorem box27136_12_gram61_right_eq : splitChild? row27136Orientation.signs box27136_12_gram61_run0 0 0 4 7 (-58099952187551) true = box27136_12_gram61_right := by decide +kernel

private def box27136_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram61_left.bind (run row27136Orientation.signs 32 0x42a7a2974297a296927676949781927164a0a690762060a9a697a974a6b38173ba5376926072978192818271714063a9a6979276a974a37493749174a0749074817371437043769292717140))).map Grid.toRows)
private def box27136_12_gram62_run0 : Option (Grid 12) := box27136_12_gram62_run0Rows.map Grid.ofRows
private theorem box27136_12_gram62_run0_eq : (box27136_12_gram61_left.bind (run row27136Orientation.signs 32 0x42a7a2974297a296927676949781927164a0a690762060a9a697a974a6b38173ba5376926072978192818271714063a9a6979276a974a37493749174a0749074817371437043769292717140)) = box27136_12_gram62_run0 := by decide +kernel

private def box27136_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram62_run0.bind (run row27136Orientation.signs 6 0x42a7a2974297a29692767694))).map Grid.toRows)
private def box27136_12_gram62_run32 : Option (Grid 12) := box27136_12_gram62_run32Rows.map Grid.ofRows
private theorem box27136_12_gram62_run32_eq : (box27136_12_gram62_run0.bind (run row27136Orientation.signs 6 0x42a7a2974297a29692767694)) = box27136_12_gram62_run32 := by decide +kernel

private theorem box27136_12_gram62_run : box27136_12_gram61_left.bind (run row27136Orientation.signs 38 0x42a7a2974297a296927676949781927164a0a690762060a9a697a974a6b38173ba5376926072978192818271714063a9a6979276a974a37493749174a0749074817371437043769292717140) = box27136_12_gram62_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0x42a7a2974297a296927676949781927164a0a690762060a9a697a974a6b38173ba5376926072978192818271714063a9a6979276a974a37493749174a0749074817371437043769292717140 box27136_12_gram62_run0_eq (box27136_12_gram62_run32_eq)

def box27136_12_gram62 : Tree 12 := .close 38 0x42a7a2974297a296927676949781927164a0a690762060a9a697a974a6b38173ba5376926072978192818271714063a9a6979276a974a37493749174a0749074817371437043769292717140
private theorem box27136_12_gram62_checked : box27136_12_gram62.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram62_run (by decide +kernel)

private def box27136_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram61_right.bind (run row27136Orientation.signs 32 0x649792766094906276206094906264a9a69060949062609490626497609464a9a6909276a6b3769263a06370a6979276a6b360b27692927163a9b0a9a6976497b296a974b9a3b0a3ba53769297819271b051b198a974a674a3749174a074907481737143b98292717140))).map Grid.toRows)
private def box27136_12_gram63_run0 : Option (Grid 12) := box27136_12_gram63_run0Rows.map Grid.ofRows
private theorem box27136_12_gram63_run0_eq : (box27136_12_gram61_right.bind (run row27136Orientation.signs 32 0x649792766094906276206094906264a9a69060949062609490626497609464a9a6909276a6b3769263a06370a6979276a6b360b27692927163a9b0a9a6976497b296a974b9a3b0a3ba53769297819271b051b198a974a674a3749174a074907481737143b98292717140)) = box27136_12_gram63_run0 := by decide +kernel

private def box27136_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram63_run0.bind (run row27136Orientation.signs 21 0x649792766094906276206094906264a9a69060949062609490626497609464a9a6909276a6b3769263a0))).map Grid.toRows)
private def box27136_12_gram63_run32 : Option (Grid 12) := box27136_12_gram63_run32Rows.map Grid.ofRows
private theorem box27136_12_gram63_run32_eq : (box27136_12_gram63_run0.bind (run row27136Orientation.signs 21 0x649792766094906276206094906264a9a69060949062609490626497609464a9a6909276a6b3769263a0)) = box27136_12_gram63_run32 := by decide +kernel

private theorem box27136_12_gram63_run : box27136_12_gram61_right.bind (run row27136Orientation.signs 53 0x649792766094906276206094906264a9a69060949062609490626497609464a9a6909276a6b3769263a06370a6979276a6b360b27692927163a9b0a9a6976497b296a974b9a3b0a3ba53769297819271b051b198a974a674a3749174a074907481737143b98292717140) = box27136_12_gram63_run32 :=
  run_from_eq row27136Orientation.signs 32 21 0x649792766094906276206094906264a9a69060949062609490626497609464a9a6909276a6b3769263a06370a6979276a6b360b27692927163a9b0a9a6976497b296a974b9a3b0a3ba53769297819271b051b198a974a674a3749174a074907481737143b98292717140 box27136_12_gram63_run0_eq (box27136_12_gram63_run32_eq)

private def box27136_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram63_run32 0 0 3 7 (139083545075955) false).map Grid.toRows)
private def box27136_12_gram63_left : Option (Grid 12) := box27136_12_gram63_leftRows.map Grid.ofRows
private theorem box27136_12_gram63_left_eq : splitChild? row27136Orientation.signs box27136_12_gram63_run32 0 0 3 7 (139083545075955) false = box27136_12_gram63_left := by decide +kernel

private def box27136_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram63_run32 0 0 3 7 (139083545075955) true).map Grid.toRows)
private def box27136_12_gram63_right : Option (Grid 12) := box27136_12_gram63_rightRows.map Grid.ofRows
private theorem box27136_12_gram63_right_eq : splitChild? row27136Orientation.signs box27136_12_gram63_run32 0 0 3 7 (139083545075955) true = box27136_12_gram63_right := by decide +kernel

private def box27136_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram63_left.bind (run row27136Orientation.signs 29 0x20767694709460949074769264929062978192818271427164a0a69021808270a69792766094a9749174a0749783817380737143704390627620))).map Grid.toRows)
private def box27136_12_gram64_run0 : Option (Grid 12) := box27136_12_gram64_run0Rows.map Grid.ofRows
private theorem box27136_12_gram64_run0_eq : (box27136_12_gram63_left.bind (run row27136Orientation.signs 29 0x20767694709460949074769264929062978192818271427164a0a69021808270a69792766094a9749174a0749783817380737143704390627620)) = box27136_12_gram64_run0 := by decide +kernel

private theorem box27136_12_gram64_run : box27136_12_gram63_left.bind (run row27136Orientation.signs 29 0x20767694709460949074769264929062978192818271427164a0a69021808270a69792766094a9749174a0749783817380737143704390627620) = box27136_12_gram64_run0 :=
  box27136_12_gram64_run0_eq

def box27136_12_gram64 : Tree 12 := .close 29 0x20767694709460949074769264929062978192818271427164a0a69021808270a69792766094a9749174a0749783817380737143704390627620
private theorem box27136_12_gram64_checked : box27136_12_gram64.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram64_run (by decide +kernel)

private def box27136_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram63_right.bind (run row27136Orientation.signs 10 0x706276a960a9a697769297819281827181737143))).map Grid.toRows)
private def box27136_12_gram65_run0 : Option (Grid 12) := box27136_12_gram65_run0Rows.map Grid.ofRows
private theorem box27136_12_gram65_run0_eq : (box27136_12_gram63_right.bind (run row27136Orientation.signs 10 0x706276a960a9a697769297819281827181737143)) = box27136_12_gram65_run0 := by decide +kernel

private theorem box27136_12_gram65_run : box27136_12_gram63_right.bind (run row27136Orientation.signs 10 0x706276a960a9a697769297819281827181737143) = box27136_12_gram65_run0 :=
  box27136_12_gram65_run0_eq

def box27136_12_gram65 : Tree 12 := .close 10 0x706276a960a9a697769297819281827181737143
private theorem box27136_12_gram65_checked : box27136_12_gram65.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram65_run (by decide +kernel)

def box27136_12_gram63 : Tree 12 := .split 53 0x649792766094906276206094906264a9a69060949062609490626497609464a9a6909276a6b3769263a06370a6979276a6b360b27692927163a9b0a9a6976497b296a974b9a3b0a3ba53769297819271b051b198a974a674a3749174a074907481737143b98292717140 3 7 (139083545075955) box27136_12_gram64 box27136_12_gram65
private theorem box27136_12_gram63_checked : box27136_12_gram63.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram63_run box27136_12_gram63_left_eq box27136_12_gram63_right_eq box27136_12_gram64_checked box27136_12_gram65_checked

def box27136_12_gram61 : Tree 12 := .split 11 0x21809783827390438043607293748473807371437043 4 7 (-58099952187551) box27136_12_gram62 box27136_12_gram63
private theorem box27136_12_gram61_checked : box27136_12_gram61.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram61_run box27136_12_gram61_left_eq box27136_12_gram61_right_eq box27136_12_gram62_checked box27136_12_gram63_checked

def box27136_12_gram59 : Tree 12 := .split 2 0xa041a174 3 7 (136303264881848) box27136_12_gram60 box27136_12_gram61
private theorem box27136_12_gram59_checked : box27136_12_gram59.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram59_run box27136_12_gram59_left_eq box27136_12_gram59_right_eq box27136_12_gram60_checked box27136_12_gram61_checked

def box27136_12_gram53 : Tree 12 := .split 6 0x6072a0416394937482737043 4 7 (-61601262265672) box27136_12_gram54 box27136_12_gram59
private theorem box27136_12_gram53_checked : box27136_12_gram53.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram53_run box27136_12_gram53_left_eq box27136_12_gram53_right_eq box27136_12_gram54_checked box27136_12_gram59_checked

def box27136_12_gram47 : Tree 12 := .split 3 0x71a4a194a974 3 7 (130742704493633) box27136_12_gram48 box27136_12_gram53
private theorem box27136_12_gram47_checked : box27136_12_gram47.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram47_run box27136_12_gram47_left_eq box27136_12_gram47_right_eq box27136_12_gram48_checked box27136_12_gram53_checked

def box27136_12_gram37 : Tree 12 := .split 0 0x0 4 7 (-68603882421915) box27136_12_gram38 box27136_12_gram47
theorem box27136_12_gram37_checked : box27136_12_gram37.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram37_run box27136_12_gram37_left_eq box27136_12_gram37_right_eq box27136_12_gram38_checked box27136_12_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
