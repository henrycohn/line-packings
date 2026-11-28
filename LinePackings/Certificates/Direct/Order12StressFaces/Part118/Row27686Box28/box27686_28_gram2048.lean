module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2047_left.bind (run row27686Orientation.signs 2 0xa94175a1))).map Grid.toRows)
private def box27686_28_gram2048_run0 : Option (Grid 12) := box27686_28_gram2048_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2048_run0_eq : (box27686_28_gram2047_left.bind (run row27686Orientation.signs 2 0xa94175a1)) = box27686_28_gram2048_run0 := by decide +kernel

private theorem box27686_28_gram2048_run : box27686_28_gram2047_left.bind (run row27686Orientation.signs 2 0xa94175a1) = box27686_28_gram2048_run0 :=
  box27686_28_gram2048_run0_eq

private def box27686_28_gram2048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2048_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
private def box27686_28_gram2048_left : Option (Grid 12) := box27686_28_gram2048_leftRows.map Grid.ofRows
private theorem box27686_28_gram2048_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2048_run0 0 0 3 7 (56241106166754) false = box27686_28_gram2048_left := by decide +kernel

private def box27686_28_gram2048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2048_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
private def box27686_28_gram2048_right : Option (Grid 12) := box27686_28_gram2048_rightRows.map Grid.ofRows
private theorem box27686_28_gram2048_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2048_run0 0 0 3 7 (56241106166754) true = box27686_28_gram2048_right := by decide +kernel

private def box27686_28_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2048_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_28_gram2049_run0 : Option (Grid 12) := box27686_28_gram2049_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2049_run0_eq : (box27686_28_gram2048_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_28_gram2049_run0 := by decide +kernel

private theorem box27686_28_gram2049_run : box27686_28_gram2048_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_28_gram2049_run0 :=
  box27686_28_gram2049_run0_eq

private def box27686_28_gram2049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2049_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2049_left : Option (Grid 12) := box27686_28_gram2049_leftRows.map Grid.ofRows
private theorem box27686_28_gram2049_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2049_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2049_left := by decide +kernel

private def box27686_28_gram2049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2049_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2049_right : Option (Grid 12) := box27686_28_gram2049_rightRows.map Grid.ofRows
private theorem box27686_28_gram2049_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2049_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2049_right := by decide +kernel

private def box27686_28_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2049_left.bind (run row27686Orientation.signs 21 0x87a3a983a34184a0a490a983a341a490a98398a098408493a983807384a787a3a073a341a940a471a051))).map Grid.toRows)
private def box27686_28_gram2050_run0 : Option (Grid 12) := box27686_28_gram2050_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2050_run0_eq : (box27686_28_gram2049_left.bind (run row27686Orientation.signs 21 0x87a3a983a34184a0a490a983a341a490a98398a098408493a983807384a787a3a073a341a940a471a051)) = box27686_28_gram2050_run0 := by decide +kernel

private theorem box27686_28_gram2050_run : box27686_28_gram2049_left.bind (run row27686Orientation.signs 21 0x87a3a983a34184a0a490a983a341a490a98398a098408493a983807384a787a3a073a341a940a471a051) = box27686_28_gram2050_run0 :=
  box27686_28_gram2050_run0_eq

private def box27686_28_gram2050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2050_run0 0 0 1 7 (-106539228433173) false).map Grid.toRows)
private def box27686_28_gram2050_left : Option (Grid 12) := box27686_28_gram2050_leftRows.map Grid.ofRows
private theorem box27686_28_gram2050_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2050_run0 0 0 1 7 (-106539228433173) false = box27686_28_gram2050_left := by decide +kernel

private def box27686_28_gram2050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2050_run0 0 0 1 7 (-106539228433173) true).map Grid.toRows)
private def box27686_28_gram2050_right : Option (Grid 12) := box27686_28_gram2050_rightRows.map Grid.ofRows
private theorem box27686_28_gram2050_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2050_run0 0 0 1 7 (-106539228433173) true = box27686_28_gram2050_right := by decide +kernel

private def box27686_28_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2050_left.bind (run row27686Orientation.signs 11 0xa980a940983090a480a4a08484938073a47143717031))).map Grid.toRows)
private def box27686_28_gram2051_run0 : Option (Grid 12) := box27686_28_gram2051_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2051_run0_eq : (box27686_28_gram2050_left.bind (run row27686Orientation.signs 11 0xa980a940983090a480a4a08484938073a47143717031)) = box27686_28_gram2051_run0 := by decide +kernel

private theorem box27686_28_gram2051_run : box27686_28_gram2050_left.bind (run row27686Orientation.signs 11 0xa980a940983090a480a4a08484938073a47143717031) = box27686_28_gram2051_run0 :=
  box27686_28_gram2051_run0_eq

def box27686_28_gram2051 : Tree 12 := .close 11 0xa980a940983090a480a4a08484938073a47143717031
private theorem box27686_28_gram2051_checked : box27686_28_gram2051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2050_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2051_run (by decide +kernel)

private def box27686_28_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2050_right.bind (run row27686Orientation.signs 5 0xa094a983a341a4714371))).map Grid.toRows)
private def box27686_28_gram2052_run0 : Option (Grid 12) := box27686_28_gram2052_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2052_run0_eq : (box27686_28_gram2050_right.bind (run row27686Orientation.signs 5 0xa094a983a341a4714371)) = box27686_28_gram2052_run0 := by decide +kernel

private theorem box27686_28_gram2052_run : box27686_28_gram2050_right.bind (run row27686Orientation.signs 5 0xa094a983a341a4714371) = box27686_28_gram2052_run0 :=
  box27686_28_gram2052_run0_eq

def box27686_28_gram2052 : Tree 12 := .close 5 0xa094a983a341a4714371
private theorem box27686_28_gram2052_checked : box27686_28_gram2052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2050_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2052_run (by decide +kernel)

def box27686_28_gram2050 : Tree 12 := .split 21 0x87a3a983a34184a0a490a983a341a490a98398a098408493a983807384a787a3a073a341a940a471a051 1 7 (-106539228433173) box27686_28_gram2051 box27686_28_gram2052
private theorem box27686_28_gram2050_checked : box27686_28_gram2050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2049_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2050_run box27686_28_gram2050_left_eq box27686_28_gram2050_right_eq box27686_28_gram2051_checked box27686_28_gram2052_checked

private def box27686_28_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2049_right.bind (run row27686Orientation.signs 7 0x98a387a3a341a94075a1a471a051))).map Grid.toRows)
private def box27686_28_gram2053_run0 : Option (Grid 12) := box27686_28_gram2053_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2053_run0_eq : (box27686_28_gram2049_right.bind (run row27686Orientation.signs 7 0x98a387a3a341a94075a1a471a051)) = box27686_28_gram2053_run0 := by decide +kernel

private theorem box27686_28_gram2053_run : box27686_28_gram2049_right.bind (run row27686Orientation.signs 7 0x98a387a3a341a94075a1a471a051) = box27686_28_gram2053_run0 :=
  box27686_28_gram2053_run0_eq

private def box27686_28_gram2053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2053_run0 0 0 1 7 (-106539228433173) false).map Grid.toRows)
private def box27686_28_gram2053_left : Option (Grid 12) := box27686_28_gram2053_leftRows.map Grid.ofRows
private theorem box27686_28_gram2053_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2053_run0 0 0 1 7 (-106539228433173) false = box27686_28_gram2053_left := by decide +kernel

private def box27686_28_gram2053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2053_run0 0 0 1 7 (-106539228433173) true).map Grid.toRows)
private def box27686_28_gram2053_right : Option (Grid 12) := box27686_28_gram2053_rightRows.map Grid.ofRows
private theorem box27686_28_gram2053_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2053_run0 0 0 1 7 (-106539228433173) true = box27686_28_gram2053_right := by decide +kernel

private def box27686_28_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2053_left.bind (run row27686Orientation.signs 26 0x931091a490a4917497a390a3a493a9834351a34198a0a940984084a7a37584939173a073807375a154a1a4715371437175317031))).map Grid.toRows)
private def box27686_28_gram2054_run0 : Option (Grid 12) := box27686_28_gram2054_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2054_run0_eq : (box27686_28_gram2053_left.bind (run row27686Orientation.signs 26 0x931091a490a4917497a390a3a493a9834351a34198a0a940984084a7a37584939173a073807375a154a1a4715371437175317031)) = box27686_28_gram2054_run0 := by decide +kernel

private theorem box27686_28_gram2054_run : box27686_28_gram2053_left.bind (run row27686Orientation.signs 26 0x931091a490a4917497a390a3a493a9834351a34198a0a940984084a7a37584939173a073807375a154a1a4715371437175317031) = box27686_28_gram2054_run0 :=
  box27686_28_gram2054_run0_eq

def box27686_28_gram2054 : Tree 12 := .close 26 0x931091a490a4917497a390a3a493a9834351a34198a0a940984084a7a37584939173a073807375a154a1a4715371437175317031
private theorem box27686_28_gram2054_checked : box27686_28_gram2054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2053_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2054_run (by decide +kernel)

private def box27686_28_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2053_right.bind (run row27686Orientation.signs 23 0x93a898a3a9839873a940984097a387a390a3a983a073a341403184a0a940984084a78493a0738073a47143717031))).map Grid.toRows)
private def box27686_28_gram2055_run0 : Option (Grid 12) := box27686_28_gram2055_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2055_run0_eq : (box27686_28_gram2053_right.bind (run row27686Orientation.signs 23 0x93a898a3a9839873a940984097a387a390a3a983a073a341403184a0a940984084a78493a0738073a47143717031)) = box27686_28_gram2055_run0 := by decide +kernel

private theorem box27686_28_gram2055_run : box27686_28_gram2053_right.bind (run row27686Orientation.signs 23 0x93a898a3a9839873a940984097a387a390a3a983a073a341403184a0a940984084a78493a0738073a47143717031) = box27686_28_gram2055_run0 :=
  box27686_28_gram2055_run0_eq

def box27686_28_gram2055 : Tree 12 := .close 23 0x93a898a3a9839873a940984097a387a390a3a983a073a341403184a0a940984084a78493a0738073a47143717031
private theorem box27686_28_gram2055_checked : box27686_28_gram2055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2053_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2055_run (by decide +kernel)

def box27686_28_gram2053 : Tree 12 := .split 7 0x98a387a3a341a94075a1a471a051 1 7 (-106539228433173) box27686_28_gram2054 box27686_28_gram2055
private theorem box27686_28_gram2053_checked : box27686_28_gram2053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2049_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2053_run box27686_28_gram2053_left_eq box27686_28_gram2053_right_eq box27686_28_gram2054_checked box27686_28_gram2055_checked

def box27686_28_gram2049 : Tree 12 := .split 4 0x4031507343717031 1 10 (130234429369519) box27686_28_gram2050 box27686_28_gram2053
private theorem box27686_28_gram2049_checked : box27686_28_gram2049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2048_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2049_run box27686_28_gram2049_left_eq box27686_28_gram2049_right_eq box27686_28_gram2050_checked box27686_28_gram2053_checked

private def box27686_28_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2048_right.bind (run row27686Orientation.signs 9 0x213032102130321050734371327175317031))).map Grid.toRows)
private def box27686_28_gram2056_run0 : Option (Grid 12) := box27686_28_gram2056_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2056_run0_eq : (box27686_28_gram2048_right.bind (run row27686Orientation.signs 9 0x213032102130321050734371327175317031)) = box27686_28_gram2056_run0 := by decide +kernel

private theorem box27686_28_gram2056_run : box27686_28_gram2048_right.bind (run row27686Orientation.signs 9 0x213032102130321050734371327175317031) = box27686_28_gram2056_run0 :=
  box27686_28_gram2056_run0_eq

private def box27686_28_gram2056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2056_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2056_left : Option (Grid 12) := box27686_28_gram2056_leftRows.map Grid.ofRows
private theorem box27686_28_gram2056_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2056_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2056_left := by decide +kernel

private def box27686_28_gram2056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2056_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2056_right : Option (Grid 12) := box27686_28_gram2056_rightRows.map Grid.ofRows
private theorem box27686_28_gram2056_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2056_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2056_right := by decide +kernel

private def box27686_28_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2056_left.bind (run row27686Orientation.signs 30 0x8193917398409174978387a084a0807387a0807387a09840807387a084a0807387a0807387a0807387a0807384a787a3a073a341435154a1a471a051))).map Grid.toRows)
private def box27686_28_gram2057_run0 : Option (Grid 12) := box27686_28_gram2057_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2057_run0_eq : (box27686_28_gram2056_left.bind (run row27686Orientation.signs 30 0x8193917398409174978387a084a0807387a0807387a09840807387a084a0807387a0807387a0807387a0807384a787a3a073a341435154a1a471a051)) = box27686_28_gram2057_run0 := by decide +kernel

private theorem box27686_28_gram2057_run : box27686_28_gram2056_left.bind (run row27686Orientation.signs 30 0x8193917398409174978387a084a0807387a0807387a09840807387a084a0807387a0807387a0807387a0807384a787a3a073a341435154a1a471a051) = box27686_28_gram2057_run0 :=
  box27686_28_gram2057_run0_eq

private def box27686_28_gram2057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2057_run0 0 0 1 7 (-106539228433173) false).map Grid.toRows)
private def box27686_28_gram2057_left : Option (Grid 12) := box27686_28_gram2057_leftRows.map Grid.ofRows
private theorem box27686_28_gram2057_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2057_run0 0 0 1 7 (-106539228433173) false = box27686_28_gram2057_left := by decide +kernel

private def box27686_28_gram2057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2057_run0 0 0 1 7 (-106539228433173) true).map Grid.toRows)
private def box27686_28_gram2057_right : Option (Grid 12) := box27686_28_gram2057_rightRows.map Grid.ofRows
private theorem box27686_28_gram2057_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2057_run0 0 0 1 7 (-106539228433173) true = box27686_28_gram2057_right := by decide +kernel

private def box27686_28_gram2058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2057_left.bind (run row27686Orientation.signs 4 0x8174849387a14371))).map Grid.toRows)
private def box27686_28_gram2058_run0 : Option (Grid 12) := box27686_28_gram2058_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2058_run0_eq : (box27686_28_gram2057_left.bind (run row27686Orientation.signs 4 0x8174849387a14371)) = box27686_28_gram2058_run0 := by decide +kernel

private theorem box27686_28_gram2058_run : box27686_28_gram2057_left.bind (run row27686Orientation.signs 4 0x8174849387a14371) = box27686_28_gram2058_run0 :=
  box27686_28_gram2058_run0_eq

def box27686_28_gram2058 : Tree 12 := .close 4 0x8174849387a14371
private theorem box27686_28_gram2058_checked : box27686_28_gram2058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2057_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2058_run (by decide +kernel)

private def box27686_28_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2057_right.bind (run row27686Orientation.signs 10 0x941040a8917484939783807387a1a47143717031))).map Grid.toRows)
private def box27686_28_gram2059_run0 : Option (Grid 12) := box27686_28_gram2059_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2059_run0_eq : (box27686_28_gram2057_right.bind (run row27686Orientation.signs 10 0x941040a8917484939783807387a1a47143717031)) = box27686_28_gram2059_run0 := by decide +kernel

private theorem box27686_28_gram2059_run : box27686_28_gram2057_right.bind (run row27686Orientation.signs 10 0x941040a8917484939783807387a1a47143717031) = box27686_28_gram2059_run0 :=
  box27686_28_gram2059_run0_eq

def box27686_28_gram2059 : Tree 12 := .close 10 0x941040a8917484939783807387a1a47143717031
private theorem box27686_28_gram2059_checked : box27686_28_gram2059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2057_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2059_run (by decide +kernel)

def box27686_28_gram2057 : Tree 12 := .split 30 0x8193917398409174978387a084a0807387a0807387a09840807387a084a0807387a0807387a0807387a0807384a787a3a073a341435154a1a471a051 1 7 (-106539228433173) box27686_28_gram2058 box27686_28_gram2059
private theorem box27686_28_gram2057_checked : box27686_28_gram2057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2056_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2057_run box27686_28_gram2057_left_eq box27686_28_gram2057_right_eq box27686_28_gram2058_checked box27686_28_gram2059_checked

private def box27686_28_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2056_right.bind (run row27686Orientation.signs 30 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a3a073a451a3415431a37553714351602161a575a184a154a1a471a051))).map Grid.toRows)
private def box27686_28_gram2060_run0 : Option (Grid 12) := box27686_28_gram2060_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2060_run0_eq : (box27686_28_gram2056_right.bind (run row27686Orientation.signs 30 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a3a073a451a3415431a37553714351602161a575a184a154a1a471a051)) = box27686_28_gram2060_run0 := by decide +kernel

private theorem box27686_28_gram2060_run : box27686_28_gram2056_right.bind (run row27686Orientation.signs 30 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a3a073a451a3415431a37553714351602161a575a184a154a1a471a051) = box27686_28_gram2060_run0 :=
  box27686_28_gram2060_run0_eq

private def box27686_28_gram2060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2060_run0 0 0 1 7 (-106539228433173) false).map Grid.toRows)
private def box27686_28_gram2060_left : Option (Grid 12) := box27686_28_gram2060_leftRows.map Grid.ofRows
private theorem box27686_28_gram2060_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2060_run0 0 0 1 7 (-106539228433173) false = box27686_28_gram2060_left := by decide +kernel

private def box27686_28_gram2060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2060_run0 0 0 1 7 (-106539228433173) true).map Grid.toRows)
private def box27686_28_gram2060_right : Option (Grid 12) := box27686_28_gram2060_rightRows.map Grid.ofRows
private theorem box27686_28_gram2060_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2060_run0 0 0 1 7 (-106539228433173) true = box27686_28_gram2060_right := by decide +kernel

private def box27686_28_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2060_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_28_gram2061_run0 : Option (Grid 12) := box27686_28_gram2061_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2061_run0_eq : (box27686_28_gram2060_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_28_gram2061_run0 := by decide +kernel

private theorem box27686_28_gram2061_run : box27686_28_gram2060_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_28_gram2061_run0 :=
  box27686_28_gram2061_run0_eq

def box27686_28_gram2061 : Tree 12 := .close 2 0xa7517531
private theorem box27686_28_gram2061_checked : box27686_28_gram2061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2060_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2061_run (by decide +kernel)

private def box27686_28_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2060_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a07380736352957182718741a3414031a62187a084a0a490a9409740213090a38193a983a27352738073914361524351a3415031403198a087a03270a94021306320a37580a490a38493a9835273a07380735471537143517051a3415031403198a087a03270a9409840a675a375807375a154a1a471637143717051703187a084a0))).map Grid.toRows)
private def box27686_28_gram2062_run0 : Option (Grid 12) := box27686_28_gram2062_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2062_run0_eq : (box27686_28_gram2060_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a07380736352957182718741a3414031a62187a084a0a490a9409740213090a38193a983a27352738073914361524351a3415031403198a087a03270a94021306320a37580a490a38493a9835273a07380735471537143517051a3415031403198a087a03270a9409840a675a375807375a154a1a471637143717051703187a084a0)) = box27686_28_gram2062_run0 := by decide +kernel

private def box27686_28_gram2062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2062_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a07380736352957182718741a3414031a62187a084a0a490a9409740213090a38193a983a27352738073914361524351a3415031403198a087a03270a94021306320))).map Grid.toRows)
private def box27686_28_gram2062_run32 : Option (Grid 12) := box27686_28_gram2062_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2062_run32_eq : (box27686_28_gram2062_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a07380736352957182718741a3414031a62187a084a0a490a9409740213090a38193a983a27352738073914361524351a3415031403198a087a03270a94021306320)) = box27686_28_gram2062_run32 := by decide +kernel

private def box27686_28_gram2062_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2062_run32.bind (run row27686Orientation.signs 27 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a073))).map Grid.toRows)
private def box27686_28_gram2062_run64 : Option (Grid 12) := box27686_28_gram2062_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2062_run64_eq : (box27686_28_gram2062_run32.bind (run row27686Orientation.signs 27 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a073)) = box27686_28_gram2062_run64 := by decide +kernel

private theorem box27686_28_gram2062_run : box27686_28_gram2060_right.bind (run row27686Orientation.signs 91 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a07380736352957182718741a3414031a62187a084a0a490a9409740213090a38193a983a27352738073914361524351a3415031403198a087a03270a94021306320a37580a490a38493a9835273a07380735471537143517051a3415031403198a087a03270a9409840a675a375807375a154a1a471637143717051703187a084a0) = box27686_28_gram2062_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a07380736352957182718741a3414031a62187a084a0a490a9409740213090a38193a983a27352738073914361524351a3415031403198a087a03270a94021306320a37580a490a38493a9835273a07380735471537143517051a3415031403198a087a03270a9409840a675a375807375a154a1a471637143717051703187a084a0 box27686_28_gram2062_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a07380736352957182718741a3414031a62187a084a0a490a9409740213090a38193a983a27352738073914361524351a3415031403198a087a03270a94021306320 box27686_28_gram2062_run32_eq (box27686_28_gram2062_run64_eq))

def box27686_28_gram2062 : Tree 12 := .close 91 0x862182a086b996b896a561a598a38193a98391738073a341a621862187a082a0a490a940954086b961a598a396a390a3a983a273a07380736352957182718741a3414031a62187a084a0a490a9409740213090a38193a983a27352738073914361524351a3415031403198a087a03270a94021306320a37580a490a38493a9835273a07380735471537143517051a3415031403198a087a03270a9409840a675a375807375a154a1a471637143717051703187a084a0
private theorem box27686_28_gram2062_checked : box27686_28_gram2062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2060_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2062_run (by decide +kernel)

def box27686_28_gram2060 : Tree 12 := .split 30 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a3a073a451a3415431a37553714351602161a575a184a154a1a471a051 1 7 (-106539228433173) box27686_28_gram2061 box27686_28_gram2062
private theorem box27686_28_gram2060_checked : box27686_28_gram2060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2056_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2060_run box27686_28_gram2060_left_eq box27686_28_gram2060_right_eq box27686_28_gram2061_checked box27686_28_gram2062_checked

def box27686_28_gram2056 : Tree 12 := .split 9 0x213032102130321050734371327175317031 1 10 (130234429369519) box27686_28_gram2057 box27686_28_gram2060
private theorem box27686_28_gram2056_checked : box27686_28_gram2056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2048_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2056_run box27686_28_gram2056_left_eq box27686_28_gram2056_right_eq box27686_28_gram2057_checked box27686_28_gram2060_checked

def box27686_28_gram2048 : Tree 12 := .split 2 0xa94175a1 3 7 (56241106166754) box27686_28_gram2049 box27686_28_gram2056
theorem box27686_28_gram2048_checked : box27686_28_gram2048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2047_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2048_run box27686_28_gram2048_left_eq box27686_28_gram2048_right_eq box27686_28_gram2049_checked box27686_28_gram2056_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
