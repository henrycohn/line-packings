module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1137_left.bind (run row27686Orientation.signs 3 0x9830807387a1))).map Grid.toRows)
private def box27686_21_gram1138_run0 : Option (Grid 12) := box27686_21_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1138_run0_eq : (box27686_21_gram1137_left.bind (run row27686Orientation.signs 3 0x9830807387a1)) = box27686_21_gram1138_run0 := by decide +kernel

private theorem box27686_21_gram1138_run : box27686_21_gram1137_left.bind (run row27686Orientation.signs 3 0x9830807387a1) = box27686_21_gram1138_run0 :=
  box27686_21_gram1138_run0_eq

private def box27686_21_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1138_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1138_left : Option (Grid 12) := box27686_21_gram1138_leftRows.map Grid.ofRows
private theorem box27686_21_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1138_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1138_left := by decide +kernel

private def box27686_21_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1138_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1138_right : Option (Grid 12) := box27686_21_gram1138_rightRows.map Grid.ofRows
private theorem box27686_21_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1138_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1138_right := by decide +kernel

private def box27686_21_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1138_left.bind (run row27686Orientation.signs 3 0x43a775a1a471))).map Grid.toRows)
private def box27686_21_gram1139_run0 : Option (Grid 12) := box27686_21_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1139_run0_eq : (box27686_21_gram1138_left.bind (run row27686Orientation.signs 3 0x43a775a1a471)) = box27686_21_gram1139_run0 := by decide +kernel

private theorem box27686_21_gram1139_run : box27686_21_gram1138_left.bind (run row27686Orientation.signs 3 0x43a775a1a471) = box27686_21_gram1139_run0 :=
  box27686_21_gram1139_run0_eq

private def box27686_21_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1139_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1139_left : Option (Grid 12) := box27686_21_gram1139_leftRows.map Grid.ofRows
private theorem box27686_21_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1139_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1139_left := by decide +kernel

private def box27686_21_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1139_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1139_right : Option (Grid 12) := box27686_21_gram1139_rightRows.map Grid.ofRows
private theorem box27686_21_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1139_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1139_right := by decide +kernel

private def box27686_21_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1139_left.bind (run row27686Orientation.signs 27 0x8193917497838173637287a181939174978387a181939840403184a0327043a78493a073765391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1140_run0 : Option (Grid 12) := box27686_21_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1140_run0_eq : (box27686_21_gram1139_left.bind (run row27686Orientation.signs 27 0x8193917497838173637287a181939174978387a181939840403184a0327043a78493a073765391436372a072a3715371437170313270)) = box27686_21_gram1140_run0 := by decide +kernel

private theorem box27686_21_gram1140_run : box27686_21_gram1139_left.bind (run row27686Orientation.signs 27 0x8193917497838173637287a181939174978387a181939840403184a0327043a78493a073765391436372a072a3715371437170313270) = box27686_21_gram1140_run0 :=
  box27686_21_gram1140_run0_eq

private def box27686_21_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1140_run0 0 0 1 7 (-42097578060087) false).map Grid.toRows)
private def box27686_21_gram1140_left : Option (Grid 12) := box27686_21_gram1140_leftRows.map Grid.ofRows
private theorem box27686_21_gram1140_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1140_run0 0 0 1 7 (-42097578060087) false = box27686_21_gram1140_left := by decide +kernel

private def box27686_21_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1140_run0 0 0 1 7 (-42097578060087) true).map Grid.toRows)
private def box27686_21_gram1140_right : Option (Grid 12) := box27686_21_gram1140_rightRows.map Grid.ofRows
private theorem box27686_21_gram1140_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1140_run0 0 0 1 7 (-42097578060087) true = box27686_21_gram1140_right := by decide +kernel

private def box27686_21_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1140_left.bind (run row27686Orientation.signs 32 0x861086b960a996b896a561a5a685a97481939783867381738073a653984376929672635287a19571857153718741954185419731903184a092a03270a940917484938193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram1141_run0 : Option (Grid 12) := box27686_21_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1141_run0_eq : (box27686_21_gram1140_left.bind (run row27686Orientation.signs 32 0x861086b960a996b896a561a5a685a97481939783867381738073a653984376929672635287a19571857153718741954185419731903184a092a03270a940917484938193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031)) = box27686_21_gram1141_run0 := by decide +kernel

private def box27686_21_gram1141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1141_run0.bind (run row27686Orientation.signs 22 0x861086b960a996b896a561a5a685a97481939783867381738073a653984376929672635287a1957185715371))).map Grid.toRows)
private def box27686_21_gram1141_run32 : Option (Grid 12) := box27686_21_gram1141_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1141_run32_eq : (box27686_21_gram1141_run0.bind (run row27686Orientation.signs 22 0x861086b960a996b896a561a5a685a97481939783867381738073a653984376929672635287a1957185715371)) = box27686_21_gram1141_run32 := by decide +kernel

private theorem box27686_21_gram1141_run : box27686_21_gram1140_left.bind (run row27686Orientation.signs 54 0x861086b960a996b896a561a5a685a97481939783867381738073a653984376929672635287a19571857153718741954185419731903184a092a03270a940917484938193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031) = box27686_21_gram1141_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x861086b960a996b896a561a5a685a97481939783867381738073a653984376929672635287a19571857153718741954185419731903184a092a03270a940917484938193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031 box27686_21_gram1141_run0_eq (box27686_21_gram1141_run32_eq)

def box27686_21_gram1141 : Tree 12 := .close 54 0x861086b960a996b896a561a5a685a97481939783867381738073a653984376929672635287a19571857153718741954185419731903184a092a03270a940917484938193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031
private theorem box27686_21_gram1141_checked : box27686_21_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1140_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1141_run (by decide +kernel)

private def box27686_21_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1140_right.bind (run row27686Orientation.signs 32 0x826186b996b896a586a561a582732173a6539843635287a1957185715371954184a03270a9408193a98352738173a07380739143a07287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_21_gram1142_run0 : Option (Grid 12) := box27686_21_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1142_run0_eq : (box27686_21_gram1140_right.bind (run row27686Orientation.signs 32 0x826186b996b896a586a561a582732173a6539843635287a1957185715371954184a03270a9408193a98352738173a07380739143a07287a175a1a4715471a371537143717031)) = box27686_21_gram1142_run0 := by decide +kernel

private def box27686_21_gram1142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1142_run0.bind (run row27686Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27686_21_gram1142_run32 : Option (Grid 12) := box27686_21_gram1142_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1142_run32_eq : (box27686_21_gram1142_run0.bind (run row27686Orientation.signs 3 0x826186b996b8)) = box27686_21_gram1142_run32 := by decide +kernel

private theorem box27686_21_gram1142_run : box27686_21_gram1140_right.bind (run row27686Orientation.signs 35 0x826186b996b896a586a561a582732173a6539843635287a1957185715371954184a03270a9408193a98352738173a07380739143a07287a175a1a4715471a371537143717031) = box27686_21_gram1142_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x826186b996b896a586a561a582732173a6539843635287a1957185715371954184a03270a9408193a98352738173a07380739143a07287a175a1a4715471a371537143717031 box27686_21_gram1142_run0_eq (box27686_21_gram1142_run32_eq)

def box27686_21_gram1142 : Tree 12 := .close 35 0x826186b996b896a586a561a582732173a6539843635287a1957185715371954184a03270a9408193a98352738173a07380739143a07287a175a1a4715471a371537143717031
private theorem box27686_21_gram1142_checked : box27686_21_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1140_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1142_run (by decide +kernel)

def box27686_21_gram1140 : Tree 12 := .split 27 0x8193917497838173637287a181939174978387a181939840403184a0327043a78493a073765391436372a072a3715371437170313270 1 7 (-42097578060087) box27686_21_gram1141 box27686_21_gram1142
private theorem box27686_21_gram1140_checked : box27686_21_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1139_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1140_run box27686_21_gram1140_left_eq box27686_21_gram1140_right_eq box27686_21_gram1141_checked box27686_21_gram1142_checked

private def box27686_21_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1139_right.bind (run row27686Orientation.signs 32 0x819376536372917497837653637287a181939174978387a1819384a09174978387a1819376539840a2732173914364726372403184a08490327043a7a0738073a371537143717031))).map Grid.toRows)
private def box27686_21_gram1143_run0 : Option (Grid 12) := box27686_21_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1143_run0_eq : (box27686_21_gram1139_right.bind (run row27686Orientation.signs 32 0x819376536372917497837653637287a181939174978387a1819384a09174978387a1819376539840a2732173914364726372403184a08490327043a7a0738073a371537143717031)) = box27686_21_gram1143_run0 := by decide +kernel

private def box27686_21_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1143_run0.bind (run row27686Orientation.signs 4 0x8193765363729174))).map Grid.toRows)
private def box27686_21_gram1143_run32 : Option (Grid 12) := box27686_21_gram1143_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1143_run32_eq : (box27686_21_gram1143_run0.bind (run row27686Orientation.signs 4 0x8193765363729174)) = box27686_21_gram1143_run32 := by decide +kernel

private theorem box27686_21_gram1143_run : box27686_21_gram1139_right.bind (run row27686Orientation.signs 36 0x819376536372917497837653637287a181939174978387a1819384a09174978387a1819376539840a2732173914364726372403184a08490327043a7a0738073a371537143717031) = box27686_21_gram1143_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x819376536372917497837653637287a181939174978387a1819384a09174978387a1819376539840a2732173914364726372403184a08490327043a7a0738073a371537143717031 box27686_21_gram1143_run0_eq (box27686_21_gram1143_run32_eq)

private def box27686_21_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1143_run32 0 0 1 7 (-42097578060087) false).map Grid.toRows)
private def box27686_21_gram1143_left : Option (Grid 12) := box27686_21_gram1143_leftRows.map Grid.ofRows
private theorem box27686_21_gram1143_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1143_run32 0 0 1 7 (-42097578060087) false = box27686_21_gram1143_left := by decide +kernel

private def box27686_21_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1143_run32 0 0 1 7 (-42097578060087) true).map Grid.toRows)
private def box27686_21_gram1143_right : Option (Grid 12) := box27686_21_gram1143_rightRows.map Grid.ofRows
private theorem box27686_21_gram1143_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1143_run32 0 0 1 7 (-42097578060087) true = box27686_21_gram1143_right := by decide +kernel

private def box27686_21_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1143_left.bind (run row27686Orientation.signs 32 0x70626081768086b960a996b861a5a6858673857381738073a6539843904376929672635287a18571537197318731403184a092a032a063703270a94087a38193a983978352738173a0738073765391439043a072607287a175a1a471a371637153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1144_run0 : Option (Grid 12) := box27686_21_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1144_run0_eq : (box27686_21_gram1143_left.bind (run row27686Orientation.signs 32 0x70626081768086b960a996b861a5a6858673857381738073a6539843904376929672635287a18571537197318731403184a092a032a063703270a94087a38193a983978352738173a0738073765391439043a072607287a175a1a471a371637153714371a2717031)) = box27686_21_gram1144_run0 := by decide +kernel

private def box27686_21_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1144_run0.bind (run row27686Orientation.signs 20 0x70626081768086b960a996b861a5a6858673857381738073a6539843904376929672635287a18571))).map Grid.toRows)
private def box27686_21_gram1144_run32 : Option (Grid 12) := box27686_21_gram1144_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1144_run32_eq : (box27686_21_gram1144_run0.bind (run row27686Orientation.signs 20 0x70626081768086b960a996b861a5a6858673857381738073a6539843904376929672635287a18571)) = box27686_21_gram1144_run32 := by decide +kernel

private theorem box27686_21_gram1144_run : box27686_21_gram1143_left.bind (run row27686Orientation.signs 52 0x70626081768086b960a996b861a5a6858673857381738073a6539843904376929672635287a18571537197318731403184a092a032a063703270a94087a38193a983978352738173a0738073765391439043a072607287a175a1a471a371637153714371a2717031) = box27686_21_gram1144_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x70626081768086b960a996b861a5a6858673857381738073a6539843904376929672635287a18571537197318731403184a092a032a063703270a94087a38193a983978352738173a0738073765391439043a072607287a175a1a471a371637153714371a2717031 box27686_21_gram1144_run0_eq (box27686_21_gram1144_run32_eq)

def box27686_21_gram1144 : Tree 12 := .close 52 0x70626081768086b960a996b861a5a6858673857381738073a6539843904376929672635287a18571537197318731403184a092a032a063703270a94087a38193a983978352738173a0738073765391439043a072607287a175a1a471a371637153714371a2717031
private theorem box27686_21_gram1144_checked : box27686_21_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1143_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1144_run (by decide +kernel)

private def box27686_21_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1143_right.bind (run row27686Orientation.signs 32 0x218686756175762186b996b861a5857382732173a65398439672635287a15371973184a092a063703270a940864084938193a9835273a07380737653645391436372a072607275a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1145_run0 : Option (Grid 12) := box27686_21_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1145_run0_eq : (box27686_21_gram1143_right.bind (run row27686Orientation.signs 32 0x218686756175762186b996b861a5857382732173a65398439672635287a15371973184a092a063703270a940864084938193a9835273a07380737653645391436372a072607275a1a4715471a371637153714371a2717031)) = box27686_21_gram1145_run0 := by decide +kernel

private def box27686_21_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1145_run0.bind (run row27686Orientation.signs 12 0x218686756175762186b996b861a5857382732173a6539843))).map Grid.toRows)
private def box27686_21_gram1145_run32 : Option (Grid 12) := box27686_21_gram1145_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1145_run32_eq : (box27686_21_gram1145_run0.bind (run row27686Orientation.signs 12 0x218686756175762186b996b861a5857382732173a6539843)) = box27686_21_gram1145_run32 := by decide +kernel

private theorem box27686_21_gram1145_run : box27686_21_gram1143_right.bind (run row27686Orientation.signs 44 0x218686756175762186b996b861a5857382732173a65398439672635287a15371973184a092a063703270a940864084938193a9835273a07380737653645391436372a072607275a1a4715471a371637153714371a2717031) = box27686_21_gram1145_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x218686756175762186b996b861a5857382732173a65398439672635287a15371973184a092a063703270a940864084938193a9835273a07380737653645391436372a072607275a1a4715471a371637153714371a2717031 box27686_21_gram1145_run0_eq (box27686_21_gram1145_run32_eq)

def box27686_21_gram1145 : Tree 12 := .close 44 0x218686756175762186b996b861a5857382732173a65398439672635287a15371973184a092a063703270a940864084938193a9835273a07380737653645391436372a072607275a1a4715471a371637153714371a2717031
private theorem box27686_21_gram1145_checked : box27686_21_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1143_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1145_run (by decide +kernel)

def box27686_21_gram1143 : Tree 12 := .split 36 0x819376536372917497837653637287a181939174978387a1819384a09174978387a1819376539840a2732173914364726372403184a08490327043a7a0738073a371537143717031 1 7 (-42097578060087) box27686_21_gram1144 box27686_21_gram1145
private theorem box27686_21_gram1143_checked : box27686_21_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1139_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1143_run box27686_21_gram1143_left_eq box27686_21_gram1143_right_eq box27686_21_gram1144_checked box27686_21_gram1145_checked

def box27686_21_gram1139 : Tree 12 := .split 3 0x43a775a1a471 3 7 (95129900223887) box27686_21_gram1140 box27686_21_gram1143
private theorem box27686_21_gram1139_checked : box27686_21_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1138_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1139_run box27686_21_gram1139_left_eq box27686_21_gram1139_right_eq box27686_21_gram1140_checked box27686_21_gram1143_checked

private def box27686_21_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1138_right.bind (run row27686Orientation.signs 16 0x984084a0807387a1a05170515031849350435341403143a775a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1146_run0 : Option (Grid 12) := box27686_21_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1146_run0_eq : (box27686_21_gram1138_right.bind (run row27686Orientation.signs 16 0x984084a0807387a1a05170515031849350435341403143a775a154a1a471a371)) = box27686_21_gram1146_run0 := by decide +kernel

private theorem box27686_21_gram1146_run : box27686_21_gram1138_right.bind (run row27686Orientation.signs 16 0x984084a0807387a1a05170515031849350435341403143a775a154a1a471a371) = box27686_21_gram1146_run0 :=
  box27686_21_gram1146_run0_eq

private def box27686_21_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1146_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1146_left : Option (Grid 12) := box27686_21_gram1146_leftRows.map Grid.ofRows
private theorem box27686_21_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1146_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1146_left := by decide +kernel

private def box27686_21_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1146_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1146_right : Option (Grid 12) := box27686_21_gram1146_rightRows.map Grid.ofRows
private theorem box27686_21_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1146_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1146_right := by decide +kernel

private def box27686_21_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1146_left.bind (run row27686Orientation.signs 12 0x63724031327043a78193765391436372a371437170313270))).map Grid.toRows)
private def box27686_21_gram1147_run0 : Option (Grid 12) := box27686_21_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1147_run0_eq : (box27686_21_gram1146_left.bind (run row27686Orientation.signs 12 0x63724031327043a78193765391436372a371437170313270)) = box27686_21_gram1147_run0 := by decide +kernel

private theorem box27686_21_gram1147_run : box27686_21_gram1146_left.bind (run row27686Orientation.signs 12 0x63724031327043a78193765391436372a371437170313270) = box27686_21_gram1147_run0 :=
  box27686_21_gram1147_run0_eq

private def box27686_21_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1147_run0 0 0 1 7 (-42097578060087) false).map Grid.toRows)
private def box27686_21_gram1147_left : Option (Grid 12) := box27686_21_gram1147_leftRows.map Grid.ofRows
private theorem box27686_21_gram1147_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1147_run0 0 0 1 7 (-42097578060087) false = box27686_21_gram1147_left := by decide +kernel

private def box27686_21_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1147_run0 0 0 1 7 (-42097578060087) true).map Grid.toRows)
private def box27686_21_gram1147_right : Option (Grid 12) := box27686_21_gram1147_rightRows.map Grid.ofRows
private theorem box27686_21_gram1147_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1147_run0 0 0 1 7 (-42097578060087) true = box27686_21_gram1147_right := by decide +kernel

private def box27686_21_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1147_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b861a5867381738073a653984376929672635287a15371973184a092a032a03270a94043a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram1148_run0 : Option (Grid 12) := box27686_21_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1148_run0_eq : (box27686_21_gram1147_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b861a5867381738073a653984376929672635287a15371973184a092a032a03270a94043a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031)) = box27686_21_gram1148_run0 := by decide +kernel

private def box27686_21_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1148_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b861a5867381738073))).map Grid.toRows)
private def box27686_21_gram1148_run32 : Option (Grid 12) := box27686_21_gram1148_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1148_run32_eq : (box27686_21_gram1148_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b861a5867381738073)) = box27686_21_gram1148_run32 := by decide +kernel

private theorem box27686_21_gram1148_run : box27686_21_gram1147_left.bind (run row27686Orientation.signs 41 0x70627681608186b996b861a5867381738073a653984376929672635287a15371973184a092a032a03270a94043a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031) = box27686_21_gram1148_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x70627681608186b996b861a5867381738073a653984376929672635287a15371973184a092a032a03270a94043a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031 box27686_21_gram1148_run0_eq (box27686_21_gram1148_run32_eq)

def box27686_21_gram1148 : Tree 12 := .close 41 0x70627681608186b996b861a5867381738073a653984376929672635287a15371973184a092a032a03270a94043a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031
private theorem box27686_21_gram1148_checked : box27686_21_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1147_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1148_run (by decide +kernel)

private def box27686_21_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1147_right.bind (run row27686Orientation.signs 32 0x98b6967597839843867195419731762184a096b821a786a561a58193a27321738073a653984391436352857154715371403184a0327087a35273a073807375a1a471a371537143717031))).map Grid.toRows)
private def box27686_21_gram1149_run0 : Option (Grid 12) := box27686_21_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1149_run0_eq : (box27686_21_gram1147_right.bind (run row27686Orientation.signs 32 0x98b6967597839843867195419731762184a096b821a786a561a58193a27321738073a653984391436352857154715371403184a0327087a35273a073807375a1a471a371537143717031)) = box27686_21_gram1149_run0 := by decide +kernel

private def box27686_21_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1149_run0.bind (run row27686Orientation.signs 5 0x98b69675978398438671))).map Grid.toRows)
private def box27686_21_gram1149_run32 : Option (Grid 12) := box27686_21_gram1149_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1149_run32_eq : (box27686_21_gram1149_run0.bind (run row27686Orientation.signs 5 0x98b69675978398438671)) = box27686_21_gram1149_run32 := by decide +kernel

private theorem box27686_21_gram1149_run : box27686_21_gram1147_right.bind (run row27686Orientation.signs 37 0x98b6967597839843867195419731762184a096b821a786a561a58193a27321738073a653984391436352857154715371403184a0327087a35273a073807375a1a471a371537143717031) = box27686_21_gram1149_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b6967597839843867195419731762184a096b821a786a561a58193a27321738073a653984391436352857154715371403184a0327087a35273a073807375a1a471a371537143717031 box27686_21_gram1149_run0_eq (box27686_21_gram1149_run32_eq)

def box27686_21_gram1149 : Tree 12 := .close 37 0x98b6967597839843867195419731762184a096b821a786a561a58193a27321738073a653984391436352857154715371403184a0327087a35273a073807375a1a471a371537143717031
private theorem box27686_21_gram1149_checked : box27686_21_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1147_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1149_run (by decide +kernel)

def box27686_21_gram1147 : Tree 12 := .split 12 0x63724031327043a78193765391436372a371437170313270 1 7 (-42097578060087) box27686_21_gram1148 box27686_21_gram1149
private theorem box27686_21_gram1147_checked : box27686_21_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1146_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1147_run box27686_21_gram1147_left_eq box27686_21_gram1147_right_eq box27686_21_gram1148_checked box27686_21_gram1149_checked

private def box27686_21_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1146_right.bind (run row27686Orientation.signs 16 0x637281937653914363724031327043a732a776536372a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1150_run0 : Option (Grid 12) := box27686_21_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1150_run0_eq : (box27686_21_gram1146_right.bind (run row27686Orientation.signs 16 0x637281937653914363724031327043a732a776536372a3715371437170313270)) = box27686_21_gram1150_run0 := by decide +kernel

private theorem box27686_21_gram1150_run : box27686_21_gram1146_right.bind (run row27686Orientation.signs 16 0x637281937653914363724031327043a732a776536372a3715371437170313270) = box27686_21_gram1150_run0 :=
  box27686_21_gram1150_run0_eq

private def box27686_21_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1150_run0 0 0 1 7 (-42097578060087) false).map Grid.toRows)
private def box27686_21_gram1150_left : Option (Grid 12) := box27686_21_gram1150_leftRows.map Grid.ofRows
private theorem box27686_21_gram1150_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1150_run0 0 0 1 7 (-42097578060087) false = box27686_21_gram1150_left := by decide +kernel

private def box27686_21_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1150_run0 0 0 1 7 (-42097578060087) true).map Grid.toRows)
private def box27686_21_gram1150_right : Option (Grid 12) := box27686_21_gram1150_rightRows.map Grid.ofRows
private theorem box27686_21_gram1150_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1150_run0 0 0 1 7 (-42097578060087) true = box27686_21_gram1150_right := by decide +kernel

private def box27686_21_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1150_left.bind (run row27686Orientation.signs 32 0x32656384648264816471427182618621762184a086b996b861a5849386738273527321738073a6539843769296726472635287a153719731403184a092a042a03270a94043a742a732a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram1151_run0 : Option (Grid 12) := box27686_21_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1151_run0_eq : (box27686_21_gram1150_left.bind (run row27686Orientation.signs 32 0x32656384648264816471427182618621762184a086b996b861a5849386738273527321738073a6539843769296726472635287a153719731403184a092a042a03270a94043a742a732a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031)) = box27686_21_gram1151_run0 := by decide +kernel

private def box27686_21_gram1151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1151_run0.bind (run row27686Orientation.signs 23 0x32656384648264816471427182618621762184a086b996b861a5849386738273527321738073a653984376929672))).map Grid.toRows)
private def box27686_21_gram1151_run32 : Option (Grid 12) := box27686_21_gram1151_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1151_run32_eq : (box27686_21_gram1151_run0.bind (run row27686Orientation.signs 23 0x32656384648264816471427182618621762184a086b996b861a5849386738273527321738073a653984376929672)) = box27686_21_gram1151_run32 := by decide +kernel

private theorem box27686_21_gram1151_run : box27686_21_gram1150_left.bind (run row27686Orientation.signs 55 0x32656384648264816471427182618621762184a086b996b861a5849386738273527321738073a6539843769296726472635287a153719731403184a092a042a03270a94043a742a732a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031) = box27686_21_gram1151_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x32656384648264816471427182618621762184a086b996b861a5849386738273527321738073a6539843769296726472635287a153719731403184a092a042a03270a94043a742a732a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031 box27686_21_gram1151_run0_eq (box27686_21_gram1151_run32_eq)

def box27686_21_gram1151 : Tree 12 := .close 55 0x32656384648264816471427182618621762184a086b996b861a5849386738273527321738073a6539843769296726472635287a153719731403184a092a042a03270a94043a742a732a78193a9839783a2735273a073807391439043a07287a175a1a471a3716371537143717031
private theorem box27686_21_gram1151_checked : box27686_21_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1150_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1151_run (by decide +kernel)

private def box27686_21_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1150_right.bind (run row27686Orientation.signs 32 0x98b6967586759843957195419731762184a096b886a561a5978321738073a6539843635285715471537184a0327087a381935273a07380739143a07287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_21_gram1152_run0 : Option (Grid 12) := box27686_21_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1152_run0_eq : (box27686_21_gram1150_right.bind (run row27686Orientation.signs 32 0x98b6967586759843957195419731762184a096b886a561a5978321738073a6539843635285715471537184a0327087a381935273a07380739143a07287a175a1a471a371537143717031)) = box27686_21_gram1152_run0 := by decide +kernel

private def box27686_21_gram1152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1152_run0.bind (run row27686Orientation.signs 5 0x98b69675867598439571))).map Grid.toRows)
private def box27686_21_gram1152_run32 : Option (Grid 12) := box27686_21_gram1152_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1152_run32_eq : (box27686_21_gram1152_run0.bind (run row27686Orientation.signs 5 0x98b69675867598439571)) = box27686_21_gram1152_run32 := by decide +kernel

private theorem box27686_21_gram1152_run : box27686_21_gram1150_right.bind (run row27686Orientation.signs 37 0x98b6967586759843957195419731762184a096b886a561a5978321738073a6539843635285715471537184a0327087a381935273a07380739143a07287a175a1a471a371537143717031) = box27686_21_gram1152_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b6967586759843957195419731762184a096b886a561a5978321738073a6539843635285715471537184a0327087a381935273a07380739143a07287a175a1a471a371537143717031 box27686_21_gram1152_run0_eq (box27686_21_gram1152_run32_eq)

def box27686_21_gram1152 : Tree 12 := .close 37 0x98b6967586759843957195419731762184a096b886a561a5978321738073a6539843635285715471537184a0327087a381935273a07380739143a07287a175a1a471a371537143717031
private theorem box27686_21_gram1152_checked : box27686_21_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1150_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1152_run (by decide +kernel)

def box27686_21_gram1150 : Tree 12 := .split 16 0x637281937653914363724031327043a732a776536372a3715371437170313270 1 7 (-42097578060087) box27686_21_gram1151 box27686_21_gram1152
private theorem box27686_21_gram1150_checked : box27686_21_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1146_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1150_run box27686_21_gram1150_left_eq box27686_21_gram1150_right_eq box27686_21_gram1151_checked box27686_21_gram1152_checked

def box27686_21_gram1146 : Tree 12 := .split 16 0x984084a0807387a1a05170515031849350435341403143a775a154a1a471a371 3 7 (95129900223887) box27686_21_gram1147 box27686_21_gram1150
private theorem box27686_21_gram1146_checked : box27686_21_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1138_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1146_run box27686_21_gram1146_left_eq box27686_21_gram1146_right_eq box27686_21_gram1147_checked box27686_21_gram1150_checked

def box27686_21_gram1138 : Tree 12 := .split 3 0x9830807387a1 1 10 (104969822908416) box27686_21_gram1139 box27686_21_gram1146
theorem box27686_21_gram1138_checked : box27686_21_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1137_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1138_run box27686_21_gram1138_left_eq box27686_21_gram1138_right_eq box27686_21_gram1139_checked box27686_21_gram1146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
