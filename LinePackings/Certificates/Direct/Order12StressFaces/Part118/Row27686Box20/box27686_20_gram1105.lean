module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1104_left.bind (run row27686Orientation.signs 3 0x87a3a273a371))).map Grid.toRows)
private def box27686_20_gram1105_run0 : Option (Grid 12) := box27686_20_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1105_run0_eq : (box27686_20_gram1104_left.bind (run row27686Orientation.signs 3 0x87a3a273a371)) = box27686_20_gram1105_run0 := by decide +kernel

private theorem box27686_20_gram1105_run : box27686_20_gram1104_left.bind (run row27686Orientation.signs 3 0x87a3a273a371) = box27686_20_gram1105_run0 :=
  box27686_20_gram1105_run0_eq

private def box27686_20_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1105_run0 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram1105_left : Option (Grid 12) := box27686_20_gram1105_leftRows.map Grid.ofRows
private theorem box27686_20_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1105_run0 0 0 1 10 (104582511931712) false = box27686_20_gram1105_left := by decide +kernel

private def box27686_20_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1105_run0 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram1105_right : Option (Grid 12) := box27686_20_gram1105_rightRows.map Grid.ofRows
private theorem box27686_20_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1105_run0 0 0 1 10 (104582511931712) true = box27686_20_gram1105_right := by decide +kernel

private def box27686_20_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1105_left.bind (run row27686Orientation.signs 6 0x403143a787a175a184a1a471))).map Grid.toRows)
private def box27686_20_gram1106_run0 : Option (Grid 12) := box27686_20_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1106_run0_eq : (box27686_20_gram1105_left.bind (run row27686Orientation.signs 6 0x403143a787a175a184a1a471)) = box27686_20_gram1106_run0 := by decide +kernel

private theorem box27686_20_gram1106_run : box27686_20_gram1105_left.bind (run row27686Orientation.signs 6 0x403143a787a175a184a1a471) = box27686_20_gram1106_run0 :=
  box27686_20_gram1106_run0_eq

private def box27686_20_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1106_run0 0 0 3 7 (106687073177002) false).map Grid.toRows)
private def box27686_20_gram1106_left : Option (Grid 12) := box27686_20_gram1106_leftRows.map Grid.ofRows
private theorem box27686_20_gram1106_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1106_run0 0 0 3 7 (106687073177002) false = box27686_20_gram1106_left := by decide +kernel

private def box27686_20_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1106_run0 0 0 3 7 (106687073177002) true).map Grid.toRows)
private def box27686_20_gram1106_right : Option (Grid 12) := box27686_20_gram1106_rightRows.map Grid.ofRows
private theorem box27686_20_gram1106_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1106_run0 0 0 3 7 (106687073177002) true = box27686_20_gram1106_right := by decide +kernel

private def box27686_20_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1106_left.bind (run row27686Orientation.signs 32 0x76536372765363727653637276536472637221a076536372a27121a076536372a27121a0984076536372403184a032702173a073807376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1107_run0 : Option (Grid 12) := box27686_20_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1107_run0_eq : (box27686_20_gram1106_left.bind (run row27686Orientation.signs 32 0x76536372765363727653637276536472637221a076536372a27121a076536372a27121a0984076536372403184a032702173a073807376536372a072a3715371437170313270)) = box27686_20_gram1107_run0 := by decide +kernel

private def box27686_20_gram1107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1107_run0.bind (run row27686Orientation.signs 3 0x765363727653))).map Grid.toRows)
private def box27686_20_gram1107_run32 : Option (Grid 12) := box27686_20_gram1107_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1107_run32_eq : (box27686_20_gram1107_run0.bind (run row27686Orientation.signs 3 0x765363727653)) = box27686_20_gram1107_run32 := by decide +kernel

private theorem box27686_20_gram1107_run : box27686_20_gram1106_left.bind (run row27686Orientation.signs 35 0x76536372765363727653637276536472637221a076536372a27121a076536372a27121a0984076536372403184a032702173a073807376536372a072a3715371437170313270) = box27686_20_gram1107_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x76536372765363727653637276536472637221a076536372a27121a076536372a27121a0984076536372403184a032702173a073807376536372a072a3715371437170313270 box27686_20_gram1107_run0_eq (box27686_20_gram1107_run32_eq)

private def box27686_20_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1107_run32 0 0 1 7 (-41586460235850) false).map Grid.toRows)
private def box27686_20_gram1107_left : Option (Grid 12) := box27686_20_gram1107_leftRows.map Grid.ofRows
private theorem box27686_20_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1107_run32 0 0 1 7 (-41586460235850) false = box27686_20_gram1107_left := by decide +kernel

private def box27686_20_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1107_run32 0 0 1 7 (-41586460235850) true).map Grid.toRows)
private def box27686_20_gram1107_right : Option (Grid 12) := box27686_20_gram1107_rightRows.map Grid.ofRows
private theorem box27686_20_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1107_run32 0 0 1 7 (-41586460235850) true = box27686_20_gram1107_right := by decide +kernel

private def box27686_20_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1107_left.bind (run row27686Orientation.signs 32 0x763276806370762086b963b960a996b8b398a6858673857380739843904376929672635287a152a185715371527197318731403184a092a021a063703270a9408193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031))).map Grid.toRows)
private def box27686_20_gram1108_run0 : Option (Grid 12) := box27686_20_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1108_run0_eq : (box27686_20_gram1107_left.bind (run row27686Orientation.signs 32 0x763276806370762086b963b960a996b8b398a6858673857380739843904376929672635287a152a185715371527197318731403184a092a021a063703270a9408193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031)) = box27686_20_gram1108_run0 := by decide +kernel

private def box27686_20_gram1108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1108_run0.bind (run row27686Orientation.signs 22 0x763276806370762086b963b960a996b8b398a6858673857380739843904376929672635287a152a185715371))).map Grid.toRows)
private def box27686_20_gram1108_run32 : Option (Grid 12) := box27686_20_gram1108_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1108_run32_eq : (box27686_20_gram1108_run0.bind (run row27686Orientation.signs 22 0x763276806370762086b963b960a996b8b398a6858673857380739843904376929672635287a152a185715371)) = box27686_20_gram1108_run32 := by decide +kernel

private theorem box27686_20_gram1108_run : box27686_20_gram1107_left.bind (run row27686Orientation.signs 54 0x763276806370762086b963b960a996b8b398a6858673857380739843904376929672635287a152a185715371527197318731403184a092a021a063703270a9408193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031) = box27686_20_gram1108_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x763276806370762086b963b960a996b8b398a6858673857380739843904376929672635287a152a185715371527197318731403184a092a021a063703270a9408193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031 box27686_20_gram1108_run0_eq (box27686_20_gram1108_run32_eq)

def box27686_20_gram1108 : Tree 12 := .close 54 0x763276806370762086b963b960a996b8b398a6858673857380739843904376929672635287a152a185715371527197318731403184a092a021a063703270a9408193a98397838173a07380737653914390436372a072607287a175a1a471a371637153714371a27132717031
private theorem box27686_20_gram1108_checked : box27686_20_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1107_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1108_run (by decide +kernel)

private def box27686_20_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1107_right.bind (run row27686Orientation.signs 32 0x846264714271762184a082a06480612086b996b821738073984376929672647287a19731403184a092a042a03270a940864084938193a983a07364539143a0726072a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_20_gram1109_run0 : Option (Grid 12) := box27686_20_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1109_run0_eq : (box27686_20_gram1107_right.bind (run row27686Orientation.signs 32 0x846264714271762184a082a06480612086b996b821738073984376929672647287a19731403184a092a042a03270a940864084938193a983a07364539143a0726072a4715471a371637153714371a2717031)) = box27686_20_gram1109_run0 := by decide +kernel

private def box27686_20_gram1109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1109_run0.bind (run row27686Orientation.signs 9 0x846264714271762184a082a06480612086b9))).map Grid.toRows)
private def box27686_20_gram1109_run32 : Option (Grid 12) := box27686_20_gram1109_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1109_run32_eq : (box27686_20_gram1109_run0.bind (run row27686Orientation.signs 9 0x846264714271762184a082a06480612086b9)) = box27686_20_gram1109_run32 := by decide +kernel

private theorem box27686_20_gram1109_run : box27686_20_gram1107_right.bind (run row27686Orientation.signs 41 0x846264714271762184a082a06480612086b996b821738073984376929672647287a19731403184a092a042a03270a940864084938193a983a07364539143a0726072a4715471a371637153714371a2717031) = box27686_20_gram1109_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x846264714271762184a082a06480612086b996b821738073984376929672647287a19731403184a092a042a03270a940864084938193a983a07364539143a0726072a4715471a371637153714371a2717031 box27686_20_gram1109_run0_eq (box27686_20_gram1109_run32_eq)

def box27686_20_gram1109 : Tree 12 := .close 41 0x846264714271762184a082a06480612086b996b821738073984376929672647287a19731403184a092a042a03270a940864084938193a983a07364539143a0726072a4715471a371637153714371a2717031
private theorem box27686_20_gram1109_checked : box27686_20_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1107_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1109_run (by decide +kernel)

def box27686_20_gram1107 : Tree 12 := .split 35 0x76536372765363727653637276536472637221a076536372a27121a076536372a27121a0984076536372403184a032702173a073807376536372a072a3715371437170313270 1 7 (-41586460235850) box27686_20_gram1108 box27686_20_gram1109
private theorem box27686_20_gram1107_checked : box27686_20_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1106_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1107_run box27686_20_gram1107_left_eq box27686_20_gram1107_right_eq box27686_20_gram1108_checked box27686_20_gram1109_checked

private def box27686_20_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1106_right.bind (run row27686Orientation.signs 31 0xb793b1939783b18321a0b398a27121a0984081737653914364726372a271403184a042a08490327043a72173a073807376536372a072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1110_run0 : Option (Grid 12) := box27686_20_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1110_run0_eq : (box27686_20_gram1106_right.bind (run row27686Orientation.signs 31 0xb793b1939783b18321a0b398a27121a0984081737653914364726372a271403184a042a08490327043a72173a073807376536372a072a371537143717031)) = box27686_20_gram1110_run0 := by decide +kernel

private theorem box27686_20_gram1110_run : box27686_20_gram1106_right.bind (run row27686Orientation.signs 31 0xb793b1939783b18321a0b398a27121a0984081737653914364726372a271403184a042a08490327043a72173a073807376536372a072a371537143717031) = box27686_20_gram1110_run0 :=
  box27686_20_gram1110_run0_eq

private def box27686_20_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1110_run0 0 0 1 7 (-41586460235850) false).map Grid.toRows)
private def box27686_20_gram1110_left : Option (Grid 12) := box27686_20_gram1110_leftRows.map Grid.ofRows
private theorem box27686_20_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1110_run0 0 0 1 7 (-41586460235850) false = box27686_20_gram1110_left := by decide +kernel

private def box27686_20_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1110_run0 0 0 1 7 (-41586460235850) true).map Grid.toRows)
private def box27686_20_gram1110_right : Option (Grid 12) := box27686_20_gram1110_rightRows.map Grid.ofRows
private theorem box27686_20_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1110_run0 0 0 1 7 (-41586460235850) true = box27686_20_gram1110_right := by decide +kernel

private def box27686_20_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1110_left.bind (run row27686Orientation.signs 32 0x64a06490a6809680a48064809840861086b960a996b861b8b19761a59174819397839183867381738073a6539843b79276929672635287a152a1b7815371527197318731403184a092a021a03270a940b197a675917484938193a98397838173a073807397539543914390436372a072607287a175a1b7819571a4715471a371637153714371a271327187317031))).map Grid.toRows)
private def box27686_20_gram1111_run0 : Option (Grid 12) := box27686_20_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1111_run0_eq : (box27686_20_gram1110_left.bind (run row27686Orientation.signs 32 0x64a06490a6809680a48064809840861086b960a996b861b8b19761a59174819397839183867381738073a6539843b79276929672635287a152a1b7815371527197318731403184a092a021a03270a940b197a675917484938193a98397838173a073807397539543914390436372a072607287a175a1b7819571a4715471a371637153714371a271327187317031)) = box27686_20_gram1111_run0 := by decide +kernel

private def box27686_20_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1111_run0.bind (run row27686Orientation.signs 32 0x64a06490a6809680a48064809840861086b960a996b861b8b19761a59174819397839183867381738073a6539843b79276929672635287a152a1b7815371527197318731403184a092a021a03270))).map Grid.toRows)
private def box27686_20_gram1111_run32 : Option (Grid 12) := box27686_20_gram1111_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1111_run32_eq : (box27686_20_gram1111_run0.bind (run row27686Orientation.signs 32 0x64a06490a6809680a48064809840861086b960a996b861b8b19761a59174819397839183867381738073a6539843b79276929672635287a152a1b7815371527197318731403184a092a021a03270)) = box27686_20_gram1111_run32 := by decide +kernel

private def box27686_20_gram1111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1111_run32.bind (run row27686Orientation.signs 7 0x64a06490a6809680a48064809840))).map Grid.toRows)
private def box27686_20_gram1111_run64 : Option (Grid 12) := box27686_20_gram1111_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1111_run64_eq : (box27686_20_gram1111_run32.bind (run row27686Orientation.signs 7 0x64a06490a6809680a48064809840)) = box27686_20_gram1111_run64 := by decide +kernel

private theorem box27686_20_gram1111_run : box27686_20_gram1110_left.bind (run row27686Orientation.signs 71 0x64a06490a6809680a48064809840861086b960a996b861b8b19761a59174819397839183867381738073a6539843b79276929672635287a152a1b7815371527197318731403184a092a021a03270a940b197a675917484938193a98397838173a073807397539543914390436372a072607287a175a1b7819571a4715471a371637153714371a271327187317031) = box27686_20_gram1111_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x64a06490a6809680a48064809840861086b960a996b861b8b19761a59174819397839183867381738073a6539843b79276929672635287a152a1b7815371527197318731403184a092a021a03270a940b197a675917484938193a98397838173a073807397539543914390436372a072607287a175a1b7819571a4715471a371637153714371a271327187317031 box27686_20_gram1111_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x64a06490a6809680a48064809840861086b960a996b861b8b19761a59174819397839183867381738073a6539843b79276929672635287a152a1b7815371527197318731403184a092a021a03270 box27686_20_gram1111_run32_eq (box27686_20_gram1111_run64_eq))

def box27686_20_gram1111 : Tree 12 := .close 71 0x64a06490a6809680a48064809840861086b960a996b861b8b19761a59174819397839183867381738073a6539843b79276929672635287a152a1b7815371527197318731403184a092a021a03270a940b197a675917484938193a98397838173a073807397539543914390436372a072607287a175a1b7819571a4715471a371637153714371a271327187317031
private theorem box27686_20_gram1111_checked : box27686_20_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1110_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1111_run (by decide +kernel)

private def box27686_20_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1110_right.bind (run row27686Orientation.signs 32 0x764176216490968064809840864086b960a996b861758073645398439043769296726472615287a15471527142719731403184a092a042a021a0a940864043a7a67584938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_20_gram1112_run0 : Option (Grid 12) := box27686_20_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1112_run0_eq : (box27686_20_gram1110_right.bind (run row27686Orientation.signs 32 0x764176216490968064809840864086b960a996b861758073645398439043769296726472615287a15471527142719731403184a092a042a021a0a940864043a7a67584938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031)) = box27686_20_gram1112_run0 := by decide +kernel

private def box27686_20_gram1112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1112_run0.bind (run row27686Orientation.signs 21 0x764176216490968064809840864086b960a996b861758073645398439043769296726472615287a15471))).map Grid.toRows)
private def box27686_20_gram1112_run32 : Option (Grid 12) := box27686_20_gram1112_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1112_run32_eq : (box27686_20_gram1112_run0.bind (run row27686Orientation.signs 21 0x764176216490968064809840864086b960a996b861758073645398439043769296726472615287a15471)) = box27686_20_gram1112_run32 := by decide +kernel

private theorem box27686_20_gram1112_run : box27686_20_gram1110_right.bind (run row27686Orientation.signs 53 0x764176216490968064809840864086b960a996b861758073645398439043769296726472615287a15471527142719731403184a092a042a021a0a940864043a7a67584938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031) = box27686_20_gram1112_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x764176216490968064809840864086b960a996b861758073645398439043769296726472615287a15471527142719731403184a092a042a021a0a940864043a7a67584938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031 box27686_20_gram1112_run0_eq (box27686_20_gram1112_run32_eq)

def box27686_20_gram1112 : Tree 12 := .close 53 0x764176216490968064809840864086b960a996b861758073645398439043769296726472615287a15471527142719731403184a092a042a021a0a940864043a7a67584938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031
private theorem box27686_20_gram1112_checked : box27686_20_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1110_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1112_run (by decide +kernel)

def box27686_20_gram1110 : Tree 12 := .split 31 0xb793b1939783b18321a0b398a27121a0984081737653914364726372a271403184a042a08490327043a72173a073807376536372a072a371537143717031 1 7 (-41586460235850) box27686_20_gram1111 box27686_20_gram1112
private theorem box27686_20_gram1110_checked : box27686_20_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1106_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1110_run box27686_20_gram1110_left_eq box27686_20_gram1110_right_eq box27686_20_gram1111_checked box27686_20_gram1112_checked

def box27686_20_gram1106 : Tree 12 := .split 6 0x403143a787a175a184a1a471 3 7 (106687073177002) box27686_20_gram1107 box27686_20_gram1110
private theorem box27686_20_gram1106_checked : box27686_20_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1105_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1106_run box27686_20_gram1106_left_eq box27686_20_gram1106_right_eq box27686_20_gram1107_checked box27686_20_gram1110_checked

private def box27686_20_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1105_right.bind (run row27686Orientation.signs 5 0x43a787a175a154a1a471))).map Grid.toRows)
private def box27686_20_gram1113_run0 : Option (Grid 12) := box27686_20_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1113_run0_eq : (box27686_20_gram1105_right.bind (run row27686Orientation.signs 5 0x43a787a175a154a1a471)) = box27686_20_gram1113_run0 := by decide +kernel

private theorem box27686_20_gram1113_run : box27686_20_gram1105_right.bind (run row27686Orientation.signs 5 0x43a787a175a154a1a471) = box27686_20_gram1113_run0 :=
  box27686_20_gram1113_run0_eq

private def box27686_20_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1113_run0 0 0 3 7 (106687073177002) false).map Grid.toRows)
private def box27686_20_gram1113_left : Option (Grid 12) := box27686_20_gram1113_leftRows.map Grid.ofRows
private theorem box27686_20_gram1113_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1113_run0 0 0 3 7 (106687073177002) false = box27686_20_gram1113_left := by decide +kernel

private def box27686_20_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1113_run0 0 0 3 7 (106687073177002) true).map Grid.toRows)
private def box27686_20_gram1113_right : Option (Grid 12) := box27686_20_gram1113_rightRows.map Grid.ofRows
private theorem box27686_20_gram1113_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1113_run0 0 0 3 7 (106687073177002) true = box27686_20_gram1113_right := by decide +kernel

private def box27686_20_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1113_left.bind (run row27686Orientation.signs 21 0x984076536472637284a021304031327043a732a787a38493a073807376536372a072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1114_run0 : Option (Grid 12) := box27686_20_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1114_run0_eq : (box27686_20_gram1113_left.bind (run row27686Orientation.signs 21 0x984076536472637284a021304031327043a732a787a38493a073807376536372a072a371537143717031)) = box27686_20_gram1114_run0 := by decide +kernel

private theorem box27686_20_gram1114_run : box27686_20_gram1113_left.bind (run row27686Orientation.signs 21 0x984076536472637284a021304031327043a732a787a38493a073807376536372a072a371537143717031) = box27686_20_gram1114_run0 :=
  box27686_20_gram1114_run0_eq

private def box27686_20_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1114_run0 0 0 1 7 (-41586460235850) false).map Grid.toRows)
private def box27686_20_gram1114_left : Option (Grid 12) := box27686_20_gram1114_leftRows.map Grid.ofRows
private theorem box27686_20_gram1114_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1114_run0 0 0 1 7 (-41586460235850) false = box27686_20_gram1114_left := by decide +kernel

private def box27686_20_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1114_run0 0 0 1 7 (-41586460235850) true).map Grid.toRows)
private def box27686_20_gram1114_right : Option (Grid 12) := box27686_20_gram1114_rightRows.map Grid.ofRows
private theorem box27686_20_gram1114_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1114_run0 0 0 1 7 (-41586460235850) true = box27686_20_gram1114_right := by decide +kernel

private def box27686_20_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1114_left.bind (run row27686Orientation.signs 32 0x84626471427176216480213086b996b8849386738273807398437692967264726352615287a14271974184a092a042a021a03270a94043a742a732a78193a9835273a0738073914390436372a072607275a1a471a371637153714371a2717031))).map Grid.toRows)
private def box27686_20_gram1115_run0 : Option (Grid 12) := box27686_20_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1115_run0_eq : (box27686_20_gram1114_left.bind (run row27686Orientation.signs 32 0x84626471427176216480213086b996b8849386738273807398437692967264726352615287a14271974184a092a042a021a03270a94043a742a732a78193a9835273a0738073914390436372a072607275a1a471a371637153714371a2717031)) = box27686_20_gram1115_run0 := by decide +kernel

private def box27686_20_gram1115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1115_run0.bind (run row27686Orientation.signs 16 0x84626471427176216480213086b996b884938673827380739843769296726472))).map Grid.toRows)
private def box27686_20_gram1115_run32 : Option (Grid 12) := box27686_20_gram1115_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1115_run32_eq : (box27686_20_gram1115_run0.bind (run row27686Orientation.signs 16 0x84626471427176216480213086b996b884938673827380739843769296726472)) = box27686_20_gram1115_run32 := by decide +kernel

private theorem box27686_20_gram1115_run : box27686_20_gram1114_left.bind (run row27686Orientation.signs 48 0x84626471427176216480213086b996b8849386738273807398437692967264726352615287a14271974184a092a042a021a03270a94043a742a732a78193a9835273a0738073914390436372a072607275a1a471a371637153714371a2717031) = box27686_20_gram1115_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x84626471427176216480213086b996b8849386738273807398437692967264726352615287a14271974184a092a042a021a03270a94043a742a732a78193a9835273a0738073914390436372a072607275a1a471a371637153714371a2717031 box27686_20_gram1115_run0_eq (box27686_20_gram1115_run32_eq)

def box27686_20_gram1115 : Tree 12 := .close 48 0x84626471427176216480213086b996b8849386738273807398437692967264726352615287a14271974184a092a042a021a03270a94043a742a732a78193a9835273a0738073914390436372a072607275a1a471a371637153714371a2717031
private theorem box27686_20_gram1115_checked : box27686_20_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1114_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1115_run (by decide +kernel)

private def box27686_20_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1114_right.bind (run row27686Orientation.signs 32 0x218686756175762182a0213086b996b821a761a58573a2738073a65398439672635252a18571973184a092a03270a9408640213043a732a721a787a384938193a9835273a0738073645391436372a072607275a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_20_gram1116_run0 : Option (Grid 12) := box27686_20_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1116_run0_eq : (box27686_20_gram1114_right.bind (run row27686Orientation.signs 32 0x218686756175762182a0213086b996b821a761a58573a2738073a65398439672635252a18571973184a092a03270a9408640213043a732a721a787a384938193a9835273a0738073645391436372a072607275a1a4715471a371637153714371a2717031)) = box27686_20_gram1116_run0 := by decide +kernel

private def box27686_20_gram1116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1116_run0.bind (run row27686Orientation.signs 18 0x218686756175762182a0213086b996b821a761a58573a2738073a65398439672635252a1))).map Grid.toRows)
private def box27686_20_gram1116_run32 : Option (Grid 12) := box27686_20_gram1116_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1116_run32_eq : (box27686_20_gram1116_run0.bind (run row27686Orientation.signs 18 0x218686756175762182a0213086b996b821a761a58573a2738073a65398439672635252a1)) = box27686_20_gram1116_run32 := by decide +kernel

private theorem box27686_20_gram1116_run : box27686_20_gram1114_right.bind (run row27686Orientation.signs 50 0x218686756175762182a0213086b996b821a761a58573a2738073a65398439672635252a18571973184a092a03270a9408640213043a732a721a787a384938193a9835273a0738073645391436372a072607275a1a4715471a371637153714371a2717031) = box27686_20_gram1116_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x218686756175762182a0213086b996b821a761a58573a2738073a65398439672635252a18571973184a092a03270a9408640213043a732a721a787a384938193a9835273a0738073645391436372a072607275a1a4715471a371637153714371a2717031 box27686_20_gram1116_run0_eq (box27686_20_gram1116_run32_eq)

def box27686_20_gram1116 : Tree 12 := .close 50 0x218686756175762182a0213086b996b821a761a58573a2738073a65398439672635252a18571973184a092a03270a9408640213043a732a721a787a384938193a9835273a0738073645391436372a072607275a1a4715471a371637153714371a2717031
private theorem box27686_20_gram1116_checked : box27686_20_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1114_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1116_run (by decide +kernel)

def box27686_20_gram1114 : Tree 12 := .split 21 0x984076536472637284a021304031327043a732a787a38493a073807376536372a072a371537143717031 1 7 (-41586460235850) box27686_20_gram1115 box27686_20_gram1116
private theorem box27686_20_gram1114_checked : box27686_20_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1113_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1114_run box27686_20_gram1114_left_eq box27686_20_gram1114_right_eq box27686_20_gram1115_checked box27686_20_gram1116_checked

private def box27686_20_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1113_right.bind (run row27686Orientation.signs 32 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a02130632052734031327043a732a7a07380739143a0726072a371537197317031))).map Grid.toRows)
private def box27686_20_gram1117_run0 : Option (Grid 12) := box27686_20_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1117_run0_eq : (box27686_20_gram1113_right.bind (run row27686Orientation.signs 32 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a02130632052734031327043a732a7a07380739143a0726072a371537197317031)) = box27686_20_gram1117_run0 := by decide +kernel

private def box27686_20_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1117_run0.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_20_gram1117_run32 : Option (Grid 12) := box27686_20_gram1117_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1117_run32_eq : (box27686_20_gram1117_run0.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_20_gram1117_run32 := by decide +kernel

private theorem box27686_20_gram1117_run : box27686_20_gram1113_right.bind (run row27686Orientation.signs 34 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a02130632052734031327043a732a7a07380739143a0726072a371537197317031) = box27686_20_gram1117_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a02130632052734031327043a732a7a07380739143a0726072a371537197317031 box27686_20_gram1117_run0_eq (box27686_20_gram1117_run32_eq)

def box27686_20_gram1117 : Tree 12 := .close 34 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a02130632052734031327043a732a7a07380739143a0726072a371537197317031
private theorem box27686_20_gram1117_checked : box27686_20_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1113_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1117_run (by decide +kernel)

def box27686_20_gram1113 : Tree 12 := .split 5 0x43a787a175a154a1a471 3 7 (106687073177002) box27686_20_gram1114 box27686_20_gram1117
private theorem box27686_20_gram1113_checked : box27686_20_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1105_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1113_run box27686_20_gram1113_left_eq box27686_20_gram1113_right_eq box27686_20_gram1114_checked box27686_20_gram1117_checked

def box27686_20_gram1105 : Tree 12 := .split 3 0x87a3a273a371 1 10 (104582511931712) box27686_20_gram1106 box27686_20_gram1113
theorem box27686_20_gram1105_checked : box27686_20_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1104_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1105_run box27686_20_gram1105_left_eq box27686_20_gram1105_right_eq box27686_20_gram1106_checked box27686_20_gram1113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
