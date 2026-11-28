module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram974_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031))).map Grid.toRows)
private def box27686_11_gram980_run0 : Option (Grid 12) := box27686_11_gram980_run0Rows.map Grid.ofRows
private theorem box27686_11_gram980_run0_eq : (box27686_11_gram974_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031)) = box27686_11_gram980_run0 := by decide +kernel

private theorem box27686_11_gram980_run : box27686_11_gram974_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031) = box27686_11_gram980_run0 :=
  box27686_11_gram980_run0_eq

private def box27686_11_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram980_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram980_left : Option (Grid 12) := box27686_11_gram980_leftRows.map Grid.ofRows
private theorem box27686_11_gram980_left_eq : splitChild? row27686Orientation.signs box27686_11_gram980_run0 0 0 1 10 (136074157382387) false = box27686_11_gram980_left := by decide +kernel

private def box27686_11_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram980_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram980_right : Option (Grid 12) := box27686_11_gram980_rightRows.map Grid.ofRows
private theorem box27686_11_gram980_right_eq : splitChild? row27686Orientation.signs box27686_11_gram980_run0 0 0 1 10 (136074157382387) true = box27686_11_gram980_right := by decide +kernel

private def box27686_11_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram980_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_11_gram981_run0 : Option (Grid 12) := box27686_11_gram981_run0Rows.map Grid.ofRows
private theorem box27686_11_gram981_run0_eq : (box27686_11_gram980_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_11_gram981_run0 := by decide +kernel

private theorem box27686_11_gram981_run : box27686_11_gram980_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_11_gram981_run0 :=
  box27686_11_gram981_run0_eq

private def box27686_11_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram981_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram981_left : Option (Grid 12) := box27686_11_gram981_leftRows.map Grid.ofRows
private theorem box27686_11_gram981_left_eq : splitChild? row27686Orientation.signs box27686_11_gram981_run0 0 0 3 7 (73918615040905) false = box27686_11_gram981_left := by decide +kernel

private def box27686_11_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram981_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram981_right : Option (Grid 12) := box27686_11_gram981_rightRows.map Grid.ofRows
private theorem box27686_11_gram981_right_eq : splitChild? row27686Orientation.signs box27686_11_gram981_run0 0 0 3 7 (73918615040905) true = box27686_11_gram981_right := by decide +kernel

private def box27686_11_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram981_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_11_gram982_run0 : Option (Grid 12) := box27686_11_gram982_run0Rows.map Grid.ofRows
private theorem box27686_11_gram982_run0_eq : (box27686_11_gram981_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_11_gram982_run0 := by decide +kernel

private theorem box27686_11_gram982_run : box27686_11_gram981_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_11_gram982_run0 :=
  box27686_11_gram982_run0_eq

private def box27686_11_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram982_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram982_left : Option (Grid 12) := box27686_11_gram982_leftRows.map Grid.ofRows
private theorem box27686_11_gram982_left_eq : splitChild? row27686Orientation.signs box27686_11_gram982_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram982_left := by decide +kernel

private def box27686_11_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram982_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram982_right : Option (Grid 12) := box27686_11_gram982_rightRows.map Grid.ofRows
private theorem box27686_11_gram982_right_eq : splitChild? row27686Orientation.signs box27686_11_gram982_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram982_right := by decide +kernel

private def box27686_11_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram982_left.bind (run row27686Orientation.signs 32 0xa983a341a490a94043a890a8a39884a787a4a08498a387a38493a98380738741a34198a084a0a490a940a08487a38493a98380739871a341403184a0974084a787a380a3a073975395439143a4715471a37143717031))).map Grid.toRows)
private def box27686_11_gram983_run0 : Option (Grid 12) := box27686_11_gram983_run0Rows.map Grid.ofRows
private theorem box27686_11_gram983_run0_eq : (box27686_11_gram982_left.bind (run row27686Orientation.signs 32 0xa983a341a490a94043a890a8a39884a787a4a08498a387a38493a98380738741a34198a084a0a490a940a08487a38493a98380739871a341403184a0974084a787a380a3a073975395439143a4715471a37143717031)) = box27686_11_gram983_run0 := by decide +kernel

private def box27686_11_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram983_run0.bind (run row27686Orientation.signs 11 0xa983a341a490a94043a890a8a39884a787a4a08498a3))).map Grid.toRows)
private def box27686_11_gram983_run32 : Option (Grid 12) := box27686_11_gram983_run32Rows.map Grid.ofRows
private theorem box27686_11_gram983_run32_eq : (box27686_11_gram983_run0.bind (run row27686Orientation.signs 11 0xa983a341a490a94043a890a8a39884a787a4a08498a3)) = box27686_11_gram983_run32 := by decide +kernel

private theorem box27686_11_gram983_run : box27686_11_gram982_left.bind (run row27686Orientation.signs 43 0xa983a341a490a94043a890a8a39884a787a4a08498a387a38493a98380738741a34198a084a0a490a940a08487a38493a98380739871a341403184a0974084a787a380a3a073975395439143a4715471a37143717031) = box27686_11_gram983_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa983a341a490a94043a890a8a39884a787a4a08498a387a38493a98380738741a34198a084a0a490a940a08487a38493a98380739871a341403184a0974084a787a380a3a073975395439143a4715471a37143717031 box27686_11_gram983_run0_eq (box27686_11_gram983_run32_eq)

def box27686_11_gram983 : Tree 12 := .close 43 0xa983a341a490a94043a890a8a39884a787a4a08498a387a38493a98380738741a34198a084a0a490a940a08487a38493a98380739871a341403184a0974084a787a380a3a073975395439143a4715471a37143717031
private theorem box27686_11_gram983_checked : box27686_11_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram982_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram983_run (by decide +kernel)

private def box27686_11_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram982_right.bind (run row27686Orientation.signs 32 0x409884a7a4879873807387a180918741849098409174819397839173807387a197319031984084a79174819397839873807387a1874184938193987398a084a0a9409740914087a3a0738073a341403184a787a3975395439143a4715471a37143717031))).map Grid.toRows)
private def box27686_11_gram984_run0 : Option (Grid 12) := box27686_11_gram984_run0Rows.map Grid.ofRows
private theorem box27686_11_gram984_run0_eq : (box27686_11_gram982_right.bind (run row27686Orientation.signs 32 0x409884a7a4879873807387a180918741849098409174819397839173807387a197319031984084a79174819397839873807387a1874184938193987398a084a0a9409740914087a3a0738073a341403184a787a3975395439143a4715471a37143717031)) = box27686_11_gram984_run0 := by decide +kernel

private def box27686_11_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram984_run0.bind (run row27686Orientation.signs 18 0x409884a7a4879873807387a180918741849098409174819397839173807387a197319031))).map Grid.toRows)
private def box27686_11_gram984_run32 : Option (Grid 12) := box27686_11_gram984_run32Rows.map Grid.ofRows
private theorem box27686_11_gram984_run32_eq : (box27686_11_gram984_run0.bind (run row27686Orientation.signs 18 0x409884a7a4879873807387a180918741849098409174819397839173807387a197319031)) = box27686_11_gram984_run32 := by decide +kernel

private theorem box27686_11_gram984_run : box27686_11_gram982_right.bind (run row27686Orientation.signs 50 0x409884a7a4879873807387a180918741849098409174819397839173807387a197319031984084a79174819397839873807387a1874184938193987398a084a0a9409740914087a3a0738073a341403184a787a3975395439143a4715471a37143717031) = box27686_11_gram984_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409884a7a4879873807387a180918741849098409174819397839173807387a197319031984084a79174819397839873807387a1874184938193987398a084a0a9409740914087a3a0738073a341403184a787a3975395439143a4715471a37143717031 box27686_11_gram984_run0_eq (box27686_11_gram984_run32_eq)

def box27686_11_gram984 : Tree 12 := .close 50 0x409884a7a4879873807387a180918741849098409174819397839173807387a197319031984084a79174819397839873807387a1874184938193987398a084a0a9409740914087a3a0738073a341403184a787a3975395439143a4715471a37143717031
private theorem box27686_11_gram984_checked : box27686_11_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram982_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram984_run (by decide +kernel)

def box27686_11_gram982 : Tree 12 := .split 2 0x40314371 1 7 (-77798873050952) box27686_11_gram983 box27686_11_gram984
private theorem box27686_11_gram982_checked : box27686_11_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram981_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram982_run box27686_11_gram982_left_eq box27686_11_gram982_right_eq box27686_11_gram983_checked box27686_11_gram984_checked

private theorem box27686_11_gram985_run : box27686_11_gram981_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram981_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram981_right

private def box27686_11_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram981_right 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram985_left : Option (Grid 12) := box27686_11_gram985_leftRows.map Grid.ofRows
private theorem box27686_11_gram985_left_eq : splitChild? row27686Orientation.signs box27686_11_gram981_right 0 0 1 7 (-77798873050952) false = box27686_11_gram985_left := by decide +kernel

private def box27686_11_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram981_right 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram985_right : Option (Grid 12) := box27686_11_gram985_rightRows.map Grid.ofRows
private theorem box27686_11_gram985_right_eq : splitChild? row27686Orientation.signs box27686_11_gram981_right 0 0 1 7 (-77798873050952) true = box27686_11_gram985_right := by decide +kernel

private def box27686_11_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram985_left.bind (run row27686Orientation.signs 26 0x90a8807387a187a0a940a084849381938073403198a084a0a940984084a787a38493a983a07380739143a471a371437187317031))).map Grid.toRows)
private def box27686_11_gram986_run0 : Option (Grid 12) := box27686_11_gram986_run0Rows.map Grid.ofRows
private theorem box27686_11_gram986_run0_eq : (box27686_11_gram985_left.bind (run row27686Orientation.signs 26 0x90a8807387a187a0a940a084849381938073403198a084a0a940984084a787a38493a983a07380739143a471a371437187317031)) = box27686_11_gram986_run0 := by decide +kernel

private theorem box27686_11_gram986_run : box27686_11_gram985_left.bind (run row27686Orientation.signs 26 0x90a8807387a187a0a940a084849381938073403198a084a0a940984084a787a38493a983a07380739143a471a371437187317031) = box27686_11_gram986_run0 :=
  box27686_11_gram986_run0_eq

def box27686_11_gram986 : Tree 12 := .close 26 0x90a8807387a187a0a940a084849381938073403198a084a0a940984084a787a38493a983a07380739143a471a371437187317031
private theorem box27686_11_gram986_checked : box27686_11_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram985_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram986_run (by decide +kernel)

private def box27686_11_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram985_right.bind (run row27686Orientation.signs 30 0x8174817387a184908193917390319180984084a791749783807387a187418493819398a084a0a9408073403184a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_11_gram987_run0 : Option (Grid 12) := box27686_11_gram987_run0Rows.map Grid.ofRows
private theorem box27686_11_gram987_run0_eq : (box27686_11_gram985_right.bind (run row27686Orientation.signs 30 0x8174817387a184908193917390319180984084a791749783807387a187418493819398a084a0a9408073403184a787a3a0739143a471a37143717031)) = box27686_11_gram987_run0 := by decide +kernel

private theorem box27686_11_gram987_run : box27686_11_gram985_right.bind (run row27686Orientation.signs 30 0x8174817387a184908193917390319180984084a791749783807387a187418493819398a084a0a9408073403184a787a3a0739143a471a37143717031) = box27686_11_gram987_run0 :=
  box27686_11_gram987_run0_eq

def box27686_11_gram987 : Tree 12 := .close 30 0x8174817387a184908193917390319180984084a791749783807387a187418493819398a084a0a9408073403184a787a3a0739143a471a37143717031
private theorem box27686_11_gram987_checked : box27686_11_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram985_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram987_run (by decide +kernel)

def box27686_11_gram985 : Tree 12 := .split 0 0x0 1 7 (-77798873050952) box27686_11_gram986 box27686_11_gram987
private theorem box27686_11_gram985_checked : box27686_11_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram981_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram985_run box27686_11_gram985_left_eq box27686_11_gram985_right_eq box27686_11_gram986_checked box27686_11_gram987_checked

def box27686_11_gram981 : Tree 12 := .split 3 0xa051507375a1 3 7 (73918615040905) box27686_11_gram982 box27686_11_gram985
private theorem box27686_11_gram981_checked : box27686_11_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram980_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram981_run box27686_11_gram981_left_eq box27686_11_gram981_right_eq box27686_11_gram982_checked box27686_11_gram985_checked

private def box27686_11_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram980_right.bind (run row27686Orientation.signs 4 0x9230507361a575a1))).map Grid.toRows)
private def box27686_11_gram988_run0 : Option (Grid 12) := box27686_11_gram988_run0Rows.map Grid.ofRows
private theorem box27686_11_gram988_run0_eq : (box27686_11_gram980_right.bind (run row27686Orientation.signs 4 0x9230507361a575a1)) = box27686_11_gram988_run0 := by decide +kernel

private theorem box27686_11_gram988_run : box27686_11_gram980_right.bind (run row27686Orientation.signs 4 0x9230507361a575a1) = box27686_11_gram988_run0 :=
  box27686_11_gram988_run0_eq

private def box27686_11_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram988_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram988_left : Option (Grid 12) := box27686_11_gram988_leftRows.map Grid.ofRows
private theorem box27686_11_gram988_left_eq : splitChild? row27686Orientation.signs box27686_11_gram988_run0 0 0 3 7 (73918615040905) false = box27686_11_gram988_left := by decide +kernel

private def box27686_11_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram988_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram988_right : Option (Grid 12) := box27686_11_gram988_rightRows.map Grid.ofRows
private theorem box27686_11_gram988_right_eq : splitChild? row27686Orientation.signs box27686_11_gram988_run0 0 0 3 7 (73918615040905) true = box27686_11_gram988_right := by decide +kernel

private def box27686_11_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram988_left.bind (run row27686Orientation.signs 2 0xa0519753))).map Grid.toRows)
private def box27686_11_gram989_run0 : Option (Grid 12) := box27686_11_gram989_run0Rows.map Grid.ofRows
private theorem box27686_11_gram989_run0_eq : (box27686_11_gram988_left.bind (run row27686Orientation.signs 2 0xa0519753)) = box27686_11_gram989_run0 := by decide +kernel

private theorem box27686_11_gram989_run : box27686_11_gram988_left.bind (run row27686Orientation.signs 2 0xa0519753) = box27686_11_gram989_run0 :=
  box27686_11_gram989_run0_eq

private def box27686_11_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram989_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram989_left : Option (Grid 12) := box27686_11_gram989_leftRows.map Grid.ofRows
private theorem box27686_11_gram989_left_eq : splitChild? row27686Orientation.signs box27686_11_gram989_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram989_left := by decide +kernel

private def box27686_11_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram989_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram989_right : Option (Grid 12) := box27686_11_gram989_rightRows.map Grid.ofRows
private theorem box27686_11_gram989_right_eq : splitChild? row27686Orientation.signs box27686_11_gram989_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram989_right := by decide +kernel

private def box27686_11_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram989_left.bind (run row27686Orientation.signs 26 0x8793849398408493807350313270a9409840974084a787a3a073807353717051a3415031403175a1a47163715371437175317031))).map Grid.toRows)
private def box27686_11_gram990_run0 : Option (Grid 12) := box27686_11_gram990_run0Rows.map Grid.ofRows
private theorem box27686_11_gram990_run0_eq : (box27686_11_gram989_left.bind (run row27686Orientation.signs 26 0x8793849398408493807350313270a9409840974084a787a3a073807353717051a3415031403175a1a47163715371437175317031)) = box27686_11_gram990_run0 := by decide +kernel

private theorem box27686_11_gram990_run : box27686_11_gram989_left.bind (run row27686Orientation.signs 26 0x8793849398408493807350313270a9409840974084a787a3a073807353717051a3415031403175a1a47163715371437175317031) = box27686_11_gram990_run0 :=
  box27686_11_gram990_run0_eq

private def box27686_11_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram990_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram990_left : Option (Grid 12) := box27686_11_gram990_leftRows.map Grid.ofRows
private theorem box27686_11_gram990_left_eq : splitChild? row27686Orientation.signs box27686_11_gram990_run0 0 0 1 10 (147729214248674) false = box27686_11_gram990_left := by decide +kernel

private def box27686_11_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram990_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram990_right : Option (Grid 12) := box27686_11_gram990_rightRows.map Grid.ofRows
private theorem box27686_11_gram990_right_eq : splitChild? row27686Orientation.signs box27686_11_gram990_run0 0 0 1 10 (147729214248674) true = box27686_11_gram990_right := by decide +kernel

private def box27686_11_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram990_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a94087a390a3a983a471a051a341))).map Grid.toRows)
private def box27686_11_gram991_run0 : Option (Grid 12) := box27686_11_gram991_run0Rows.map Grid.ofRows
private theorem box27686_11_gram991_run0_eq : (box27686_11_gram990_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a94087a390a3a983a471a051a341)) = box27686_11_gram991_run0 := by decide +kernel

private theorem box27686_11_gram991_run : box27686_11_gram990_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a94087a390a3a983a471a051a341) = box27686_11_gram991_run0 :=
  box27686_11_gram991_run0_eq

def box27686_11_gram991 : Tree 12 := .close 12 0x93a898a3a9839873a341a94087a390a3a983a471a051a341
private theorem box27686_11_gram991_checked : box27686_11_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram990_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram991_run (by decide +kernel)

private def box27686_11_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram990_right.bind (run row27686Orientation.signs 32 0xa283a273a3828261a34182a032a086b996b843a796a561a58193a9839873a27321738073a65391436352a451a3415431a621862182a032a097409540914043a782a732a761a587a390a380a387938193a983a27352732173a0739143637254715371a4517051a34154314031a62132a021a0a9409840974084a743a732a761a5a67587a390a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_11_gram992_run0 : Option (Grid 12) := box27686_11_gram992_run0Rows.map Grid.ofRows
private theorem box27686_11_gram992_run0_eq : (box27686_11_gram990_right.bind (run row27686Orientation.signs 32 0xa283a273a3828261a34182a032a086b996b843a796a561a58193a9839873a27321738073a65391436352a451a3415431a621862182a032a097409540914043a782a732a761a587a390a380a387938193a983a27352732173a0739143637254715371a4517051a34154314031a62132a021a0a9409840974084a743a732a761a5a67587a390a3a983a273a07375a1a471a051a341)) = box27686_11_gram992_run0 := by decide +kernel

private def box27686_11_gram992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram992_run0.bind (run row27686Orientation.signs 32 0xa283a273a3828261a34182a032a086b996b843a796a561a58193a9839873a27321738073a65391436352a451a3415431a621862182a032a097409540914043a782a732a761a587a390a380a387938193a983a273))).map Grid.toRows)
private def box27686_11_gram992_run32 : Option (Grid 12) := box27686_11_gram992_run32Rows.map Grid.ofRows
private theorem box27686_11_gram992_run32_eq : (box27686_11_gram992_run0.bind (run row27686Orientation.signs 32 0xa283a273a3828261a34182a032a086b996b843a796a561a58193a9839873a27321738073a65391436352a451a3415431a621862182a032a097409540914043a782a732a761a587a390a380a387938193a983a273)) = box27686_11_gram992_run32 := by decide +kernel

private def box27686_11_gram992_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram992_run32.bind (run row27686Orientation.signs 10 0xa283a273a3828261a34182a032a086b996b843a7))).map Grid.toRows)
private def box27686_11_gram992_run64 : Option (Grid 12) := box27686_11_gram992_run64Rows.map Grid.ofRows
private theorem box27686_11_gram992_run64_eq : (box27686_11_gram992_run32.bind (run row27686Orientation.signs 10 0xa283a273a3828261a34182a032a086b996b843a7)) = box27686_11_gram992_run64 := by decide +kernel

private theorem box27686_11_gram992_run : box27686_11_gram990_right.bind (run row27686Orientation.signs 74 0xa283a273a3828261a34182a032a086b996b843a796a561a58193a9839873a27321738073a65391436352a451a3415431a621862182a032a097409540914043a782a732a761a587a390a380a387938193a983a27352732173a0739143637254715371a4517051a34154314031a62132a021a0a9409840974084a743a732a761a5a67587a390a3a983a273a07375a1a471a051a341) = box27686_11_gram992_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xa283a273a3828261a34182a032a086b996b843a796a561a58193a9839873a27321738073a65391436352a451a3415431a621862182a032a097409540914043a782a732a761a587a390a380a387938193a983a27352732173a0739143637254715371a4517051a34154314031a62132a021a0a9409840974084a743a732a761a5a67587a390a3a983a273a07375a1a471a051a341 box27686_11_gram992_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xa283a273a3828261a34182a032a086b996b843a796a561a58193a9839873a27321738073a65391436352a451a3415431a621862182a032a097409540914043a782a732a761a587a390a380a387938193a983a273 box27686_11_gram992_run32_eq (box27686_11_gram992_run64_eq))

def box27686_11_gram992 : Tree 12 := .close 74 0xa283a273a3828261a34182a032a086b996b843a796a561a58193a9839873a27321738073a65391436352a451a3415431a621862182a032a097409540914043a782a732a761a587a390a380a387938193a983a27352732173a0739143637254715371a4517051a34154314031a62132a021a0a9409840974084a743a732a761a5a67587a390a3a983a273a07375a1a471a051a341
private theorem box27686_11_gram992_checked : box27686_11_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram990_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram992_run (by decide +kernel)

def box27686_11_gram990 : Tree 12 := .split 26 0x8793849398408493807350313270a9409840974084a787a3a073807353717051a3415031403175a1a47163715371437175317031 1 10 (147729214248674) box27686_11_gram991 box27686_11_gram992
private theorem box27686_11_gram990_checked : box27686_11_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram989_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram990_run box27686_11_gram990_left_eq box27686_11_gram990_right_eq box27686_11_gram991_checked box27686_11_gram992_checked

private def box27686_11_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram989_right.bind (run row27686Orientation.signs 9 0x2173a07340313270a471a371637143717031))).map Grid.toRows)
private def box27686_11_gram993_run0 : Option (Grid 12) := box27686_11_gram993_run0Rows.map Grid.ofRows
private theorem box27686_11_gram993_run0_eq : (box27686_11_gram989_right.bind (run row27686Orientation.signs 9 0x2173a07340313270a471a371637143717031)) = box27686_11_gram993_run0 := by decide +kernel

private theorem box27686_11_gram993_run : box27686_11_gram989_right.bind (run row27686Orientation.signs 9 0x2173a07340313270a471a371637143717031) = box27686_11_gram993_run0 :=
  box27686_11_gram993_run0_eq

private def box27686_11_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram993_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram993_left : Option (Grid 12) := box27686_11_gram993_leftRows.map Grid.ofRows
private theorem box27686_11_gram993_left_eq : splitChild? row27686Orientation.signs box27686_11_gram993_run0 0 0 1 10 (147729214248674) false = box27686_11_gram993_left := by decide +kernel

private def box27686_11_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram993_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram993_right : Option (Grid 12) := box27686_11_gram993_rightRows.map Grid.ofRows
private theorem box27686_11_gram993_right_eq : splitChild? row27686Orientation.signs box27686_11_gram993_run0 0 0 1 10 (147729214248674) true = box27686_11_gram993_right := by decide +kernel

private def box27686_11_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram993_left.bind (run row27686Orientation.signs 32 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9b39882a761a598a396a390a3a65396726352874198409740819397838273637284a021a0a940984087a392a390a384938073914376929672a051a3415031403184a092a0a94098409740914043a797a387a392a390a3a983a2735273807376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341))).map Grid.toRows)
private def box27686_11_gram994_run0 : Option (Grid 12) := box27686_11_gram994_run0Rows.map Grid.ofRows
private theorem box27686_11_gram994_run0_eq : (box27686_11_gram993_left.bind (run row27686Orientation.signs 32 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9b39882a761a598a396a390a3a65396726352874198409740819397838273637284a021a0a940984087a392a390a384938073914376929672a051a3415031403184a092a0a94098409740914043a797a387a392a390a3a983a2735273807376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341)) = box27686_11_gram994_run0 := by decide +kernel

private def box27686_11_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram994_run0.bind (run row27686Orientation.signs 32 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9b39882a761a598a396a390a3a65396726352874198409740819397838273637284a021a0a940984087a392a390a384938073914376929672a051a34150314031))).map Grid.toRows)
private def box27686_11_gram994_run32 : Option (Grid 12) := box27686_11_gram994_run32Rows.map Grid.ofRows
private theorem box27686_11_gram994_run32_eq : (box27686_11_gram994_run0.bind (run row27686Orientation.signs 32 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9b39882a761a598a396a390a3a65396726352874198409740819397838273637284a021a0a940984087a392a390a384938073914376929672a051a34150314031)) = box27686_11_gram994_run32 := by decide +kernel

private def box27686_11_gram994_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram994_run32.bind (run row27686Orientation.signs 18 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9))).map Grid.toRows)
private def box27686_11_gram994_run64 : Option (Grid 12) := box27686_11_gram994_run64Rows.map Grid.ofRows
private theorem box27686_11_gram994_run64_eq : (box27686_11_gram994_run32.bind (run row27686Orientation.signs 18 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9)) = box27686_11_gram994_run64 := by decide +kernel

private theorem box27686_11_gram994_run : box27686_11_gram993_left.bind (run row27686Orientation.signs 82 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9b39882a761a598a396a390a3a65396726352874198409740819397838273637284a021a0a940984087a392a390a384938073914376929672a051a3415031403184a092a0a94098409740914043a797a387a392a390a3a983a2735273807376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341) = box27686_11_gram994_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9b39882a761a598a396a390a3a65396726352874198409740819397838273637284a021a0a940984087a392a390a384938073914376929672a051a3415031403184a092a0a94098409740914043a797a387a392a390a3a983a2735273807376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341 box27686_11_gram994_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9b39882a761a598a396a390a3a65396726352874198409740819397838273637284a021a0a940984087a392a390a384938073914376929672a051a34150314031 box27686_11_gram994_run32_eq (box27686_11_gram994_run64_eq))

def box27686_11_gram994 : Tree 12 := .close 82 0x986396726372763276919140762086b963b960a996b861a598a396a3a6218621a94086b9b39882a761a598a396a390a3a65396726352874198409740819397838273637284a021a0a940984087a392a390a384938073914376929672a051a3415031403184a092a0a94098409740914043a797a387a392a390a3a983a2735273807376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341
private theorem box27686_11_gram994_checked : box27686_11_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram993_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram994_run (by decide +kernel)

private def box27686_11_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram993_right.bind (run row27686Orientation.signs 32 0x96b898b698738732967182619741862176219740914086b961a596758193827321739671957197414031a621762132a0984061a59143904376a2a62184a743a761a587a38493a27321738073a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341))).map Grid.toRows)
private def box27686_11_gram995_run0 : Option (Grid 12) := box27686_11_gram995_run0Rows.map Grid.ofRows
private theorem box27686_11_gram995_run0_eq : (box27686_11_gram993_right.bind (run row27686Orientation.signs 32 0x96b898b698738732967182619741862176219740914086b961a596758193827321739671957197414031a621762132a0984061a59143904376a2a62184a743a761a587a38493a27321738073a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341)) = box27686_11_gram995_run0 := by decide +kernel

private def box27686_11_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram995_run0.bind (run row27686Orientation.signs 24 0x96b898b698738732967182619741862176219740914086b961a596758193827321739671957197414031a621762132a0))).map Grid.toRows)
private def box27686_11_gram995_run32 : Option (Grid 12) := box27686_11_gram995_run32Rows.map Grid.ofRows
private theorem box27686_11_gram995_run32_eq : (box27686_11_gram995_run0.bind (run row27686Orientation.signs 24 0x96b898b698738732967182619741862176219740914086b961a596758193827321739671957197414031a621762132a0)) = box27686_11_gram995_run32 := by decide +kernel

private theorem box27686_11_gram995_run : box27686_11_gram993_right.bind (run row27686Orientation.signs 56 0x96b898b698738732967182619741862176219740914086b961a596758193827321739671957197414031a621762132a0984061a59143904376a2a62184a743a761a587a38493a27321738073a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341) = box27686_11_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x96b898b698738732967182619741862176219740914086b961a596758193827321739671957197414031a621762132a0984061a59143904376a2a62184a743a761a587a38493a27321738073a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341 box27686_11_gram995_run0_eq (box27686_11_gram995_run32_eq)

def box27686_11_gram995 : Tree 12 := .close 56 0x96b898b698738732967182619741862176219740914086b961a596758193827321739671957197414031a621762132a0984061a59143904376a2a62184a743a761a587a38493a27321738073a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341
private theorem box27686_11_gram995_checked : box27686_11_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram993_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram995_run (by decide +kernel)

def box27686_11_gram993 : Tree 12 := .split 9 0x2173a07340313270a471a371637143717031 1 10 (147729214248674) box27686_11_gram994 box27686_11_gram995
private theorem box27686_11_gram993_checked : box27686_11_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram989_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram993_run box27686_11_gram993_left_eq box27686_11_gram993_right_eq box27686_11_gram994_checked box27686_11_gram995_checked

def box27686_11_gram989 : Tree 12 := .split 2 0xa0519753 1 7 (-77798873050952) box27686_11_gram990 box27686_11_gram993
private theorem box27686_11_gram989_checked : box27686_11_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram988_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram989_run box27686_11_gram989_left_eq box27686_11_gram989_right_eq box27686_11_gram990_checked box27686_11_gram993_checked

private def box27686_11_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram988_right.bind (run row27686Orientation.signs 8 0x43a7a4515431a351a051975353714371))).map Grid.toRows)
private def box27686_11_gram996_run0 : Option (Grid 12) := box27686_11_gram996_run0Rows.map Grid.ofRows
private theorem box27686_11_gram996_run0_eq : (box27686_11_gram988_right.bind (run row27686Orientation.signs 8 0x43a7a4515431a351a051975353714371)) = box27686_11_gram996_run0 := by decide +kernel

private theorem box27686_11_gram996_run : box27686_11_gram988_right.bind (run row27686Orientation.signs 8 0x43a7a4515431a351a051975353714371) = box27686_11_gram996_run0 :=
  box27686_11_gram996_run0_eq

private def box27686_11_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram996_run0 0 0 1 7 (-77798873050952) false).map Grid.toRows)
private def box27686_11_gram996_left : Option (Grid 12) := box27686_11_gram996_leftRows.map Grid.ofRows
private theorem box27686_11_gram996_left_eq : splitChild? row27686Orientation.signs box27686_11_gram996_run0 0 0 1 7 (-77798873050952) false = box27686_11_gram996_left := by decide +kernel

private def box27686_11_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram996_run0 0 0 1 7 (-77798873050952) true).map Grid.toRows)
private def box27686_11_gram996_right : Option (Grid 12) := box27686_11_gram996_rightRows.map Grid.ofRows
private theorem box27686_11_gram996_right_eq : splitChild? row27686Orientation.signs box27686_11_gram996_run0 0 0 1 7 (-77798873050952) true = box27686_11_gram996_right := by decide +kernel

private def box27686_11_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram996_left.bind (run row27686Orientation.signs 32 0x734143a943a884a771a5a475a37587a387938493a98375a1547153714371a451a3517531543198a0a9409840974084a771a5a375a17587a3a073807375a1a471537143717051753170314031))).map Grid.toRows)
private def box27686_11_gram997_run0 : Option (Grid 12) := box27686_11_gram997_run0Rows.map Grid.ofRows
private theorem box27686_11_gram997_run0_eq : (box27686_11_gram996_left.bind (run row27686Orientation.signs 32 0x734143a943a884a771a5a475a37587a387938493a98375a1547153714371a451a3517531543198a0a9409840974084a771a5a375a17587a3a073807375a1a471537143717051753170314031)) = box27686_11_gram997_run0 := by decide +kernel

private def box27686_11_gram997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram997_run0.bind (run row27686Orientation.signs 6 0x734143a943a884a771a5a475))).map Grid.toRows)
private def box27686_11_gram997_run32 : Option (Grid 12) := box27686_11_gram997_run32Rows.map Grid.ofRows
private theorem box27686_11_gram997_run32_eq : (box27686_11_gram997_run0.bind (run row27686Orientation.signs 6 0x734143a943a884a771a5a475)) = box27686_11_gram997_run32 := by decide +kernel

private theorem box27686_11_gram997_run : box27686_11_gram996_left.bind (run row27686Orientation.signs 38 0x734143a943a884a771a5a475a37587a387938493a98375a1547153714371a451a3517531543198a0a9409840974084a771a5a375a17587a3a073807375a1a471537143717051753170314031) = box27686_11_gram997_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x734143a943a884a771a5a475a37587a387938493a98375a1547153714371a451a3517531543198a0a9409840974084a771a5a375a17587a3a073807375a1a471537143717051753170314031 box27686_11_gram997_run0_eq (box27686_11_gram997_run32_eq)

def box27686_11_gram997 : Tree 12 := .close 38 0x734143a943a884a771a5a475a37587a387938493a98375a1547153714371a451a3517531543198a0a9409840974084a771a5a375a17587a3a073807375a1a471537143717051753170314031
private theorem box27686_11_gram997_checked : box27686_11_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram996_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram997_run (by decide +kernel)

private def box27686_11_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram996_right.bind (run row27686Orientation.signs 12 0x5031327053717051503132a7807375a1a371637143717031))).map Grid.toRows)
private def box27686_11_gram998_run0 : Option (Grid 12) := box27686_11_gram998_run0Rows.map Grid.ofRows
private theorem box27686_11_gram998_run0_eq : (box27686_11_gram996_right.bind (run row27686Orientation.signs 12 0x5031327053717051503132a7807375a1a371637143717031)) = box27686_11_gram998_run0 := by decide +kernel

private theorem box27686_11_gram998_run : box27686_11_gram996_right.bind (run row27686Orientation.signs 12 0x5031327053717051503132a7807375a1a371637143717031) = box27686_11_gram998_run0 :=
  box27686_11_gram998_run0_eq

private def box27686_11_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram998_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram998_left : Option (Grid 12) := box27686_11_gram998_leftRows.map Grid.ofRows
private theorem box27686_11_gram998_left_eq : splitChild? row27686Orientation.signs box27686_11_gram998_run0 0 0 1 10 (147729214248674) false = box27686_11_gram998_left := by decide +kernel

private def box27686_11_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram998_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram998_right : Option (Grid 12) := box27686_11_gram998_rightRows.map Grid.ofRows
private theorem box27686_11_gram998_right_eq : splitChild? row27686Orientation.signs box27686_11_gram998_run0 0 0 1 10 (147729214248674) true = box27686_11_gram998_right := by decide +kernel

private def box27686_11_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram998_left.bind (run row27686Orientation.signs 32 0x84a082a78073984387a187418493819376539143403184a0984043a732a787a384936372a351807353717051a341403184a0984084a7a67587a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram999_run0 : Option (Grid 12) := box27686_11_gram999_run0Rows.map Grid.ofRows
private theorem box27686_11_gram999_run0_eq : (box27686_11_gram998_left.bind (run row27686Orientation.signs 32 0x84a082a78073984387a187418493819376539143403184a0984043a732a787a384936372a351807353717051a341403184a0984084a7a67587a380a375a1a471a371a051)) = box27686_11_gram999_run0 := by decide +kernel

private def box27686_11_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram999_run0.bind (run row27686Orientation.signs 2 0x84a082a7))).map Grid.toRows)
private def box27686_11_gram999_run32 : Option (Grid 12) := box27686_11_gram999_run32Rows.map Grid.ofRows
private theorem box27686_11_gram999_run32_eq : (box27686_11_gram999_run0.bind (run row27686Orientation.signs 2 0x84a082a7)) = box27686_11_gram999_run32 := by decide +kernel

private theorem box27686_11_gram999_run : box27686_11_gram998_left.bind (run row27686Orientation.signs 34 0x84a082a78073984387a187418493819376539143403184a0984043a732a787a384936372a351807353717051a341403184a0984084a7a67587a380a375a1a471a371a051) = box27686_11_gram999_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x84a082a78073984387a187418493819376539143403184a0984043a732a787a384936372a351807353717051a341403184a0984084a7a67587a380a375a1a471a371a051 box27686_11_gram999_run0_eq (box27686_11_gram999_run32_eq)

private def box27686_11_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram999_run32 0 0 3 7 (79922518838141) false).map Grid.toRows)
private def box27686_11_gram999_left : Option (Grid 12) := box27686_11_gram999_leftRows.map Grid.ofRows
private theorem box27686_11_gram999_left_eq : splitChild? row27686Orientation.signs box27686_11_gram999_run32 0 0 3 7 (79922518838141) false = box27686_11_gram999_left := by decide +kernel

private def box27686_11_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram999_run32 0 0 3 7 (79922518838141) true).map Grid.toRows)
private def box27686_11_gram999_right : Option (Grid 12) := box27686_11_gram999_rightRows.map Grid.ofRows
private theorem box27686_11_gram999_right_eq : splitChild? row27686Orientation.signs box27686_11_gram999_run32 0 0 3 7 (79922518838141) true = box27686_11_gram999_right := by decide +kernel

private def box27686_11_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram999_left.bind (run row27686Orientation.signs 32 0x21656182826182a086b996b861a596a38193a273527321738073a65391439672635287a1862192a082a03270a9409840974043a732a784938193a983a273527321738073914390436372a371437170313270))).map Grid.toRows)
private def box27686_11_gram1000_run0 : Option (Grid 12) := box27686_11_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1000_run0_eq : (box27686_11_gram999_left.bind (run row27686Orientation.signs 32 0x21656182826182a086b996b861a596a38193a273527321738073a65391439672635287a1862192a082a03270a9409840974043a732a784938193a983a273527321738073914390436372a371437170313270)) = box27686_11_gram1000_run0 := by decide +kernel

private def box27686_11_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1000_run0.bind (run row27686Orientation.signs 9 0x21656182826182a086b996b861a596a38193))).map Grid.toRows)
private def box27686_11_gram1000_run32 : Option (Grid 12) := box27686_11_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1000_run32_eq : (box27686_11_gram1000_run0.bind (run row27686Orientation.signs 9 0x21656182826182a086b996b861a596a38193)) = box27686_11_gram1000_run32 := by decide +kernel

private theorem box27686_11_gram1000_run : box27686_11_gram999_left.bind (run row27686Orientation.signs 41 0x21656182826182a086b996b861a596a38193a273527321738073a65391439672635287a1862192a082a03270a9409840974043a732a784938193a983a273527321738073914390436372a371437170313270) = box27686_11_gram1000_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21656182826182a086b996b861a596a38193a273527321738073a65391439672635287a1862192a082a03270a9409840974043a732a784938193a983a273527321738073914390436372a371437170313270 box27686_11_gram1000_run0_eq (box27686_11_gram1000_run32_eq)

def box27686_11_gram1000 : Tree 12 := .close 41 0x21656182826182a086b996b861a596a38193a273527321738073a65391439672635287a1862192a082a03270a9409840974043a732a784938193a983a273527321738073914390436372a371437170313270
private theorem box27686_11_gram1000_checked : box27686_11_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram999_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1000_run (by decide +kernel)

private def box27686_11_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram999_right.bind (run row27686Orientation.signs 32 0x826182a086b996b861a596a38193a2738073a653984391436352862187a084a082a021a0a9803270a94043a732a7a2735273a0738073a3716371537132717051753170313270))).map Grid.toRows)
private def box27686_11_gram1001_run0 : Option (Grid 12) := box27686_11_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1001_run0_eq : (box27686_11_gram999_right.bind (run row27686Orientation.signs 32 0x826182a086b996b861a596a38193a2738073a653984391436352862187a084a082a021a0a9803270a94043a732a7a2735273a0738073a3716371537132717051753170313270)) = box27686_11_gram1001_run0 := by decide +kernel

private def box27686_11_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1001_run0.bind (run row27686Orientation.signs 3 0x826182a086b9))).map Grid.toRows)
private def box27686_11_gram1001_run32 : Option (Grid 12) := box27686_11_gram1001_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1001_run32_eq : (box27686_11_gram1001_run0.bind (run row27686Orientation.signs 3 0x826182a086b9)) = box27686_11_gram1001_run32 := by decide +kernel

private theorem box27686_11_gram1001_run : box27686_11_gram999_right.bind (run row27686Orientation.signs 35 0x826182a086b996b861a596a38193a2738073a653984391436352862187a084a082a021a0a9803270a94043a732a7a2735273a0738073a3716371537132717051753170313270) = box27686_11_gram1001_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x826182a086b996b861a596a38193a2738073a653984391436352862187a084a082a021a0a9803270a94043a732a7a2735273a0738073a3716371537132717051753170313270 box27686_11_gram1001_run0_eq (box27686_11_gram1001_run32_eq)

def box27686_11_gram1001 : Tree 12 := .close 35 0x826182a086b996b861a596a38193a2738073a653984391436352862187a084a082a021a0a9803270a94043a732a7a2735273a0738073a3716371537132717051753170313270
private theorem box27686_11_gram1001_checked : box27686_11_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram999_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1001_run (by decide +kernel)

def box27686_11_gram999 : Tree 12 := .split 34 0x84a082a78073984387a187418493819376539143403184a0984043a732a787a384936372a351807353717051a341403184a0984084a7a67587a380a375a1a471a371a051 3 7 (79922518838141) box27686_11_gram1000 box27686_11_gram1001
private theorem box27686_11_gram999_checked : box27686_11_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram998_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram999_run box27686_11_gram999_left_eq box27686_11_gram999_right_eq box27686_11_gram1000_checked box27686_11_gram1001_checked

private def box27686_11_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram998_right.bind (run row27686Orientation.signs 32 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a2738273a65391436352a451a351a341543150314031a6213270a9409840213084a743a732a761a587a38493a27352739043637254715371a4517051a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram1002_run0 : Option (Grid 12) := box27686_11_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1002_run0_eq : (box27686_11_gram998_right.bind (run row27686Orientation.signs 32 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a2738273a65391436352a451a351a341543150314031a6213270a9409840213084a743a732a761a587a38493a27352739043637254715371a4517051a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a371a051)) = box27686_11_gram1002_run0 := by decide +kernel

private def box27686_11_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1002_run0.bind (run row27686Orientation.signs 32 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a2738273a65391436352a451a351a341543150314031a6213270a94098402130))).map Grid.toRows)
private def box27686_11_gram1002_run32 : Option (Grid 12) := box27686_11_gram1002_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1002_run32_eq : (box27686_11_gram1002_run0.bind (run row27686Orientation.signs 32 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a2738273a65391436352a451a351a341543150314031a6213270a94098402130)) = box27686_11_gram1002_run32 := by decide +kernel

private def box27686_11_gram1002_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1002_run32.bind (run row27686Orientation.signs 21 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372))).map Grid.toRows)
private def box27686_11_gram1002_run64 : Option (Grid 12) := box27686_11_gram1002_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1002_run64_eq : (box27686_11_gram1002_run32.bind (run row27686Orientation.signs 21 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372)) = box27686_11_gram1002_run64 := by decide +kernel

private theorem box27686_11_gram1002_run : box27686_11_gram998_right.bind (run row27686Orientation.signs 85 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a2738273a65391436352a451a351a341543150314031a6213270a9409840213084a743a732a761a587a38493a27352739043637254715371a4517051a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a371a051) = box27686_11_gram1002_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a2738273a65391436352a451a351a341543150314031a6213270a9409840213084a743a732a761a587a38493a27352739043637254715371a4517051a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a371a051 box27686_11_gram1002_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a2738273a65391436352a451a351a341543150314031a6213270a94098402130 box27686_11_gram1002_run32_eq (box27686_11_gram1002_run64_eq))

def box27686_11_gram1002 : Tree 12 := .close 85 0xa083a07380a270a2a382a082a372826132a0213086b996b898b661a596758193a273827380739543a372a6718621762132a0984097409540213084a743a782a732a761a587a390a38193a2738273a65391436352a451a351a341543150314031a6213270a9409840213084a743a732a761a587a38493a27352739043637254715371a4517051a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a371a051
private theorem box27686_11_gram1002_checked : box27686_11_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram998_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1002_run (by decide +kernel)

def box27686_11_gram998 : Tree 12 := .split 12 0x5031327053717051503132a7807375a1a371637143717031 1 10 (147729214248674) box27686_11_gram999 box27686_11_gram1002
private theorem box27686_11_gram998_checked : box27686_11_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram996_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram998_run box27686_11_gram998_left_eq box27686_11_gram998_right_eq box27686_11_gram999_checked box27686_11_gram1002_checked

def box27686_11_gram996 : Tree 12 := .split 8 0x43a7a4515431a351a051975353714371 1 7 (-77798873050952) box27686_11_gram997 box27686_11_gram998
private theorem box27686_11_gram996_checked : box27686_11_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram988_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram996_run box27686_11_gram996_left_eq box27686_11_gram996_right_eq box27686_11_gram997_checked box27686_11_gram998_checked

def box27686_11_gram988 : Tree 12 := .split 4 0x9230507361a575a1 3 7 (73918615040905) box27686_11_gram989 box27686_11_gram996
private theorem box27686_11_gram988_checked : box27686_11_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram980_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram988_run box27686_11_gram988_left_eq box27686_11_gram988_right_eq box27686_11_gram989_checked box27686_11_gram996_checked

def box27686_11_gram980 : Tree 12 := .split 6 0x4351a9419541a47154717031 1 10 (136074157382387) box27686_11_gram981 box27686_11_gram988
theorem box27686_11_gram980_checked : box27686_11_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram974_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram980_run box27686_11_gram980_left_eq box27686_11_gram980_right_eq box27686_11_gram981_checked box27686_11_gram988_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
