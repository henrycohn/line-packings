module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box11.Bounds

/-! # Gram checks for row 27641 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram8_right.bind (run row27641Orientation.signs 4 0x85312160609496b1))).map Grid.toRows)
private def box27641_11_gram38_run0 : Option (Grid 12) := box27641_11_gram38_run0Rows.map Grid.ofRows
private theorem box27641_11_gram38_run0_eq : (box27641_11_gram8_right.bind (run row27641Orientation.signs 4 0x85312160609496b1)) = box27641_11_gram38_run0 := by decide +kernel

private theorem box27641_11_gram38_run : box27641_11_gram8_right.bind (run row27641Orientation.signs 4 0x85312160609496b1) = box27641_11_gram38_run0 :=
  box27641_11_gram38_run0_eq

private def box27641_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram38_run0 0 0 5 9 (-65084246517412) false).map Grid.toRows)
private def box27641_11_gram38_left : Option (Grid 12) := box27641_11_gram38_leftRows.map Grid.ofRows
private theorem box27641_11_gram38_left_eq : splitChild? row27641Orientation.signs box27641_11_gram38_run0 0 0 5 9 (-65084246517412) false = box27641_11_gram38_left := by decide +kernel

private def box27641_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram38_run0 0 0 5 9 (-65084246517412) true).map Grid.toRows)
private def box27641_11_gram38_right : Option (Grid 12) := box27641_11_gram38_rightRows.map Grid.ofRows
private theorem box27641_11_gram38_right_eq : splitChild? row27641Orientation.signs box27641_11_gram38_run0 0 0 5 9 (-65084246517412) true = box27641_11_gram38_right := by decide +kernel

private def box27641_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram38_left.bind (run row27641Orientation.signs 8 0x739897a8a89797a8a841a19581939153))).map Grid.toRows)
private def box27641_11_gram39_run0 : Option (Grid 12) := box27641_11_gram39_run0Rows.map Grid.ofRows
private theorem box27641_11_gram39_run0_eq : (box27641_11_gram38_left.bind (run row27641Orientation.signs 8 0x739897a8a89797a8a841a19581939153)) = box27641_11_gram39_run0 := by decide +kernel

private theorem box27641_11_gram39_run : box27641_11_gram38_left.bind (run row27641Orientation.signs 8 0x739897a8a89797a8a841a19581939153) = box27641_11_gram39_run0 :=
  box27641_11_gram39_run0_eq

private def box27641_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram39_run0 0 0 1 9 (152436050389862) false).map Grid.toRows)
private def box27641_11_gram39_left : Option (Grid 12) := box27641_11_gram39_leftRows.map Grid.ofRows
private theorem box27641_11_gram39_left_eq : splitChild? row27641Orientation.signs box27641_11_gram39_run0 0 0 1 9 (152436050389862) false = box27641_11_gram39_left := by decide +kernel

private def box27641_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram39_run0 0 0 1 9 (152436050389862) true).map Grid.toRows)
private def box27641_11_gram39_right : Option (Grid 12) := box27641_11_gram39_rightRows.map Grid.ofRows
private theorem box27641_11_gram39_right_eq : splitChild? row27641Orientation.signs box27641_11_gram39_run0 0 0 1 9 (152436050389862) true = box27641_11_gram39_right := by decide +kernel

private def box27641_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram39_left.bind (run row27641Orientation.signs 32 0x70a37062768186717620612086b9b8a971a970a973a8a3987398a897a987ba956094b8a3719397837062a841a3414031a94071bab7a973a997a8a398a987ba9560948493b8914381a051a841a341403184938193439150919031))).map Grid.toRows)
private def box27641_11_gram40_run0 : Option (Grid 12) := box27641_11_gram40_run0Rows.map Grid.ofRows
private theorem box27641_11_gram40_run0_eq : (box27641_11_gram39_left.bind (run row27641Orientation.signs 32 0x70a37062768186717620612086b9b8a971a970a973a8a3987398a897a987ba956094b8a3719397837062a841a3414031a94071bab7a973a997a8a398a987ba9560948493b8914381a051a841a341403184938193439150919031)) = box27641_11_gram40_run0 := by decide +kernel

private def box27641_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram40_run0.bind (run row27641Orientation.signs 13 0x70a37062768186717620612086b9b8a971a970a973a8a3987398))).map Grid.toRows)
private def box27641_11_gram40_run32 : Option (Grid 12) := box27641_11_gram40_run32Rows.map Grid.ofRows
private theorem box27641_11_gram40_run32_eq : (box27641_11_gram40_run0.bind (run row27641Orientation.signs 13 0x70a37062768186717620612086b9b8a971a970a973a8a3987398)) = box27641_11_gram40_run32 := by decide +kernel

private theorem box27641_11_gram40_run : box27641_11_gram39_left.bind (run row27641Orientation.signs 45 0x70a37062768186717620612086b9b8a971a970a973a8a3987398a897a987ba956094b8a3719397837062a841a3414031a94071bab7a973a997a8a398a987ba9560948493b8914381a051a841a341403184938193439150919031) = box27641_11_gram40_run32 :=
  run_from_eq row27641Orientation.signs 32 13 0x70a37062768186717620612086b9b8a971a970a973a8a3987398a897a987ba956094b8a3719397837062a841a3414031a94071bab7a973a997a8a398a987ba9560948493b8914381a051a841a341403184938193439150919031 box27641_11_gram40_run0_eq (box27641_11_gram40_run32_eq)

def box27641_11_gram40 : Tree 12 := .close 45 0x70a37062768186717620612086b9b8a971a970a973a8a3987398a897a987ba956094b8a3719397837062a841a3414031a94071bab7a973a997a8a398a987ba9560948493b8914381a051a841a341403184938193439150919031
private theorem box27641_11_gram40_checked : box27641_11_gram40.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram40_run (by decide +kernel)

private def box27641_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram39_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_11_gram41_run0 : Option (Grid 12) := box27641_11_gram41_run0Rows.map Grid.ofRows
private theorem box27641_11_gram41_run0_eq : (box27641_11_gram39_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_11_gram41_run0 := by decide +kernel

private theorem box27641_11_gram41_run : box27641_11_gram39_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_11_gram41_run0 :=
  box27641_11_gram41_run0_eq

def box27641_11_gram41 : Tree 12 := .close 1 0x9051
private theorem box27641_11_gram41_checked : box27641_11_gram41.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram41_run (by decide +kernel)

def box27641_11_gram39 : Tree 12 := .split 8 0x739897a8a89797a8a841a19581939153 1 9 (152436050389862) box27641_11_gram40 box27641_11_gram41
private theorem box27641_11_gram39_checked : box27641_11_gram39.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram39_run box27641_11_gram39_left_eq box27641_11_gram39_right_eq box27641_11_gram40_checked box27641_11_gram41_checked

private def box27641_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram38_right.bind (run row27641Orientation.signs 2 0xa1953210))).map Grid.toRows)
private def box27641_11_gram42_run0 : Option (Grid 12) := box27641_11_gram42_run0Rows.map Grid.ofRows
private theorem box27641_11_gram42_run0_eq : (box27641_11_gram38_right.bind (run row27641Orientation.signs 2 0xa1953210)) = box27641_11_gram42_run0 := by decide +kernel

private theorem box27641_11_gram42_run : box27641_11_gram38_right.bind (run row27641Orientation.signs 2 0xa1953210) = box27641_11_gram42_run0 :=
  box27641_11_gram42_run0_eq

private def box27641_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram42_run0 0 0 1 9 (167041603046975) false).map Grid.toRows)
private def box27641_11_gram42_left : Option (Grid 12) := box27641_11_gram42_leftRows.map Grid.ofRows
private theorem box27641_11_gram42_left_eq : splitChild? row27641Orientation.signs box27641_11_gram42_run0 0 0 1 9 (167041603046975) false = box27641_11_gram42_left := by decide +kernel

private def box27641_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram42_run0 0 0 1 9 (167041603046975) true).map Grid.toRows)
private def box27641_11_gram42_right : Option (Grid 12) := box27641_11_gram42_rightRows.map Grid.ofRows
private theorem box27641_11_gram42_right_eq : splitChild? row27641Orientation.signs box27641_11_gram42_run0 0 0 1 9 (167041603046975) true = box27641_11_gram42_right := by decide +kernel

private def box27641_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram42_left.bind (run row27641Orientation.signs 10 0x97a87398a8976094403197a84381a84181934391))).map Grid.toRows)
private def box27641_11_gram43_run0 : Option (Grid 12) := box27641_11_gram43_run0Rows.map Grid.ofRows
private theorem box27641_11_gram43_run0_eq : (box27641_11_gram42_left.bind (run row27641Orientation.signs 10 0x97a87398a8976094403197a84381a84181934391)) = box27641_11_gram43_run0 := by decide +kernel

private theorem box27641_11_gram43_run : box27641_11_gram42_left.bind (run row27641Orientation.signs 10 0x97a87398a8976094403197a84381a84181934391) = box27641_11_gram43_run0 :=
  box27641_11_gram43_run0_eq

private def box27641_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram43_run0 0 0 5 9 (-45290108461255) false).map Grid.toRows)
private def box27641_11_gram43_left : Option (Grid 12) := box27641_11_gram43_leftRows.map Grid.ofRows
private theorem box27641_11_gram43_left_eq : splitChild? row27641Orientation.signs box27641_11_gram43_run0 0 0 5 9 (-45290108461255) false = box27641_11_gram43_left := by decide +kernel

private def box27641_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram43_run0 0 0 5 9 (-45290108461255) true).map Grid.toRows)
private def box27641_11_gram43_right : Option (Grid 12) := box27641_11_gram43_rightRows.map Grid.ofRows
private theorem box27641_11_gram43_right_eq : splitChild? row27641Orientation.signs box27641_11_gram43_run0 0 0 5 9 (-45290108461255) true = box27641_11_gram43_right := by decide +kernel

private def box27641_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram43_left.bind (run row27641Orientation.signs 19 0x71a5719375a997a875987398a89771a5321097a8a84121607598ba95b195a195859360212160))).map Grid.toRows)
private def box27641_11_gram44_run0 : Option (Grid 12) := box27641_11_gram44_run0Rows.map Grid.ofRows
private theorem box27641_11_gram44_run0_eq : (box27641_11_gram43_left.bind (run row27641Orientation.signs 19 0x71a5719375a997a875987398a89771a5321097a8a84121607598ba95b195a195859360212160)) = box27641_11_gram44_run0 := by decide +kernel

private theorem box27641_11_gram44_run : box27641_11_gram43_left.bind (run row27641Orientation.signs 19 0x71a5719375a997a875987398a89771a5321097a8a84121607598ba95b195a195859360212160) = box27641_11_gram44_run0 :=
  box27641_11_gram44_run0_eq

private def box27641_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram44_run0 0 0 1 9 (148257866239367) false).map Grid.toRows)
private def box27641_11_gram44_left : Option (Grid 12) := box27641_11_gram44_leftRows.map Grid.ofRows
private theorem box27641_11_gram44_left_eq : splitChild? row27641Orientation.signs box27641_11_gram44_run0 0 0 1 9 (148257866239367) false = box27641_11_gram44_left := by decide +kernel

private def box27641_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram44_run0 0 0 1 9 (148257866239367) true).map Grid.toRows)
private def box27641_11_gram44_right : Option (Grid 12) := box27641_11_gram44_rightRows.map Grid.ofRows
private theorem box27641_11_gram44_right_eq : splitChild? row27641Orientation.signs box27641_11_gram44_run0 0 0 1 9 (148257866239367) true = box27641_11_gram44_right := by decide +kernel

private def box27641_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram44_left.bind (run row27641Orientation.signs 32 0x612021b7b2a7b197a28771a5b795a2b3b7a375a371939783b753b261a341216061203210b7a975a973a997a87598a3987398a897a98773956094978143818271a841a341403160212160612075a96094849381937193439197819031))).map Grid.toRows)
private def box27641_11_gram45_run0 : Option (Grid 12) := box27641_11_gram45_run0Rows.map Grid.ofRows
private theorem box27641_11_gram45_run0_eq : (box27641_11_gram44_left.bind (run row27641Orientation.signs 32 0x612021b7b2a7b197a28771a5b795a2b3b7a375a371939783b753b261a341216061203210b7a975a973a997a87598a3987398a897a98773956094978143818271a841a341403160212160612075a96094849381937193439197819031)) = box27641_11_gram45_run0 := by decide +kernel

private def box27641_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram45_run0.bind (run row27641Orientation.signs 14 0x612021b7b2a7b197a28771a5b795a2b3b7a375a371939783b753b261))).map Grid.toRows)
private def box27641_11_gram45_run32 : Option (Grid 12) := box27641_11_gram45_run32Rows.map Grid.ofRows
private theorem box27641_11_gram45_run32_eq : (box27641_11_gram45_run0.bind (run row27641Orientation.signs 14 0x612021b7b2a7b197a28771a5b795a2b3b7a375a371939783b753b261)) = box27641_11_gram45_run32 := by decide +kernel

private theorem box27641_11_gram45_run : box27641_11_gram44_left.bind (run row27641Orientation.signs 46 0x612021b7b2a7b197a28771a5b795a2b3b7a375a371939783b753b261a341216061203210b7a975a973a997a87598a3987398a897a98773956094978143818271a841a341403160212160612075a96094849381937193439197819031) = box27641_11_gram45_run32 :=
  run_from_eq row27641Orientation.signs 32 14 0x612021b7b2a7b197a28771a5b795a2b3b7a375a371939783b753b261a341216061203210b7a975a973a997a87598a3987398a897a98773956094978143818271a841a341403160212160612075a96094849381937193439197819031 box27641_11_gram45_run0_eq (box27641_11_gram45_run32_eq)

def box27641_11_gram45 : Tree 12 := .close 46 0x612021b7b2a7b197a28771a5b795a2b3b7a375a371939783b753b261a341216061203210b7a975a973a997a87598a3987398a897a98773956094978143818271a841a341403160212160612075a96094849381937193439197819031
private theorem box27641_11_gram45_checked : box27641_11_gram45.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram45_run (by decide +kernel)

private def box27641_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram44_right.bind (run row27641Orientation.signs 32 0x862086b9b8a980a982a7a897a9876094a2b3b8914081b2618261a051a841a34180316021849097802180823086b9b1956194a184849381937083804396b1b891439150919031))).map Grid.toRows)
private def box27641_11_gram46_run0 : Option (Grid 12) := box27641_11_gram46_run0Rows.map Grid.ofRows
private theorem box27641_11_gram46_run0_eq : (box27641_11_gram44_right.bind (run row27641Orientation.signs 32 0x862086b9b8a980a982a7a897a9876094a2b3b8914081b2618261a051a841a34180316021849097802180823086b9b1956194a184849381937083804396b1b891439150919031)) = box27641_11_gram46_run0 := by decide +kernel

private def box27641_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram46_run0.bind (run row27641Orientation.signs 3 0x862086b9b8a9))).map Grid.toRows)
private def box27641_11_gram46_run32 : Option (Grid 12) := box27641_11_gram46_run32Rows.map Grid.ofRows
private theorem box27641_11_gram46_run32_eq : (box27641_11_gram46_run0.bind (run row27641Orientation.signs 3 0x862086b9b8a9)) = box27641_11_gram46_run32 := by decide +kernel

private theorem box27641_11_gram46_run : box27641_11_gram44_right.bind (run row27641Orientation.signs 35 0x862086b9b8a980a982a7a897a9876094a2b3b8914081b2618261a051a841a34180316021849097802180823086b9b1956194a184849381937083804396b1b891439150919031) = box27641_11_gram46_run32 :=
  run_from_eq row27641Orientation.signs 32 3 0x862086b9b8a980a982a7a897a9876094a2b3b8914081b2618261a051a841a34180316021849097802180823086b9b1956194a184849381937083804396b1b891439150919031 box27641_11_gram46_run0_eq (box27641_11_gram46_run32_eq)

def box27641_11_gram46 : Tree 12 := .close 35 0x862086b9b8a980a982a7a897a9876094a2b3b8914081b2618261a051a841a34180316021849097802180823086b9b1956194a184849381937083804396b1b891439150919031
private theorem box27641_11_gram46_checked : box27641_11_gram46.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram46_run (by decide +kernel)

def box27641_11_gram44 : Tree 12 := .split 19 0x71a5719375a997a875987398a89771a5321097a8a84121607598ba95b195a195859360212160 1 9 (148257866239367) box27641_11_gram45 box27641_11_gram46
private theorem box27641_11_gram44_checked : box27641_11_gram44.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram44_run box27641_11_gram44_left_eq box27641_11_gram44_right_eq box27641_11_gram45_checked box27641_11_gram46_checked

private def box27641_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram43_right.bind (run row27641Orientation.signs 32 0x938797a573957593975375a97398975375a97398978197a871a57193a84175a997a875987398a897a18771a573957193a84175a997a8a1877193a8417398a18771a57395719375a997a871a57395a84175a97598a1958593))).map Grid.toRows)
private def box27641_11_gram47_run0 : Option (Grid 12) := box27641_11_gram47_run0Rows.map Grid.ofRows
private theorem box27641_11_gram47_run0_eq : (box27641_11_gram43_right.bind (run row27641Orientation.signs 32 0x938797a573957593975375a97398975375a97398978197a871a57193a84175a997a875987398a897a18771a573957193a84175a997a8a1877193a8417398a18771a57395719375a997a871a57395a84175a97598a1958593)) = box27641_11_gram47_run0 := by decide +kernel

private def box27641_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram47_run0.bind (run row27641Orientation.signs 12 0x938797a573957593975375a97398975375a97398978197a8))).map Grid.toRows)
private def box27641_11_gram47_run32 : Option (Grid 12) := box27641_11_gram47_run32Rows.map Grid.ofRows
private theorem box27641_11_gram47_run32_eq : (box27641_11_gram47_run0.bind (run row27641Orientation.signs 12 0x938797a573957593975375a97398975375a97398978197a8)) = box27641_11_gram47_run32 := by decide +kernel

private theorem box27641_11_gram47_run : box27641_11_gram43_right.bind (run row27641Orientation.signs 44 0x938797a573957593975375a97398975375a97398978197a871a57193a84175a997a875987398a897a18771a573957193a84175a997a8a1877193a8417398a18771a57395719375a997a871a57395a84175a97598a1958593) = box27641_11_gram47_run32 :=
  run_from_eq row27641Orientation.signs 32 12 0x938797a573957593975375a97398975375a97398978197a871a57193a84175a997a875987398a897a18771a573957193a84175a997a8a1877193a8417398a18771a57395719375a997a871a57395a84175a97598a1958593 box27641_11_gram47_run0_eq (box27641_11_gram47_run32_eq)

def box27641_11_gram47 : Tree 12 := .close 44 0x938797a573957593975375a97398975375a97398978197a871a57193a84175a997a875987398a897a18771a573957193a84175a997a8a1877193a8417398a18771a57395719375a997a871a57395a84175a97598a1958593
private theorem box27641_11_gram47_checked : box27641_11_gram47.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram47_run (by decide +kernel)

def box27641_11_gram43 : Tree 12 := .split 10 0x97a87398a8976094403197a84381a84181934391 5 9 (-45290108461255) box27641_11_gram44 box27641_11_gram47
private theorem box27641_11_gram43_checked : box27641_11_gram43.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram43_run box27641_11_gram43_left_eq box27641_11_gram43_right_eq box27641_11_gram44_checked box27641_11_gram47_checked

private def box27641_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram42_right.bind (run row27641Orientation.signs 32 0x329882a792b6a295926565b352b3928363b2635232b1b26182615261a84184902180823063206120b210321086b9b19560948193915396b165b1b89140819531b031803184902180823053105210b195a195b0958193809380434391509195319031))).map Grid.toRows)
private def box27641_11_gram48_run0 : Option (Grid 12) := box27641_11_gram48_run0Rows.map Grid.ofRows
private theorem box27641_11_gram48_run0_eq : (box27641_11_gram42_right.bind (run row27641Orientation.signs 32 0x329882a792b6a295926565b352b3928363b2635232b1b26182615261a84184902180823063206120b210321086b9b19560948193915396b165b1b89140819531b031803184902180823053105210b195a195b0958193809380434391509195319031)) = box27641_11_gram48_run0 := by decide +kernel

private def box27641_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram48_run0.bind (run row27641Orientation.signs 17 0x329882a792b6a295926565b352b3928363b2635232b1b26182615261a84184902180))).map Grid.toRows)
private def box27641_11_gram48_run32 : Option (Grid 12) := box27641_11_gram48_run32Rows.map Grid.ofRows
private theorem box27641_11_gram48_run32_eq : (box27641_11_gram48_run0.bind (run row27641Orientation.signs 17 0x329882a792b6a295926565b352b3928363b2635232b1b26182615261a84184902180)) = box27641_11_gram48_run32 := by decide +kernel

private theorem box27641_11_gram48_run : box27641_11_gram42_right.bind (run row27641Orientation.signs 49 0x329882a792b6a295926565b352b3928363b2635232b1b26182615261a84184902180823063206120b210321086b9b19560948193915396b165b1b89140819531b031803184902180823053105210b195a195b0958193809380434391509195319031) = box27641_11_gram48_run32 :=
  run_from_eq row27641Orientation.signs 32 17 0x329882a792b6a295926565b352b3928363b2635232b1b26182615261a84184902180823063206120b210321086b9b19560948193915396b165b1b89140819531b031803184902180823053105210b195a195b0958193809380434391509195319031 box27641_11_gram48_run0_eq (box27641_11_gram48_run32_eq)

def box27641_11_gram48 : Tree 12 := .close 49 0x329882a792b6a295926565b352b3928363b2635232b1b26182615261a84184902180823063206120b210321086b9b19560948193915396b165b1b89140819531b031803184902180823053105210b195a195b0958193809380434391509195319031
private theorem box27641_11_gram48_checked : box27641_11_gram48.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram48_run (by decide +kernel)

def box27641_11_gram42 : Tree 12 := .split 2 0xa1953210 1 9 (167041603046975) box27641_11_gram43 box27641_11_gram48
private theorem box27641_11_gram42_checked : box27641_11_gram42.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box27641_11_gram42_run box27641_11_gram42_left_eq box27641_11_gram42_right_eq box27641_11_gram43_checked box27641_11_gram48_checked

def box27641_11_gram38 : Tree 12 := .split 4 0x85312160609496b1 5 9 (-65084246517412) box27641_11_gram39 box27641_11_gram42
theorem box27641_11_gram38_checked : box27641_11_gram38.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_11_gram38_run box27641_11_gram38_left_eq box27641_11_gram38_right_eq box27641_11_gram39_checked box27641_11_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
