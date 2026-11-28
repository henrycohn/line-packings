module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.Bounds

/-! # Gram checks for row 27641 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram8_right.bind (run row27641Orientation.signs 3 0x2160609496b1))).map Grid.toRows)
private def box27641_10_gram38_run0 : Option (Grid 12) := box27641_10_gram38_run0Rows.map Grid.ofRows
private theorem box27641_10_gram38_run0_eq : (box27641_10_gram8_right.bind (run row27641Orientation.signs 3 0x2160609496b1)) = box27641_10_gram38_run0 := by decide +kernel

private theorem box27641_10_gram38_run : box27641_10_gram8_right.bind (run row27641Orientation.signs 3 0x2160609496b1) = box27641_10_gram38_run0 :=
  box27641_10_gram38_run0_eq

private def box27641_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram38_run0 0 0 5 9 (-64483923815178) false).map Grid.toRows)
private def box27641_10_gram38_left : Option (Grid 12) := box27641_10_gram38_leftRows.map Grid.ofRows
private theorem box27641_10_gram38_left_eq : splitChild? row27641Orientation.signs box27641_10_gram38_run0 0 0 5 9 (-64483923815178) false = box27641_10_gram38_left := by decide +kernel

private def box27641_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram38_run0 0 0 5 9 (-64483923815178) true).map Grid.toRows)
private def box27641_10_gram38_right : Option (Grid 12) := box27641_10_gram38_rightRows.map Grid.ofRows
private theorem box27641_10_gram38_right_eq : splitChild? row27641Orientation.signs box27641_10_gram38_run0 0 0 5 9 (-64483923815178) true = box27641_10_gram38_right := by decide +kernel

private def box27641_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram38_left.bind (run row27641Orientation.signs 14 0x7398a89797a8a897a051403197a8439150914381a841a19581939153))).map Grid.toRows)
private def box27641_10_gram39_run0 : Option (Grid 12) := box27641_10_gram39_run0Rows.map Grid.ofRows
private theorem box27641_10_gram39_run0_eq : (box27641_10_gram38_left.bind (run row27641Orientation.signs 14 0x7398a89797a8a897a051403197a8439150914381a841a19581939153)) = box27641_10_gram39_run0 := by decide +kernel

private theorem box27641_10_gram39_run : box27641_10_gram38_left.bind (run row27641Orientation.signs 14 0x7398a89797a8a897a051403197a8439150914381a841a19581939153) = box27641_10_gram39_run0 :=
  box27641_10_gram39_run0_eq

private def box27641_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram39_run0 0 0 1 9 (152801540004440) false).map Grid.toRows)
private def box27641_10_gram39_left : Option (Grid 12) := box27641_10_gram39_leftRows.map Grid.ofRows
private theorem box27641_10_gram39_left_eq : splitChild? row27641Orientation.signs box27641_10_gram39_run0 0 0 1 9 (152801540004440) false = box27641_10_gram39_left := by decide +kernel

private def box27641_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram39_run0 0 0 1 9 (152801540004440) true).map Grid.toRows)
private def box27641_10_gram39_right : Option (Grid 12) := box27641_10_gram39_rightRows.map Grid.ofRows
private theorem box27641_10_gram39_right_eq : splitChild? row27641Orientation.signs box27641_10_gram39_run0 0 0 1 9 (152801540004440) true = box27641_10_gram39_right := by decide +kernel

private def box27641_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram39_left.bind (run row27641Orientation.signs 32 0x7062768186717620612086b9b8a971a970a9a897a987ba956094b8a3719397837062a841a3414031a940713073a997a8a398a987ba9560948493b8914381a051a841a3414031a94084938193439150919031))).map Grid.toRows)
private def box27641_10_gram40_run0 : Option (Grid 12) := box27641_10_gram40_run0Rows.map Grid.ofRows
private theorem box27641_10_gram40_run0_eq : (box27641_10_gram39_left.bind (run row27641Orientation.signs 32 0x7062768186717620612086b9b8a971a970a9a897a987ba956094b8a3719397837062a841a3414031a940713073a997a8a398a987ba9560948493b8914381a051a841a3414031a94084938193439150919031)) = box27641_10_gram40_run0 := by decide +kernel

private def box27641_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram40_run0.bind (run row27641Orientation.signs 9 0x7062768186717620612086b9b8a971a970a9))).map Grid.toRows)
private def box27641_10_gram40_run32 : Option (Grid 12) := box27641_10_gram40_run32Rows.map Grid.ofRows
private theorem box27641_10_gram40_run32_eq : (box27641_10_gram40_run0.bind (run row27641Orientation.signs 9 0x7062768186717620612086b9b8a971a970a9)) = box27641_10_gram40_run32 := by decide +kernel

private theorem box27641_10_gram40_run : box27641_10_gram39_left.bind (run row27641Orientation.signs 41 0x7062768186717620612086b9b8a971a970a9a897a987ba956094b8a3719397837062a841a3414031a940713073a997a8a398a987ba9560948493b8914381a051a841a3414031a94084938193439150919031) = box27641_10_gram40_run32 :=
  run_from_eq row27641Orientation.signs 32 9 0x7062768186717620612086b9b8a971a970a9a897a987ba956094b8a3719397837062a841a3414031a940713073a997a8a398a987ba9560948493b8914381a051a841a3414031a94084938193439150919031 box27641_10_gram40_run0_eq (box27641_10_gram40_run32_eq)

def box27641_10_gram40 : Tree 12 := .close 41 0x7062768186717620612086b9b8a971a970a9a897a987ba956094b8a3719397837062a841a3414031a940713073a997a8a398a987ba9560948493b8914381a051a841a3414031a94084938193439150919031
private theorem box27641_10_gram40_checked : box27641_10_gram40.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram40_run (by decide +kernel)

private def box27641_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram39_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_10_gram41_run0 : Option (Grid 12) := box27641_10_gram41_run0Rows.map Grid.ofRows
private theorem box27641_10_gram41_run0_eq : (box27641_10_gram39_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_10_gram41_run0 := by decide +kernel

private theorem box27641_10_gram41_run : box27641_10_gram39_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_10_gram41_run0 :=
  box27641_10_gram41_run0_eq

def box27641_10_gram41 : Tree 12 := .close 1 0x9051
private theorem box27641_10_gram41_checked : box27641_10_gram41.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram41_run (by decide +kernel)

def box27641_10_gram39 : Tree 12 := .split 14 0x7398a89797a8a897a051403197a8439150914381a841a19581939153 1 9 (152801540004440) box27641_10_gram40 box27641_10_gram41
private theorem box27641_10_gram39_checked : box27641_10_gram39.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram39_run box27641_10_gram39_left_eq box27641_10_gram39_right_eq box27641_10_gram40_checked box27641_10_gram41_checked

private def box27641_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram38_right.bind (run row27641Orientation.signs 2 0xa1953210))).map Grid.toRows)
private def box27641_10_gram42_run0 : Option (Grid 12) := box27641_10_gram42_run0Rows.map Grid.ofRows
private theorem box27641_10_gram42_run0_eq : (box27641_10_gram38_right.bind (run row27641Orientation.signs 2 0xa1953210)) = box27641_10_gram42_run0 := by decide +kernel

private theorem box27641_10_gram42_run : box27641_10_gram38_right.bind (run row27641Orientation.signs 2 0xa1953210) = box27641_10_gram42_run0 :=
  box27641_10_gram42_run0_eq

private def box27641_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram42_run0 0 0 1 9 (167501189343929) false).map Grid.toRows)
private def box27641_10_gram42_left : Option (Grid 12) := box27641_10_gram42_leftRows.map Grid.ofRows
private theorem box27641_10_gram42_left_eq : splitChild? row27641Orientation.signs box27641_10_gram42_run0 0 0 1 9 (167501189343929) false = box27641_10_gram42_left := by decide +kernel

private def box27641_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram42_run0 0 0 1 9 (167501189343929) true).map Grid.toRows)
private def box27641_10_gram42_right : Option (Grid 12) := box27641_10_gram42_rightRows.map Grid.ofRows
private theorem box27641_10_gram42_right_eq : splitChild? row27641Orientation.signs box27641_10_gram42_run0 0 0 1 9 (167501189343929) true = box27641_10_gram42_right := by decide +kernel

private def box27641_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram42_left.bind (run row27641Orientation.signs 12 0x739897a8a8976094403197a84381a841a341819343919031))).map Grid.toRows)
private def box27641_10_gram43_run0 : Option (Grid 12) := box27641_10_gram43_run0Rows.map Grid.ofRows
private theorem box27641_10_gram43_run0_eq : (box27641_10_gram42_left.bind (run row27641Orientation.signs 12 0x739897a8a8976094403197a84381a841a341819343919031)) = box27641_10_gram43_run0 := by decide +kernel

private theorem box27641_10_gram43_run : box27641_10_gram42_left.bind (run row27641Orientation.signs 12 0x739897a8a8976094403197a84381a841a341819343919031) = box27641_10_gram43_run0 :=
  box27641_10_gram43_run0_eq

private def box27641_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram43_run0 0 0 5 9 (-44444821339714) false).map Grid.toRows)
private def box27641_10_gram43_left : Option (Grid 12) := box27641_10_gram43_leftRows.map Grid.ofRows
private theorem box27641_10_gram43_left_eq : splitChild? row27641Orientation.signs box27641_10_gram43_run0 0 0 5 9 (-44444821339714) false = box27641_10_gram43_left := by decide +kernel

private def box27641_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram43_run0 0 0 5 9 (-44444821339714) true).map Grid.toRows)
private def box27641_10_gram43_right : Option (Grid 12) := box27641_10_gram43_rightRows.map Grid.ofRows
private theorem box27641_10_gram43_right_eq : splitChild? row27641Orientation.signs box27641_10_gram43_run0 0 0 5 9 (-44444821339714) true = box27641_10_gram43_right := by decide +kernel

private def box27641_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram43_left.bind (run row27641Orientation.signs 19 0x71937398a89771a5321075a997a8a051a841216086b97598ba95b895a1958593509160212160))).map Grid.toRows)
private def box27641_10_gram44_run0 : Option (Grid 12) := box27641_10_gram44_run0Rows.map Grid.ofRows
private theorem box27641_10_gram44_run0_eq : (box27641_10_gram43_left.bind (run row27641Orientation.signs 19 0x71937398a89771a5321075a997a8a051a841216086b97598ba95b895a1958593509160212160)) = box27641_10_gram44_run0 := by decide +kernel

private theorem box27641_10_gram44_run : box27641_10_gram43_left.bind (run row27641Orientation.signs 19 0x71937398a89771a5321075a997a8a051a841216086b97598ba95b895a1958593509160212160) = box27641_10_gram44_run0 :=
  box27641_10_gram44_run0_eq

private def box27641_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram44_run0 0 0 1 9 (148489460506006) false).map Grid.toRows)
private def box27641_10_gram44_left : Option (Grid 12) := box27641_10_gram44_leftRows.map Grid.ofRows
private theorem box27641_10_gram44_left_eq : splitChild? row27641Orientation.signs box27641_10_gram44_run0 0 0 1 9 (148489460506006) false = box27641_10_gram44_left := by decide +kernel

private def box27641_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram44_run0 0 0 1 9 (148489460506006) true).map Grid.toRows)
private def box27641_10_gram44_right : Option (Grid 12) := box27641_10_gram44_rightRows.map Grid.ofRows
private theorem box27641_10_gram44_right_eq : splitChild? row27641Orientation.signs box27641_10_gram44_run0 0 0 1 9 (148489460506006) true = box27641_10_gram44_right := by decide +kernel

private def box27641_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram44_left.bind (run row27641Orientation.signs 32 0xa097a987709597a375a39783706276818671a051a8417620612075a973a971a970a997a8a3987398a897a987a18771a560947193706286919781a841a34140317621612075a97598739860948493819371934391509197819031))).map Grid.toRows)
private def box27641_10_gram45_run0 : Option (Grid 12) := box27641_10_gram45_run0Rows.map Grid.ofRows
private theorem box27641_10_gram45_run0_eq : (box27641_10_gram44_left.bind (run row27641Orientation.signs 32 0xa097a987709597a375a39783706276818671a051a8417620612075a973a971a970a997a8a3987398a897a987a18771a560947193706286919781a841a34140317621612075a97598739860948493819371934391509197819031)) = box27641_10_gram45_run0 := by decide +kernel

private def box27641_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram45_run0.bind (run row27641Orientation.signs 13 0xa097a987709597a375a39783706276818671a051a84176206120))).map Grid.toRows)
private def box27641_10_gram45_run32 : Option (Grid 12) := box27641_10_gram45_run32Rows.map Grid.ofRows
private theorem box27641_10_gram45_run32_eq : (box27641_10_gram45_run0.bind (run row27641Orientation.signs 13 0xa097a987709597a375a39783706276818671a051a84176206120)) = box27641_10_gram45_run32 := by decide +kernel

private theorem box27641_10_gram45_run : box27641_10_gram44_left.bind (run row27641Orientation.signs 45 0xa097a987709597a375a39783706276818671a051a8417620612075a973a971a970a997a8a3987398a897a987a18771a560947193706286919781a841a34140317621612075a97598739860948493819371934391509197819031) = box27641_10_gram45_run32 :=
  run_from_eq row27641Orientation.signs 32 13 0xa097a987709597a375a39783706276818671a051a8417620612075a973a971a970a997a8a3987398a897a987a18771a560947193706286919781a841a34140317621612075a97598739860948493819371934391509197819031 box27641_10_gram45_run0_eq (box27641_10_gram45_run32_eq)

def box27641_10_gram45 : Tree 12 := .close 45 0xa097a987709597a375a39783706276818671a051a8417620612075a973a971a970a997a8a3987398a897a987a18771a560947193706286919781a841a34140317621612075a97598739860948493819371934391509197819031
private theorem box27641_10_gram45_checked : box27641_10_gram45.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram45_run (by decide +kernel)

private def box27641_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram44_right.bind (run row27641Orientation.signs 32 0xb2a992a8a29882a7a897a987a28792b6ba95a2b39781b2618261a841a341b2319231849097802180a9409230823086b9b195a0956194a1848493819371937083804396b1439150919031))).map Grid.toRows)
private def box27641_10_gram46_run0 : Option (Grid 12) := box27641_10_gram46_run0Rows.map Grid.ofRows
private theorem box27641_10_gram46_run0_eq : (box27641_10_gram44_right.bind (run row27641Orientation.signs 32 0xb2a992a8a29882a7a897a987a28792b6ba95a2b39781b2618261a841a341b2319231849097802180a9409230823086b9b195a0956194a1848493819371937083804396b1439150919031)) = box27641_10_gram46_run0 := by decide +kernel

private def box27641_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram46_run0.bind (run row27641Orientation.signs 5 0xb2a992a8a29882a7a897))).map Grid.toRows)
private def box27641_10_gram46_run32 : Option (Grid 12) := box27641_10_gram46_run32Rows.map Grid.ofRows
private theorem box27641_10_gram46_run32_eq : (box27641_10_gram46_run0.bind (run row27641Orientation.signs 5 0xb2a992a8a29882a7a897)) = box27641_10_gram46_run32 := by decide +kernel

private theorem box27641_10_gram46_run : box27641_10_gram44_right.bind (run row27641Orientation.signs 37 0xb2a992a8a29882a7a897a987a28792b6ba95a2b39781b2618261a841a341b2319231849097802180a9409230823086b9b195a0956194a1848493819371937083804396b1439150919031) = box27641_10_gram46_run32 :=
  run_from_eq row27641Orientation.signs 32 5 0xb2a992a8a29882a7a897a987a28792b6ba95a2b39781b2618261a841a341b2319231849097802180a9409230823086b9b195a0956194a1848493819371937083804396b1439150919031 box27641_10_gram46_run0_eq (box27641_10_gram46_run32_eq)

def box27641_10_gram46 : Tree 12 := .close 37 0xb2a992a8a29882a7a897a987a28792b6ba95a2b39781b2618261a841a341b2319231849097802180a9409230823086b9b195a0956194a1848493819371937083804396b1439150919031
private theorem box27641_10_gram46_checked : box27641_10_gram46.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram46_run (by decide +kernel)

def box27641_10_gram44 : Tree 12 := .split 19 0x71937398a89771a5321075a997a8a051a841216086b97598ba95b895a1958593509160212160 1 9 (148489460506006) box27641_10_gram45 box27641_10_gram46
private theorem box27641_10_gram44_checked : box27641_10_gram44.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram44_run box27641_10_gram44_left_eq box27641_10_gram44_right_eq box27641_10_gram45_checked box27641_10_gram46_checked

private def box27641_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram43_right.bind (run row27641Orientation.signs 22 0x938797a573957593975375a97398978171a5a1937193978375a997a8a38771a57395a84175a97598a1958593))).map Grid.toRows)
private def box27641_10_gram47_run0 : Option (Grid 12) := box27641_10_gram47_run0Rows.map Grid.ofRows
private theorem box27641_10_gram47_run0_eq : (box27641_10_gram43_right.bind (run row27641Orientation.signs 22 0x938797a573957593975375a97398978171a5a1937193978375a997a8a38771a57395a84175a97598a1958593)) = box27641_10_gram47_run0 := by decide +kernel

private theorem box27641_10_gram47_run : box27641_10_gram43_right.bind (run row27641Orientation.signs 22 0x938797a573957593975375a97398978171a5a1937193978375a997a8a38771a57395a84175a97598a1958593) = box27641_10_gram47_run0 :=
  box27641_10_gram47_run0_eq

def box27641_10_gram47 : Tree 12 := .close 22 0x938797a573957593975375a97398978171a5a1937193978375a997a8a38771a57395a84175a97598a1958593
private theorem box27641_10_gram47_checked : box27641_10_gram47.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram47_run (by decide +kernel)

def box27641_10_gram43 : Tree 12 := .split 12 0x739897a8a8976094403197a84381a841a341819343919031 5 9 (-44444821339714) box27641_10_gram44 box27641_10_gram47
private theorem box27641_10_gram43_checked : box27641_10_gram43.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram43_run box27641_10_gram43_left_eq box27641_10_gram43_right_eq box27641_10_gram44_checked box27641_10_gram47_checked

private def box27641_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram42_right.bind (run row27641Orientation.signs 32 0xa287a295926565b352b3928363b2635232b1b26182615261a84184902180a940823063206120b210321086b960948193915396b165b14081a0519531b031803184902180823053105210b195a195b095819380938043b8914391509195319031))).map Grid.toRows)
private def box27641_10_gram48_run0 : Option (Grid 12) := box27641_10_gram48_run0Rows.map Grid.ofRows
private theorem box27641_10_gram48_run0_eq : (box27641_10_gram42_right.bind (run row27641Orientation.signs 32 0xa287a295926565b352b3928363b2635232b1b26182615261a84184902180a940823063206120b210321086b960948193915396b165b14081a0519531b031803184902180823053105210b195a195b095819380938043b8914391509195319031)) = box27641_10_gram48_run0 := by decide +kernel

private def box27641_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram48_run0.bind (run row27641Orientation.signs 16 0xa287a295926565b352b3928363b2635232b1b26182615261a84184902180a940))).map Grid.toRows)
private def box27641_10_gram48_run32 : Option (Grid 12) := box27641_10_gram48_run32Rows.map Grid.ofRows
private theorem box27641_10_gram48_run32_eq : (box27641_10_gram48_run0.bind (run row27641Orientation.signs 16 0xa287a295926565b352b3928363b2635232b1b26182615261a84184902180a940)) = box27641_10_gram48_run32 := by decide +kernel

private theorem box27641_10_gram48_run : box27641_10_gram42_right.bind (run row27641Orientation.signs 48 0xa287a295926565b352b3928363b2635232b1b26182615261a84184902180a940823063206120b210321086b960948193915396b165b14081a0519531b031803184902180823053105210b195a195b095819380938043b8914391509195319031) = box27641_10_gram48_run32 :=
  run_from_eq row27641Orientation.signs 32 16 0xa287a295926565b352b3928363b2635232b1b26182615261a84184902180a940823063206120b210321086b960948193915396b165b14081a0519531b031803184902180823053105210b195a195b095819380938043b8914391509195319031 box27641_10_gram48_run0_eq (box27641_10_gram48_run32_eq)

def box27641_10_gram48 : Tree 12 := .close 48 0xa287a295926565b352b3928363b2635232b1b26182615261a84184902180a940823063206120b210321086b960948193915396b165b14081a0519531b031803184902180823053105210b195a195b095819380938043b8914391509195319031
private theorem box27641_10_gram48_checked : box27641_10_gram48.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram48_run (by decide +kernel)

def box27641_10_gram42 : Tree 12 := .split 2 0xa1953210 1 9 (167501189343929) box27641_10_gram43 box27641_10_gram48
private theorem box27641_10_gram42_checked : box27641_10_gram42.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram42_run box27641_10_gram42_left_eq box27641_10_gram42_right_eq box27641_10_gram43_checked box27641_10_gram48_checked

def box27641_10_gram38 : Tree 12 := .split 3 0x2160609496b1 5 9 (-64483923815178) box27641_10_gram39 box27641_10_gram42
theorem box27641_10_gram38_checked : box27641_10_gram38.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram38_run box27641_10_gram38_left_eq box27641_10_gram38_right_eq box27641_10_gram39_checked box27641_10_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
