module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_11_gram135_run : box18909_11_gram47_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram47_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram47_right

private def box18909_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram47_right 0 0 5 9 (31575348841848) false).map Grid.toRows)
private def box18909_11_gram135_left : Option (Grid 12) := box18909_11_gram135_leftRows.map Grid.ofRows
private theorem box18909_11_gram135_left_eq : splitChild? row18909Orientation.signs box18909_11_gram47_right 0 0 5 9 (31575348841848) false = box18909_11_gram135_left := by decide +kernel

private def box18909_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram47_right 0 0 5 9 (31575348841848) true).map Grid.toRows)
private def box18909_11_gram135_right : Option (Grid 12) := box18909_11_gram135_rightRows.map Grid.ofRows
private theorem box18909_11_gram135_right_eq : splitChild? row18909Orientation.signs box18909_11_gram47_right 0 0 5 9 (31575348841848) true = box18909_11_gram135_right := by decide +kernel

private def box18909_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram135_left.bind (run row18909Orientation.signs 5 0x50315391925391539351))).map Grid.toRows)
private def box18909_11_gram136_run0 : Option (Grid 12) := box18909_11_gram136_run0Rows.map Grid.ofRows
private theorem box18909_11_gram136_run0_eq : (box18909_11_gram135_left.bind (run row18909Orientation.signs 5 0x50315391925391539351)) = box18909_11_gram136_run0 := by decide +kernel

private theorem box18909_11_gram136_run : box18909_11_gram135_left.bind (run row18909Orientation.signs 5 0x50315391925391539351) = box18909_11_gram136_run0 :=
  box18909_11_gram136_run0_eq

private def box18909_11_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram136_run0 0 0 1 9 (103546756118252) false).map Grid.toRows)
private def box18909_11_gram136_left : Option (Grid 12) := box18909_11_gram136_leftRows.map Grid.ofRows
private theorem box18909_11_gram136_left_eq : splitChild? row18909Orientation.signs box18909_11_gram136_run0 0 0 1 9 (103546756118252) false = box18909_11_gram136_left := by decide +kernel

private def box18909_11_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram136_run0 0 0 1 9 (103546756118252) true).map Grid.toRows)
private def box18909_11_gram136_right : Option (Grid 12) := box18909_11_gram136_rightRows.map Grid.ofRows
private theorem box18909_11_gram136_right_eq : splitChild? row18909Orientation.signs box18909_11_gram136_run0 0 0 1 9 (103546756118252) true = box18909_11_gram136_right := by decide +kernel

private def box18909_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram136_left.bind (run row18909Orientation.signs 26 0x10636352615260526532659163913210619465936493619321536392435163902130321092532153609254915391439190519031))).map Grid.toRows)
private def box18909_11_gram137_run0 : Option (Grid 12) := box18909_11_gram137_run0Rows.map Grid.ofRows
private theorem box18909_11_gram137_run0_eq : (box18909_11_gram136_left.bind (run row18909Orientation.signs 26 0x10636352615260526532659163913210619465936493619321536392435163902130321092532153609254915391439190519031)) = box18909_11_gram137_run0 := by decide +kernel

private theorem box18909_11_gram137_run : box18909_11_gram136_left.bind (run row18909Orientation.signs 26 0x10636352615260526532659163913210619465936493619321536392435163902130321092532153609254915391439190519031) = box18909_11_gram137_run0 :=
  box18909_11_gram137_run0_eq

def box18909_11_gram137 : Tree 12 := .close 26 0x10636352615260526532659163913210619465936493619321536392435163902130321092532153609254915391439190519031
private theorem box18909_11_gram137_checked : box18909_11_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram136_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram137_run (by decide +kernel)

private def box18909_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram136_right.bind (run row18909Orientation.signs 2 0x95739351))).map Grid.toRows)
private def box18909_11_gram138_run0 : Option (Grid 12) := box18909_11_gram138_run0Rows.map Grid.ofRows
private theorem box18909_11_gram138_run0_eq : (box18909_11_gram136_right.bind (run row18909Orientation.signs 2 0x95739351)) = box18909_11_gram138_run0 := by decide +kernel

private theorem box18909_11_gram138_run : box18909_11_gram136_right.bind (run row18909Orientation.signs 2 0x95739351) = box18909_11_gram138_run0 :=
  box18909_11_gram138_run0_eq

def box18909_11_gram138 : Tree 12 := .close 2 0x95739351
private theorem box18909_11_gram138_checked : box18909_11_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram136_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram138_run (by decide +kernel)

def box18909_11_gram136 : Tree 12 := .split 5 0x50315391925391539351 1 9 (103546756118252) box18909_11_gram137 box18909_11_gram138
private theorem box18909_11_gram136_checked : box18909_11_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram135_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram136_run box18909_11_gram136_left_eq box18909_11_gram136_right_eq box18909_11_gram137_checked box18909_11_gram138_checked

private def box18909_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram135_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
private def box18909_11_gram139_run0 : Option (Grid 12) := box18909_11_gram139_run0Rows.map Grid.ofRows
private theorem box18909_11_gram139_run0_eq : (box18909_11_gram135_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_11_gram139_run0 := by decide +kernel

private theorem box18909_11_gram139_run : box18909_11_gram135_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_11_gram139_run0 :=
  box18909_11_gram139_run0_eq

private def box18909_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram139_run0 0 0 3 9 (-54265846955636) false).map Grid.toRows)
private def box18909_11_gram139_left : Option (Grid 12) := box18909_11_gram139_leftRows.map Grid.ofRows
private theorem box18909_11_gram139_left_eq : splitChild? row18909Orientation.signs box18909_11_gram139_run0 0 0 3 9 (-54265846955636) false = box18909_11_gram139_left := by decide +kernel

private def box18909_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram139_run0 0 0 3 9 (-54265846955636) true).map Grid.toRows)
private def box18909_11_gram139_right : Option (Grid 12) := box18909_11_gram139_rightRows.map Grid.ofRows
private theorem box18909_11_gram139_right_eq : splitChild? row18909Orientation.signs box18909_11_gram139_run0 0 0 3 9 (-54265846955636) true = box18909_11_gram139_right := by decide +kernel

private def box18909_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram139_left.bind (run row18909Orientation.signs 12 0x215321303210215321303210215353919153539193519153))).map Grid.toRows)
private def box18909_11_gram140_run0 : Option (Grid 12) := box18909_11_gram140_run0Rows.map Grid.ofRows
private theorem box18909_11_gram140_run0_eq : (box18909_11_gram139_left.bind (run row18909Orientation.signs 12 0x215321303210215321303210215353919153539193519153)) = box18909_11_gram140_run0 := by decide +kernel

private theorem box18909_11_gram140_run : box18909_11_gram139_left.bind (run row18909Orientation.signs 12 0x215321303210215321303210215353919153539193519153) = box18909_11_gram140_run0 :=
  box18909_11_gram140_run0_eq

private def box18909_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram140_run0 0 0 1 9 (108704644886057) false).map Grid.toRows)
private def box18909_11_gram140_left : Option (Grid 12) := box18909_11_gram140_leftRows.map Grid.ofRows
private theorem box18909_11_gram140_left_eq : splitChild? row18909Orientation.signs box18909_11_gram140_run0 0 0 1 9 (108704644886057) false = box18909_11_gram140_left := by decide +kernel

private def box18909_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram140_run0 0 0 1 9 (108704644886057) true).map Grid.toRows)
private def box18909_11_gram140_right : Option (Grid 12) := box18909_11_gram140_rightRows.map Grid.ofRows
private theorem box18909_11_gram140_right_eq : splitChild? row18909Orientation.signs box18909_11_gram140_run0 0 0 1 9 (108704644886057) true = box18909_11_gram140_right := by decide +kernel

private def box18909_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram140_left.bind (run row18909Orientation.signs 32 0x506265916051659461946453615265326391639032106194659364932153609263902130321092536092903121303210925321535391935143519051543150313210215354915391439121303210))).map Grid.toRows)
private def box18909_11_gram141_run0 : Option (Grid 12) := box18909_11_gram141_run0Rows.map Grid.ofRows
private theorem box18909_11_gram141_run0_eq : (box18909_11_gram140_left.bind (run row18909Orientation.signs 32 0x506265916051659461946453615265326391639032106194659364932153609263902130321092536092903121303210925321535391935143519051543150313210215354915391439121303210)) = box18909_11_gram141_run0 := by decide +kernel

private def box18909_11_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram141_run0.bind (run row18909Orientation.signs 7 0x5062659160516594619464536152))).map Grid.toRows)
private def box18909_11_gram141_run32 : Option (Grid 12) := box18909_11_gram141_run32Rows.map Grid.ofRows
private theorem box18909_11_gram141_run32_eq : (box18909_11_gram141_run0.bind (run row18909Orientation.signs 7 0x5062659160516594619464536152)) = box18909_11_gram141_run32 := by decide +kernel

private theorem box18909_11_gram141_run : box18909_11_gram140_left.bind (run row18909Orientation.signs 39 0x506265916051659461946453615265326391639032106194659364932153609263902130321092536092903121303210925321535391935143519051543150313210215354915391439121303210) = box18909_11_gram141_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x506265916051659461946453615265326391639032106194659364932153609263902130321092536092903121303210925321535391935143519051543150313210215354915391439121303210 box18909_11_gram141_run0_eq (box18909_11_gram141_run32_eq)

def box18909_11_gram141 : Tree 12 := .close 39 0x506265916051659461946453615265326391639032106194659364932153609263902130321092536092903121303210925321535391935143519051543150313210215354915391439121303210
private theorem box18909_11_gram141_checked : box18909_11_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram140_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram141_run (by decide +kernel)

private def box18909_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram140_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_11_gram142_run0 : Option (Grid 12) := box18909_11_gram142_run0Rows.map Grid.ofRows
private theorem box18909_11_gram142_run0_eq : (box18909_11_gram140_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_11_gram142_run0 := by decide +kernel

private theorem box18909_11_gram142_run : box18909_11_gram140_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_11_gram142_run0 :=
  box18909_11_gram142_run0_eq

def box18909_11_gram142 : Tree 12 := .close 1 0x9531
private theorem box18909_11_gram142_checked : box18909_11_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram140_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram142_run (by decide +kernel)

def box18909_11_gram140 : Tree 12 := .split 12 0x215321303210215321303210215353919153539193519153 1 9 (108704644886057) box18909_11_gram141 box18909_11_gram142
private theorem box18909_11_gram140_checked : box18909_11_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram139_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram140_run box18909_11_gram140_left_eq box18909_11_gram140_right_eq box18909_11_gram141_checked box18909_11_gram142_checked

private def box18909_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram139_right.bind (run row18909Orientation.signs 5 0x91747495439575915491))).map Grid.toRows)
private def box18909_11_gram143_run0 : Option (Grid 12) := box18909_11_gram143_run0Rows.map Grid.ofRows
private theorem box18909_11_gram143_run0_eq : (box18909_11_gram139_right.bind (run row18909Orientation.signs 5 0x91747495439575915491)) = box18909_11_gram143_run0 := by decide +kernel

private theorem box18909_11_gram143_run : box18909_11_gram139_right.bind (run row18909Orientation.signs 5 0x91747495439575915491) = box18909_11_gram143_run0 :=
  box18909_11_gram143_run0_eq

private def box18909_11_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram143_run0 0 0 1 9 (109022856949557) false).map Grid.toRows)
private def box18909_11_gram143_left : Option (Grid 12) := box18909_11_gram143_leftRows.map Grid.ofRows
private theorem box18909_11_gram143_left_eq : splitChild? row18909Orientation.signs box18909_11_gram143_run0 0 0 1 9 (109022856949557) false = box18909_11_gram143_left := by decide +kernel

private def box18909_11_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram143_run0 0 0 1 9 (109022856949557) true).map Grid.toRows)
private def box18909_11_gram143_right : Option (Grid 12) := box18909_11_gram143_rightRows.map Grid.ofRows
private theorem box18909_11_gram143_right_eq : splitChild? row18909Orientation.signs box18909_11_gram143_run0 0 0 1 9 (109022856949557) true = box18909_11_gram143_right := by decide +kernel

private def box18909_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram143_left.bind (run row18909Orientation.signs 4 0x9253215353914391))).map Grid.toRows)
private def box18909_11_gram144_run0 : Option (Grid 12) := box18909_11_gram144_run0Rows.map Grid.ofRows
private theorem box18909_11_gram144_run0_eq : (box18909_11_gram143_left.bind (run row18909Orientation.signs 4 0x9253215353914391)) = box18909_11_gram144_run0 := by decide +kernel

private theorem box18909_11_gram144_run : box18909_11_gram143_left.bind (run row18909Orientation.signs 4 0x9253215353914391) = box18909_11_gram144_run0 :=
  box18909_11_gram144_run0_eq

private def box18909_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram144_run0 0 0 5 9 (49211745691177) false).map Grid.toRows)
private def box18909_11_gram144_left : Option (Grid 12) := box18909_11_gram144_leftRows.map Grid.ofRows
private theorem box18909_11_gram144_left_eq : splitChild? row18909Orientation.signs box18909_11_gram144_run0 0 0 5 9 (49211745691177) false = box18909_11_gram144_left := by decide +kernel

private def box18909_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram144_run0 0 0 5 9 (49211745691177) true).map Grid.toRows)
private def box18909_11_gram144_right : Option (Grid 12) := box18909_11_gram144_rightRows.map Grid.ofRows
private theorem box18909_11_gram144_right_eq : splitChild? row18909Orientation.signs box18909_11_gram144_run0 0 0 5 9 (49211745691177) true = box18909_11_gram144_right := by decide +kernel

private def box18909_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram144_left.bind (run row18909Orientation.signs 32 0x21656594619421636453635261526532659163913210619465936493619321536392639021303210925321536092905150312130321043952153549153913210))).map Grid.toRows)
private def box18909_11_gram145_run0 : Option (Grid 12) := box18909_11_gram145_run0Rows.map Grid.ofRows
private theorem box18909_11_gram145_run0_eq : (box18909_11_gram144_left.bind (run row18909Orientation.signs 32 0x21656594619421636453635261526532659163913210619465936493619321536392639021303210925321536092905150312130321043952153549153913210)) = box18909_11_gram145_run0 := by decide +kernel

private theorem box18909_11_gram145_run : box18909_11_gram144_left.bind (run row18909Orientation.signs 32 0x21656594619421636453635261526532659163913210619465936493619321536392639021303210925321536092905150312130321043952153549153913210) = box18909_11_gram145_run0 :=
  box18909_11_gram145_run0_eq

def box18909_11_gram145 : Tree 12 := .close 32 0x21656594619421636453635261526532659163913210619465936493619321536392639021303210925321536092905150312130321043952153549153913210
private theorem box18909_11_gram145_checked : box18909_11_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram144_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram145_run (by decide +kernel)

private def box18909_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram144_right.bind (run row18909Orientation.signs 22 0x9165659461946453615265326391659461946453653263916194659364936392639032109253609254919051))).map Grid.toRows)
private def box18909_11_gram146_run0 : Option (Grid 12) := box18909_11_gram146_run0Rows.map Grid.ofRows
private theorem box18909_11_gram146_run0_eq : (box18909_11_gram144_right.bind (run row18909Orientation.signs 22 0x9165659461946453615265326391659461946453653263916194659364936392639032109253609254919051)) = box18909_11_gram146_run0 := by decide +kernel

private theorem box18909_11_gram146_run : box18909_11_gram144_right.bind (run row18909Orientation.signs 22 0x9165659461946453615265326391659461946453653263916194659364936392639032109253609254919051) = box18909_11_gram146_run0 :=
  box18909_11_gram146_run0_eq

def box18909_11_gram146 : Tree 12 := .close 22 0x9165659461946453615265326391659461946453653263916194659364936392639032109253609254919051
private theorem box18909_11_gram146_checked : box18909_11_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram144_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram146_run (by decide +kernel)

def box18909_11_gram144 : Tree 12 := .split 4 0x9253215353914391 5 9 (49211745691177) box18909_11_gram145 box18909_11_gram146
private theorem box18909_11_gram144_checked : box18909_11_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram143_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram144_run box18909_11_gram144_left_eq box18909_11_gram144_right_eq box18909_11_gram145_checked box18909_11_gram146_checked

private def box18909_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram143_right.bind (run row18909Orientation.signs 22 0x9541542042966493925363924031639032104395215360925471437190515031719492535491539193519531))).map Grid.toRows)
private def box18909_11_gram147_run0 : Option (Grid 12) := box18909_11_gram147_run0Rows.map Grid.ofRows
private theorem box18909_11_gram147_run0_eq : (box18909_11_gram143_right.bind (run row18909Orientation.signs 22 0x9541542042966493925363924031639032104395215360925471437190515031719492535491539193519531)) = box18909_11_gram147_run0 := by decide +kernel

private theorem box18909_11_gram147_run : box18909_11_gram143_right.bind (run row18909Orientation.signs 22 0x9541542042966493925363924031639032104395215360925471437190515031719492535491539193519531) = box18909_11_gram147_run0 :=
  box18909_11_gram147_run0_eq

def box18909_11_gram147 : Tree 12 := .close 22 0x9541542042966493925363924031639032104395215360925471437190515031719492535491539193519531
private theorem box18909_11_gram147_checked : box18909_11_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram143_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram147_run (by decide +kernel)

def box18909_11_gram143 : Tree 12 := .split 5 0x91747495439575915491 1 9 (109022856949557) box18909_11_gram144 box18909_11_gram147
private theorem box18909_11_gram143_checked : box18909_11_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram139_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram143_run box18909_11_gram143_left_eq box18909_11_gram143_right_eq box18909_11_gram144_checked box18909_11_gram147_checked

def box18909_11_gram139 : Tree 12 := .split 1 0x9174 3 9 (-54265846955636) box18909_11_gram140 box18909_11_gram143
private theorem box18909_11_gram139_checked : box18909_11_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram135_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram139_run box18909_11_gram139_left_eq box18909_11_gram139_right_eq box18909_11_gram140_checked box18909_11_gram143_checked

def box18909_11_gram135 : Tree 12 := .split 0 0x0 5 9 (31575348841848) box18909_11_gram136 box18909_11_gram139
theorem box18909_11_gram135_checked : box18909_11_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram135_run box18909_11_gram135_left_eq box18909_11_gram135_right_eq box18909_11_gram136_checked box18909_11_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
