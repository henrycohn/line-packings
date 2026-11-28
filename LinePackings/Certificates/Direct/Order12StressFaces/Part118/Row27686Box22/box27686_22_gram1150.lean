module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram1150_run : box27686_22_gram1149_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1149_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1149_left

private def box27686_22_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1149_left 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1150_left : Option (Grid 12) := box27686_22_gram1150_leftRows.map Grid.ofRows
private theorem box27686_22_gram1150_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1149_left 0 0 1 7 (-36904747009045) false = box27686_22_gram1150_left := by decide +kernel

private def box27686_22_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1149_left 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1150_right : Option (Grid 12) := box27686_22_gram1150_rightRows.map Grid.ofRows
private theorem box27686_22_gram1150_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1149_left 0 0 1 7 (-36904747009045) true = box27686_22_gram1150_right := by decide +kernel

private def box27686_22_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1150_left.bind (run row27686Orientation.signs 9 0x914363724371327043a7a072a471a3717031))).map Grid.toRows)
private def box27686_22_gram1151_run0 : Option (Grid 12) := box27686_22_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1151_run0_eq : (box27686_22_gram1150_left.bind (run row27686Orientation.signs 9 0x914363724371327043a7a072a471a3717031)) = box27686_22_gram1151_run0 := by decide +kernel

private theorem box27686_22_gram1151_run : box27686_22_gram1150_left.bind (run row27686Orientation.signs 9 0x914363724371327043a7a072a471a3717031) = box27686_22_gram1151_run0 :=
  box27686_22_gram1151_run0_eq

private def box27686_22_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1151_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1151_left : Option (Grid 12) := box27686_22_gram1151_leftRows.map Grid.ofRows
private theorem box27686_22_gram1151_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1151_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1151_left := by decide +kernel

private def box27686_22_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1151_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1151_right : Option (Grid 12) := box27686_22_gram1151_rightRows.map Grid.ofRows
private theorem box27686_22_gram1151_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1151_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1151_right := by decide +kernel

private def box27686_22_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1151_left.bind (run row27686Orientation.signs 21 0x81939174978387a18193984084a15341527381738073637287a15471537184a78173765387a175a1a471))).map Grid.toRows)
private def box27686_22_gram1152_run0 : Option (Grid 12) := box27686_22_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1152_run0_eq : (box27686_22_gram1151_left.bind (run row27686Orientation.signs 21 0x81939174978387a18193984084a15341527381738073637287a15471537184a78173765387a175a1a471)) = box27686_22_gram1152_run0 := by decide +kernel

private theorem box27686_22_gram1152_run : box27686_22_gram1151_left.bind (run row27686Orientation.signs 21 0x81939174978387a18193984084a15341527381738073637287a15471537184a78173765387a175a1a471) = box27686_22_gram1152_run0 :=
  box27686_22_gram1152_run0_eq

private def box27686_22_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1152_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1152_left : Option (Grid 12) := box27686_22_gram1152_leftRows.map Grid.ofRows
private theorem box27686_22_gram1152_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1152_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1152_left := by decide +kernel

private def box27686_22_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1152_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1152_right : Option (Grid 12) := box27686_22_gram1152_rightRows.map Grid.ofRows
private theorem box27686_22_gram1152_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1152_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1152_right := by decide +kernel

private def box27686_22_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1152_left.bind (run row27686Orientation.signs 29 0x826186b996b861759671973186217621984061a591749783827321738073a6537653635287a1847140313270849352738173a371537143717031))).map Grid.toRows)
private def box27686_22_gram1153_run0 : Option (Grid 12) := box27686_22_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1153_run0_eq : (box27686_22_gram1152_left.bind (run row27686Orientation.signs 29 0x826186b996b861759671973186217621984061a591749783827321738073a6537653635287a1847140313270849352738173a371537143717031)) = box27686_22_gram1153_run0 := by decide +kernel

private theorem box27686_22_gram1153_run : box27686_22_gram1152_left.bind (run row27686Orientation.signs 29 0x826186b996b861759671973186217621984061a591749783827321738073a6537653635287a1847140313270849352738173a371537143717031) = box27686_22_gram1153_run0 :=
  box27686_22_gram1153_run0_eq

def box27686_22_gram1153 : Tree 12 := .close 29 0x826186b996b861759671973186217621984061a591749783827321738073a6537653635287a1847140313270849352738173a371537143717031
private theorem box27686_22_gram1153_checked : box27686_22_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1152_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1153_run (by decide +kernel)

private def box27686_22_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1152_right.bind (run row27686Orientation.signs 32 0x856286718261762186b996b861758193827387a19671973186217621984061a591748193978382735273917321738073a653635287a1847185415341403132709174849381939783527376539143635287a1a371437170313270))).map Grid.toRows)
private def box27686_22_gram1154_run0 : Option (Grid 12) := box27686_22_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1154_run0_eq : (box27686_22_gram1152_right.bind (run row27686Orientation.signs 32 0x856286718261762186b996b861758193827387a19671973186217621984061a591748193978382735273917321738073a653635287a1847185415341403132709174849381939783527376539143635287a1a371437170313270)) = box27686_22_gram1154_run0 := by decide +kernel

private def box27686_22_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1154_run0.bind (run row27686Orientation.signs 13 0x856286718261762186b996b861758193827387a1967197318621))).map Grid.toRows)
private def box27686_22_gram1154_run32 : Option (Grid 12) := box27686_22_gram1154_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1154_run32_eq : (box27686_22_gram1154_run0.bind (run row27686Orientation.signs 13 0x856286718261762186b996b861758193827387a1967197318621)) = box27686_22_gram1154_run32 := by decide +kernel

private theorem box27686_22_gram1154_run : box27686_22_gram1152_right.bind (run row27686Orientation.signs 45 0x856286718261762186b996b861758193827387a19671973186217621984061a591748193978382735273917321738073a653635287a1847185415341403132709174849381939783527376539143635287a1a371437170313270) = box27686_22_gram1154_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x856286718261762186b996b861758193827387a19671973186217621984061a591748193978382735273917321738073a653635287a1847185415341403132709174849381939783527376539143635287a1a371437170313270 box27686_22_gram1154_run0_eq (box27686_22_gram1154_run32_eq)

def box27686_22_gram1154 : Tree 12 := .close 45 0x856286718261762186b996b861758193827387a19671973186217621984061a591748193978382735273917321738073a653635287a1847185415341403132709174849381939783527376539143635287a1a371437170313270
private theorem box27686_22_gram1154_checked : box27686_22_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1152_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1154_run (by decide +kernel)

def box27686_22_gram1152 : Tree 12 := .split 21 0x81939174978387a18193984084a15341527381738073637287a15471537184a78173765387a175a1a471 3 7 (71751657061631) box27686_22_gram1153 box27686_22_gram1154
private theorem box27686_22_gram1152_checked : box27686_22_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1151_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1152_run box27686_22_gram1152_left_eq box27686_22_gram1152_right_eq box27686_22_gram1153_checked box27686_22_gram1154_checked

private def box27686_22_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1151_right.bind (run row27686Orientation.signs 20 0x9840807387a18193984084a080739143637287a15471403184a743a787a3a073765375a1a471a371))).map Grid.toRows)
private def box27686_22_gram1155_run0 : Option (Grid 12) := box27686_22_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1155_run0_eq : (box27686_22_gram1151_right.bind (run row27686Orientation.signs 20 0x9840807387a18193984084a080739143637287a15471403184a743a787a3a073765375a1a471a371)) = box27686_22_gram1155_run0 := by decide +kernel

private theorem box27686_22_gram1155_run : box27686_22_gram1151_right.bind (run row27686Orientation.signs 20 0x9840807387a18193984084a080739143637287a15471403184a743a787a3a073765375a1a471a371) = box27686_22_gram1155_run0 :=
  box27686_22_gram1155_run0_eq

private def box27686_22_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1155_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1155_left : Option (Grid 12) := box27686_22_gram1155_leftRows.map Grid.ofRows
private theorem box27686_22_gram1155_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1155_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1155_left := by decide +kernel

private def box27686_22_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1155_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1155_right : Option (Grid 12) := box27686_22_gram1155_rightRows.map Grid.ofRows
private theorem box27686_22_gram1155_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1155_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1155_right := by decide +kernel

private def box27686_22_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1155_left.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b8617587a19671973186217621984061a5849397838273817321738073a65376539143635287a184a15341327052738173a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1156_run0 : Option (Grid 12) := box27686_22_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1156_run0_eq : (box27686_22_gram1155_left.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b8617587a19671973186217621984061a5849397838273817321738073a65376539143635287a184a15341327052738173a3715371437170313270)) = box27686_22_gram1156_run0 := by decide +kernel

private def box27686_22_gram1156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1156_run0.bind (run row27686Orientation.signs 3 0x98b696718671))).map Grid.toRows)
private def box27686_22_gram1156_run32 : Option (Grid 12) := box27686_22_gram1156_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1156_run32_eq : (box27686_22_gram1156_run0.bind (run row27686Orientation.signs 3 0x98b696718671)) = box27686_22_gram1156_run32 := by decide +kernel

private theorem box27686_22_gram1156_run : box27686_22_gram1155_left.bind (run row27686Orientation.signs 35 0x98b696718671762186b996b8617587a19671973186217621984061a5849397838273817321738073a65376539143635287a184a15341327052738173a3715371437170313270) = box27686_22_gram1156_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b696718671762186b996b8617587a19671973186217621984061a5849397838273817321738073a65376539143635287a184a15341327052738173a3715371437170313270 box27686_22_gram1156_run0_eq (box27686_22_gram1156_run32_eq)

def box27686_22_gram1156 : Tree 12 := .close 35 0x98b696718671762186b996b8617587a19671973186217621984061a5849397838273817321738073a65376539143635287a184a15341327052738173a3715371437170313270
private theorem box27686_22_gram1156_checked : box27686_22_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1155_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1156_run (by decide +kernel)

private def box27686_22_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1155_right.bind (run row27686Orientation.signs 32 0x98b6967186717621984096b8617597838073975387a18471954186217621984061a584938193827321738073a65376539143635287a184a140313270984043a78493819352739143a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1157_run0 : Option (Grid 12) := box27686_22_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1157_run0_eq : (box27686_22_gram1155_right.bind (run row27686Orientation.signs 32 0x98b6967186717621984096b8617597838073975387a18471954186217621984061a584938193827321738073a65376539143635287a184a140313270984043a78493819352739143a3715371437170313270)) = box27686_22_gram1157_run0 := by decide +kernel

private def box27686_22_gram1157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1157_run0.bind (run row27686Orientation.signs 9 0x98b6967186717621984096b8617597838073))).map Grid.toRows)
private def box27686_22_gram1157_run32 : Option (Grid 12) := box27686_22_gram1157_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1157_run32_eq : (box27686_22_gram1157_run0.bind (run row27686Orientation.signs 9 0x98b6967186717621984096b8617597838073)) = box27686_22_gram1157_run32 := by decide +kernel

private theorem box27686_22_gram1157_run : box27686_22_gram1155_right.bind (run row27686Orientation.signs 41 0x98b6967186717621984096b8617597838073975387a18471954186217621984061a584938193827321738073a65376539143635287a184a140313270984043a78493819352739143a3715371437170313270) = box27686_22_gram1157_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b6967186717621984096b8617597838073975387a18471954186217621984061a584938193827321738073a65376539143635287a184a140313270984043a78493819352739143a3715371437170313270 box27686_22_gram1157_run0_eq (box27686_22_gram1157_run32_eq)

def box27686_22_gram1157 : Tree 12 := .close 41 0x98b6967186717621984096b8617597838073975387a18471954186217621984061a584938193827321738073a65376539143635287a184a140313270984043a78493819352739143a3715371437170313270
private theorem box27686_22_gram1157_checked : box27686_22_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1155_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1157_run (by decide +kernel)

def box27686_22_gram1155 : Tree 12 := .split 20 0x9840807387a18193984084a080739143637287a15471403184a743a787a3a073765375a1a471a371 3 7 (71751657061631) box27686_22_gram1156 box27686_22_gram1157
private theorem box27686_22_gram1155_checked : box27686_22_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1151_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1155_run box27686_22_gram1155_left_eq box27686_22_gram1155_right_eq box27686_22_gram1156_checked box27686_22_gram1157_checked

def box27686_22_gram1151 : Tree 12 := .split 9 0x914363724371327043a7a072a471a3717031 1 10 (105357406632722) box27686_22_gram1152 box27686_22_gram1155
private theorem box27686_22_gram1151_checked : box27686_22_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1150_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1151_run box27686_22_gram1151_left_eq box27686_22_gram1151_right_eq box27686_22_gram1152_checked box27686_22_gram1155_checked

private def box27686_22_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1150_right.bind (run row27686Orientation.signs 9 0x8173217387a15371327087a375a1a3717031))).map Grid.toRows)
private def box27686_22_gram1158_run0 : Option (Grid 12) := box27686_22_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1158_run0_eq : (box27686_22_gram1150_right.bind (run row27686Orientation.signs 9 0x8173217387a15371327087a375a1a3717031)) = box27686_22_gram1158_run0 := by decide +kernel

private theorem box27686_22_gram1158_run : box27686_22_gram1150_right.bind (run row27686Orientation.signs 9 0x8173217387a15371327087a375a1a3717031) = box27686_22_gram1158_run0 :=
  box27686_22_gram1158_run0_eq

private def box27686_22_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1158_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1158_left : Option (Grid 12) := box27686_22_gram1158_leftRows.map Grid.ofRows
private theorem box27686_22_gram1158_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1158_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1158_left := by decide +kernel

private def box27686_22_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1158_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1158_right : Option (Grid 12) := box27686_22_gram1158_rightRows.map Grid.ofRows
private theorem box27686_22_gram1158_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1158_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1158_right := by decide +kernel

private def box27686_22_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1158_left.bind (run row27686Orientation.signs 32 0x6175817387a184a176216175817387a17621617576216175817321737621321021734051321084a761a521735073a6537653635287a1547153716320321043a7527381732173607287a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_22_gram1159_run0 : Option (Grid 12) := box27686_22_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1159_run0_eq : (box27686_22_gram1158_left.bind (run row27686Orientation.signs 32 0x6175817387a184a176216175817387a17621617576216175817321737621321021734051321084a761a521735073a6537653635287a1547153716320321043a7527381732173607287a175a154a1a471a3713210)) = box27686_22_gram1159_run0 := by decide +kernel

private def box27686_22_gram1159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1159_run0.bind (run row27686Orientation.signs 10 0x6175817387a184a176216175817387a176216175))).map Grid.toRows)
private def box27686_22_gram1159_run32 : Option (Grid 12) := box27686_22_gram1159_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1159_run32_eq : (box27686_22_gram1159_run0.bind (run row27686Orientation.signs 10 0x6175817387a184a176216175817387a176216175)) = box27686_22_gram1159_run32 := by decide +kernel

private theorem box27686_22_gram1159_run : box27686_22_gram1158_left.bind (run row27686Orientation.signs 42 0x6175817387a184a176216175817387a17621617576216175817321737621321021734051321084a761a521735073a6537653635287a1547153716320321043a7527381732173607287a175a154a1a471a3713210) = box27686_22_gram1159_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6175817387a184a176216175817387a17621617576216175817321737621321021734051321084a761a521735073a6537653635287a1547153716320321043a7527381732173607287a175a154a1a471a3713210 box27686_22_gram1159_run0_eq (box27686_22_gram1159_run32_eq)

private def box27686_22_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1159_run32 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1159_left : Option (Grid 12) := box27686_22_gram1159_leftRows.map Grid.ofRows
private theorem box27686_22_gram1159_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1159_run32 0 0 3 7 (71751657061631) false = box27686_22_gram1159_left := by decide +kernel

private def box27686_22_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1159_run32 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1159_right : Option (Grid 12) := box27686_22_gram1159_rightRows.map Grid.ofRows
private theorem box27686_22_gram1159_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1159_run32 0 0 3 7 (71751657061631) true = box27686_22_gram1159_right := by decide +kernel

private def box27686_22_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1159_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b861a561759783217387a184a1a6818671762198403210a6856175857381732173807387a184a140517621213032108173217350737031))).map Grid.toRows)
private def box27686_22_gram1160_run0 : Option (Grid 12) := box27686_22_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1160_run0_eq : (box27686_22_gram1159_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b861a561759783217387a184a1a6818671762198403210a6856175857381732173807387a184a140517621213032108173217350737031)) = box27686_22_gram1160_run0 := by decide +kernel

private def box27686_22_gram1160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1160_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_22_gram1160_run32 : Option (Grid 12) := box27686_22_gram1160_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1160_run32_eq : (box27686_22_gram1160_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_22_gram1160_run32 := by decide +kernel

private theorem box27686_22_gram1160_run : box27686_22_gram1159_left.bind (run row27686Orientation.signs 35 0x86b996b898b6967186717621984096b861a561759783217387a184a1a6818671762198403210a6856175857381732173807387a184a140517621213032108173217350737031) = box27686_22_gram1160_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b6967186717621984096b861a561759783217387a184a1a6818671762198403210a6856175857381732173807387a184a140517621213032108173217350737031 box27686_22_gram1160_run0_eq (box27686_22_gram1160_run32_eq)

def box27686_22_gram1160 : Tree 12 := .close 35 0x86b996b898b6967186717621984096b861a561759783217387a184a1a6818671762198403210a6856175857381732173807387a184a140517621213032108173217350737031
private theorem box27686_22_gram1160_checked : box27686_22_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1159_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1160_run (by decide +kernel)

private def box27686_22_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1159_right.bind (run row27686Orientation.signs 32 0x8053856286718261762186b996b898b661a5617582735273217387a1a6819671867176219840321096b8a6856175978385738173217380739753914387a184a186714051954176213270984043a761758173217380735073914387a1a3715371437170317621))).map Grid.toRows)
private def box27686_22_gram1161_run0 : Option (Grid 12) := box27686_22_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1161_run0_eq : (box27686_22_gram1159_right.bind (run row27686Orientation.signs 32 0x8053856286718261762186b996b898b661a5617582735273217387a1a6819671867176219840321096b8a6856175978385738173217380739753914387a184a186714051954176213270984043a761758173217380735073914387a1a3715371437170317621)) = box27686_22_gram1161_run0 := by decide +kernel

private def box27686_22_gram1161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1161_run0.bind (run row27686Orientation.signs 19 0x8053856286718261762186b996b898b661a5617582735273217387a1a6819671867176219840))).map Grid.toRows)
private def box27686_22_gram1161_run32 : Option (Grid 12) := box27686_22_gram1161_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1161_run32_eq : (box27686_22_gram1161_run0.bind (run row27686Orientation.signs 19 0x8053856286718261762186b996b898b661a5617582735273217387a1a6819671867176219840)) = box27686_22_gram1161_run32 := by decide +kernel

private theorem box27686_22_gram1161_run : box27686_22_gram1159_right.bind (run row27686Orientation.signs 51 0x8053856286718261762186b996b898b661a5617582735273217387a1a6819671867176219840321096b8a6856175978385738173217380739753914387a184a186714051954176213270984043a761758173217380735073914387a1a3715371437170317621) = box27686_22_gram1161_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x8053856286718261762186b996b898b661a5617582735273217387a1a6819671867176219840321096b8a6856175978385738173217380739753914387a184a186714051954176213270984043a761758173217380735073914387a1a3715371437170317621 box27686_22_gram1161_run0_eq (box27686_22_gram1161_run32_eq)

def box27686_22_gram1161 : Tree 12 := .close 51 0x8053856286718261762186b996b898b661a5617582735273217387a1a6819671867176219840321096b8a6856175978385738173217380739753914387a184a186714051954176213270984043a761758173217380735073914387a1a3715371437170317621
private theorem box27686_22_gram1161_checked : box27686_22_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1159_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1161_run (by decide +kernel)

def box27686_22_gram1159 : Tree 12 := .split 42 0x6175817387a184a176216175817387a17621617576216175817321737621321021734051321084a761a521735073a6537653635287a1547153716320321043a7527381732173607287a175a154a1a471a3713210 3 7 (71751657061631) box27686_22_gram1160 box27686_22_gram1161
private theorem box27686_22_gram1159_checked : box27686_22_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1158_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1159_run box27686_22_gram1159_left_eq box27686_22_gram1159_right_eq box27686_22_gram1160_checked box27686_22_gram1161_checked

private def box27686_22_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1158_right.bind (run row27686Orientation.signs 25 0x817387a1817387a184a78173635287a1527381737653635287a1537163203210527381732173607287a175a154a1a4713210))).map Grid.toRows)
private def box27686_22_gram1162_run0 : Option (Grid 12) := box27686_22_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1162_run0_eq : (box27686_22_gram1158_right.bind (run row27686Orientation.signs 25 0x817387a1817387a184a78173635287a1527381737653635287a1537163203210527381732173607287a175a154a1a4713210)) = box27686_22_gram1162_run0 := by decide +kernel

private theorem box27686_22_gram1162_run : box27686_22_gram1158_right.bind (run row27686Orientation.signs 25 0x817387a1817387a184a78173635287a1527381737653635287a1537163203210527381732173607287a175a154a1a4713210) = box27686_22_gram1162_run0 :=
  box27686_22_gram1162_run0_eq

private def box27686_22_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1162_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1162_left : Option (Grid 12) := box27686_22_gram1162_leftRows.map Grid.ofRows
private theorem box27686_22_gram1162_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1162_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1162_left := by decide +kernel

private def box27686_22_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1162_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1162_right : Option (Grid 12) := box27686_22_gram1162_rightRows.map Grid.ofRows
private theorem box27686_22_gram1162_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1162_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1162_right := by decide +kernel

private def box27686_22_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1162_left.bind (run row27686Orientation.signs 32 0x8641649086b996b898b664a561756081a6719671867164717621984096b8617597838173217380739753605287a184a195418621762198403210617582735273817321738073914387a184a15031403176212130321043a761a5817321735073a653a37153717031))).map Grid.toRows)
private def box27686_22_gram1163_run0 : Option (Grid 12) := box27686_22_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1163_run0_eq : (box27686_22_gram1162_left.bind (run row27686Orientation.signs 32 0x8641649086b996b898b664a561756081a6719671867164717621984096b8617597838173217380739753605287a184a195418621762198403210617582735273817321738073914387a184a15031403176212130321043a761a5817321735073a653a37153717031)) = box27686_22_gram1163_run0 := by decide +kernel

private def box27686_22_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1163_run0.bind (run row27686Orientation.signs 20 0x8641649086b996b898b664a561756081a6719671867164717621984096b861759783817321738073))).map Grid.toRows)
private def box27686_22_gram1163_run32 : Option (Grid 12) := box27686_22_gram1163_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1163_run32_eq : (box27686_22_gram1163_run0.bind (run row27686Orientation.signs 20 0x8641649086b996b898b664a561756081a6719671867164717621984096b861759783817321738073)) = box27686_22_gram1163_run32 := by decide +kernel

private theorem box27686_22_gram1163_run : box27686_22_gram1162_left.bind (run row27686Orientation.signs 52 0x8641649086b996b898b664a561756081a6719671867164717621984096b8617597838173217380739753605287a184a195418621762198403210617582735273817321738073914387a184a15031403176212130321043a761a5817321735073a653a37153717031) = box27686_22_gram1163_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8641649086b996b898b664a561756081a6719671867164717621984096b8617597838173217380739753605287a184a195418621762198403210617582735273817321738073914387a184a15031403176212130321043a761a5817321735073a653a37153717031 box27686_22_gram1163_run0_eq (box27686_22_gram1163_run32_eq)

def box27686_22_gram1163 : Tree 12 := .close 52 0x8641649086b996b898b664a561756081a6719671867164717621984096b8617597838173217380739753605287a184a195418621762198403210617582735273817321738073914387a184a15031403176212130321043a761a5817321735073a653a37153717031
private theorem box27686_22_gram1163_checked : box27686_22_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1162_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1163_run (by decide +kernel)

private def box27686_22_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1162_right.bind (run row27686Orientation.signs 32 0x86416431649086b963b996b8b39898b6617584a160819671867164717621984096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a140317621327043a761a581732173a653607287a1a37143717031))).map Grid.toRows)
private def box27686_22_gram1164_run0 : Option (Grid 12) := box27686_22_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1164_run0_eq : (box27686_22_gram1162_right.bind (run row27686Orientation.signs 32 0x86416431649086b963b996b8b39898b6617584a160819671867164717621984096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a140317621327043a761a581732173a653607287a1a37143717031)) = box27686_22_gram1164_run0 := by decide +kernel

private def box27686_22_gram1164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1164_run0.bind (run row27686Orientation.signs 18 0x86416431649086b963b996b8b39898b6617584a160819671867164717621984096b86175))).map Grid.toRows)
private def box27686_22_gram1164_run32 : Option (Grid 12) := box27686_22_gram1164_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1164_run32_eq : (box27686_22_gram1164_run0.bind (run row27686Orientation.signs 18 0x86416431649086b963b996b8b39898b6617584a160819671867164717621984096b86175)) = box27686_22_gram1164_run32 := by decide +kernel

private theorem box27686_22_gram1164_run : box27686_22_gram1162_right.bind (run row27686Orientation.signs 50 0x86416431649086b963b996b8b39898b6617584a160819671867164717621984096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a140317621327043a761a581732173a653607287a1a37143717031) = box27686_22_gram1164_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86416431649086b963b996b8b39898b6617584a160819671867164717621984096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a140317621327043a761a581732173a653607287a1a37143717031 box27686_22_gram1164_run0_eq (box27686_22_gram1164_run32_eq)

def box27686_22_gram1164 : Tree 12 := .close 50 0x86416431649086b963b996b8b39898b6617584a160819671867164717621984096b861759783817321738073975387a184a1867195417621984032106175817321738073914387a184a140317621327043a761a581732173a653607287a1a37143717031
private theorem box27686_22_gram1164_checked : box27686_22_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1162_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1164_run (by decide +kernel)

def box27686_22_gram1162 : Tree 12 := .split 25 0x817387a1817387a184a78173635287a1527381737653635287a1537163203210527381732173607287a175a154a1a4713210 3 7 (71751657061631) box27686_22_gram1163 box27686_22_gram1164
private theorem box27686_22_gram1162_checked : box27686_22_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1158_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1162_run box27686_22_gram1162_left_eq box27686_22_gram1162_right_eq box27686_22_gram1163_checked box27686_22_gram1164_checked

def box27686_22_gram1158 : Tree 12 := .split 9 0x8173217387a15371327087a375a1a3717031 1 10 (105357406632722) box27686_22_gram1159 box27686_22_gram1162
private theorem box27686_22_gram1158_checked : box27686_22_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1150_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1158_run box27686_22_gram1158_left_eq box27686_22_gram1158_right_eq box27686_22_gram1159_checked box27686_22_gram1162_checked

def box27686_22_gram1150 : Tree 12 := .split 0 0x0 1 7 (-36904747009045) box27686_22_gram1151 box27686_22_gram1158
theorem box27686_22_gram1150_checked : box27686_22_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1149_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1150_run box27686_22_gram1150_left_eq box27686_22_gram1150_right_eq box27686_22_gram1151_checked box27686_22_gram1158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
