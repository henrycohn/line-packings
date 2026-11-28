module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1288_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram1294_run0 : Option (Grid 12) := box27686_24_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1294_run0_eq : (box27686_24_gram1288_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram1294_run0 := by decide +kernel

private theorem box27686_24_gram1294_run : box27686_24_gram1288_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram1294_run0 :=
  box27686_24_gram1294_run0_eq

private def box27686_24_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1294_run0 0 0 1 10 (83406183512805) false).map Grid.toRows)
private def box27686_24_gram1294_left : Option (Grid 12) := box27686_24_gram1294_leftRows.map Grid.ofRows
private theorem box27686_24_gram1294_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1294_run0 0 0 1 10 (83406183512805) false = box27686_24_gram1294_left := by decide +kernel

private def box27686_24_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1294_run0 0 0 1 10 (83406183512805) true).map Grid.toRows)
private def box27686_24_gram1294_right : Option (Grid 12) := box27686_24_gram1294_rightRows.map Grid.ofRows
private theorem box27686_24_gram1294_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1294_run0 0 0 1 10 (83406183512805) true = box27686_24_gram1294_right := by decide +kernel

private def box27686_24_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1294_left.bind (run row27686Orientation.signs 7 0x7653637276536372537175a1a471))).map Grid.toRows)
private def box27686_24_gram1295_run0 : Option (Grid 12) := box27686_24_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1295_run0_eq : (box27686_24_gram1294_left.bind (run row27686Orientation.signs 7 0x7653637276536372537175a1a471)) = box27686_24_gram1295_run0 := by decide +kernel

private theorem box27686_24_gram1295_run : box27686_24_gram1294_left.bind (run row27686Orientation.signs 7 0x7653637276536372537175a1a471) = box27686_24_gram1295_run0 :=
  box27686_24_gram1295_run0_eq

private def box27686_24_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1295_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1295_left : Option (Grid 12) := box27686_24_gram1295_leftRows.map Grid.ofRows
private theorem box27686_24_gram1295_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1295_run0 0 0 3 7 (84280726046032) false = box27686_24_gram1295_left := by decide +kernel

private def box27686_24_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1295_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1295_right : Option (Grid 12) := box27686_24_gram1295_rightRows.map Grid.ofRows
private theorem box27686_24_gram1295_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1295_run0 0 0 3 7 (84280726046032) true = box27686_24_gram1295_right := by decide +kernel

private def box27686_24_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1295_left.bind (run row27686Orientation.signs 28 0x87a1817387a16175a9749783817387a1983061a581738073a653635287a1847352738173217387a1327043a776536372a371537170313270))).map Grid.toRows)
private def box27686_24_gram1296_run0 : Option (Grid 12) := box27686_24_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1296_run0_eq : (box27686_24_gram1295_left.bind (run row27686Orientation.signs 28 0x87a1817387a16175a9749783817387a1983061a581738073a653635287a1847352738173217387a1327043a776536372a371537170313270)) = box27686_24_gram1296_run0 := by decide +kernel

private theorem box27686_24_gram1296_run : box27686_24_gram1295_left.bind (run row27686Orientation.signs 28 0x87a1817387a16175a9749783817387a1983061a581738073a653635287a1847352738173217387a1327043a776536372a371537170313270) = box27686_24_gram1296_run0 :=
  box27686_24_gram1296_run0_eq

private def box27686_24_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1296_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1296_left : Option (Grid 12) := box27686_24_gram1296_leftRows.map Grid.ofRows
private theorem box27686_24_gram1296_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1296_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1296_left := by decide +kernel

private def box27686_24_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1296_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1296_right : Option (Grid 12) := box27686_24_gram1296_rightRows.map Grid.ofRows
private theorem box27686_24_gram1296_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1296_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1296_right := by decide +kernel

private def box27686_24_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1296_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759843635276329671867184714371954197317621327096b863a843a7a6856175917498a3978386738573917381732173a653635287a175a184a1a4715471a3716371537170317621))).map Grid.toRows)
private def box27686_24_gram1297_run0 : Option (Grid 12) := box27686_24_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1297_run0_eq : (box27686_24_gram1296_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759843635276329671867184714371954197317621327096b863a843a7a6856175917498a3978386738573917381732173a653635287a175a184a1a4715471a3716371537170317621)) = box27686_24_gram1297_run0 := by decide +kernel

private def box27686_24_gram1297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1297_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696759843635276329671))).map Grid.toRows)
private def box27686_24_gram1297_run32 : Option (Grid 12) := box27686_24_gram1297_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1297_run32_eq : (box27686_24_gram1297_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696759843635276329671)) = box27686_24_gram1297_run32 := by decide +kernel

private theorem box27686_24_gram1297_run : box27686_24_gram1296_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b696759843635276329671867184714371954197317621327096b863a843a7a6856175917498a3978386738573917381732173a653635287a175a184a1a4715471a3716371537170317621) = box27686_24_gram1297_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b696759843635276329671867184714371954197317621327096b863a843a7a6856175917498a3978386738573917381732173a653635287a175a184a1a4715471a3716371537170317621 box27686_24_gram1297_run0_eq (box27686_24_gram1297_run32_eq)

def box27686_24_gram1297 : Tree 12 := .close 41 0x63b996b8b39898b696759843635276329671867184714371954197317621327096b863a843a7a6856175917498a3978386738573917381732173a653635287a175a184a1a4715471a3716371537170317621
private theorem box27686_24_gram1297_checked : box27686_24_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1296_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1297_run (by decide +kernel)

private def box27686_24_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1296_right.bind (run row27686Orientation.signs 32 0x856286718571826186b996b8618798b652869675617597838673827352736352763287a1537195413270984096b863a8a68598a385735273817321738073a6539143635287a175a184a18671a4715471a37153714371407170317621))).map Grid.toRows)
private def box27686_24_gram1298_run0 : Option (Grid 12) := box27686_24_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1298_run0_eq : (box27686_24_gram1296_right.bind (run row27686Orientation.signs 32 0x856286718571826186b996b8618798b652869675617597838673827352736352763287a1537195413270984096b863a8a68598a385735273817321738073a6539143635287a175a184a18671a4715471a37153714371407170317621)) = box27686_24_gram1298_run0 := by decide +kernel

private def box27686_24_gram1298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1298_run0.bind (run row27686Orientation.signs 14 0x856286718571826186b996b8618798b6528696756175978386738273))).map Grid.toRows)
private def box27686_24_gram1298_run32 : Option (Grid 12) := box27686_24_gram1298_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1298_run32_eq : (box27686_24_gram1298_run0.bind (run row27686Orientation.signs 14 0x856286718571826186b996b8618798b6528696756175978386738273)) = box27686_24_gram1298_run32 := by decide +kernel

private theorem box27686_24_gram1298_run : box27686_24_gram1296_right.bind (run row27686Orientation.signs 46 0x856286718571826186b996b8618798b652869675617597838673827352736352763287a1537195413270984096b863a8a68598a385735273817321738073a6539143635287a175a184a18671a4715471a37153714371407170317621) = box27686_24_gram1298_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x856286718571826186b996b8618798b652869675617597838673827352736352763287a1537195413270984096b863a8a68598a385735273817321738073a6539143635287a175a184a18671a4715471a37153714371407170317621 box27686_24_gram1298_run0_eq (box27686_24_gram1298_run32_eq)

def box27686_24_gram1298 : Tree 12 := .close 46 0x856286718571826186b996b8618798b652869675617597838673827352736352763287a1537195413270984096b863a8a68598a385735273817321738073a6539143635287a175a184a18671a4715471a37153714371407170317621
private theorem box27686_24_gram1298_checked : box27686_24_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1296_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1298_run (by decide +kernel)

def box27686_24_gram1296 : Tree 12 := .split 28 0x87a1817387a16175a9749783817387a1983061a581738073a653635287a1847352738173217387a1327043a776536372a371537170313270 1 7 (-32269963687293) box27686_24_gram1297 box27686_24_gram1298
private theorem box27686_24_gram1296_checked : box27686_24_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1295_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1296_run box27686_24_gram1296_left_eq box27686_24_gram1296_right_eq box27686_24_gram1297_checked box27686_24_gram1298_checked

private def box27686_24_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1295_right.bind (run row27686Orientation.signs 18 0x8173807387a18473817387a161a52173a65376536352327043a752736372a37170313270))).map Grid.toRows)
private def box27686_24_gram1299_run0 : Option (Grid 12) := box27686_24_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1299_run0_eq : (box27686_24_gram1295_right.bind (run row27686Orientation.signs 18 0x8173807387a18473817387a161a52173a65376536352327043a752736372a37170313270)) = box27686_24_gram1299_run0 := by decide +kernel

private theorem box27686_24_gram1299_run : box27686_24_gram1295_right.bind (run row27686Orientation.signs 18 0x8173807387a18473817387a161a52173a65376536352327043a752736372a37170313270) = box27686_24_gram1299_run0 :=
  box27686_24_gram1299_run0_eq

private def box27686_24_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1299_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1299_left : Option (Grid 12) := box27686_24_gram1299_leftRows.map Grid.ofRows
private theorem box27686_24_gram1299_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1299_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1299_left := by decide +kernel

private def box27686_24_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1299_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1299_right : Option (Grid 12) := box27686_24_gram1299_rightRows.map Grid.ofRows
private theorem box27686_24_gram1299_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1299_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1299_right := by decide +kernel

private def box27686_24_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1299_left.bind (run row27686Orientation.signs 32 0x85628671826185417621864086b996b8528696a564a56175a9748493819386738573827321738073a65398436352763287a184a15471637153714371405195416370327043a761759174a9839783527381735073607287a175a1a4715471a3715371703176219830))).map Grid.toRows)
private def box27686_24_gram1300_run0 : Option (Grid 12) := box27686_24_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1300_run0_eq : (box27686_24_gram1299_left.bind (run row27686Orientation.signs 32 0x85628671826185417621864086b996b8528696a564a56175a9748493819386738573827321738073a65398436352763287a184a15471637153714371405195416370327043a761759174a9839783527381735073607287a175a1a4715471a3715371703176219830)) = box27686_24_gram1300_run0 := by decide +kernel

private def box27686_24_gram1300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1300_run0.bind (run row27686Orientation.signs 20 0x85628671826185417621864086b996b8528696a564a56175a9748493819386738573827321738073))).map Grid.toRows)
private def box27686_24_gram1300_run32 : Option (Grid 12) := box27686_24_gram1300_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1300_run32_eq : (box27686_24_gram1300_run0.bind (run row27686Orientation.signs 20 0x85628671826185417621864086b996b8528696a564a56175a9748493819386738573827321738073)) = box27686_24_gram1300_run32 := by decide +kernel

private theorem box27686_24_gram1300_run : box27686_24_gram1299_left.bind (run row27686Orientation.signs 52 0x85628671826185417621864086b996b8528696a564a56175a9748493819386738573827321738073a65398436352763287a184a15471637153714371405195416370327043a761759174a9839783527381735073607287a175a1a4715471a3715371703176219830) = box27686_24_gram1300_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x85628671826185417621864086b996b8528696a564a56175a9748493819386738573827321738073a65398436352763287a184a15471637153714371405195416370327043a761759174a9839783527381735073607287a175a1a4715471a3715371703176219830 box27686_24_gram1300_run0_eq (box27686_24_gram1300_run32_eq)

def box27686_24_gram1300 : Tree 12 := .close 52 0x85628671826185417621864086b996b8528696a564a56175a9748493819386738573827321738073a65398436352763287a184a15471637153714371405195416370327043a761759174a9839783527381735073607287a175a1a4715471a3715371703176219830
private theorem box27686_24_gram1300_checked : box27686_24_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1299_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1300_run (by decide +kernel)

private def box27686_24_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1299_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967597838673635276329541983096b863a85286a6858673857382738073a6539143635287a154716371537176213270617552738173217387a175a1a37153714371703176219830))).map Grid.toRows)
private def box27686_24_gram1301_run0 : Option (Grid 12) := box27686_24_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1301_run0_eq : (box27686_24_gram1299_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967597838673635276329541983096b863a85286a6858673857382738073a6539143635287a154716371537176213270617552738173217387a175a1a37153714371703176219830)) = box27686_24_gram1301_run0 := by decide +kernel

private def box27686_24_gram1301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1301_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675978386736352))).map Grid.toRows)
private def box27686_24_gram1301_run32 : Option (Grid 12) := box27686_24_gram1301_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1301_run32_eq : (box27686_24_gram1301_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675978386736352)) = box27686_24_gram1301_run32 := by decide +kernel

private theorem box27686_24_gram1301_run : box27686_24_gram1299_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b6967597838673635276329541983096b863a85286a6858673857382738073a6539143635287a154716371537176213270617552738173217387a175a1a37153714371703176219830) = box27686_24_gram1301_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b6967597838673635276329541983096b863a85286a6858673857382738073a6539143635287a154716371537176213270617552738173217387a175a1a37153714371703176219830 box27686_24_gram1301_run0_eq (box27686_24_gram1301_run32_eq)

def box27686_24_gram1301 : Tree 12 := .close 40 0x63b996b8b39898b6967597838673635276329541983096b863a85286a6858673857382738073a6539143635287a154716371537176213270617552738173217387a175a1a37153714371703176219830
private theorem box27686_24_gram1301_checked : box27686_24_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1299_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1301_run (by decide +kernel)

def box27686_24_gram1299 : Tree 12 := .split 18 0x8173807387a18473817387a161a52173a65376536352327043a752736372a37170313270 1 7 (-32269963687293) box27686_24_gram1300 box27686_24_gram1301
private theorem box27686_24_gram1299_checked : box27686_24_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1295_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1299_run box27686_24_gram1299_left_eq box27686_24_gram1299_right_eq box27686_24_gram1300_checked box27686_24_gram1301_checked

def box27686_24_gram1295 : Tree 12 := .split 7 0x7653637276536372537175a1a471 3 7 (84280726046032) box27686_24_gram1296 box27686_24_gram1299
private theorem box27686_24_gram1295_checked : box27686_24_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1294_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1295_run box27686_24_gram1295_left_eq box27686_24_gram1295_right_eq box27686_24_gram1296_checked box27686_24_gram1299_checked

private def box27686_24_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1294_right.bind (run row27686Orientation.signs 11 0x765363727653637287a17653637276536372537175a1))).map Grid.toRows)
private def box27686_24_gram1302_run0 : Option (Grid 12) := box27686_24_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1302_run0_eq : (box27686_24_gram1294_right.bind (run row27686Orientation.signs 11 0x765363727653637287a17653637276536372537175a1)) = box27686_24_gram1302_run0 := by decide +kernel

private theorem box27686_24_gram1302_run : box27686_24_gram1294_right.bind (run row27686Orientation.signs 11 0x765363727653637287a17653637276536372537175a1) = box27686_24_gram1302_run0 :=
  box27686_24_gram1302_run0_eq

private def box27686_24_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1302_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1302_left : Option (Grid 12) := box27686_24_gram1302_leftRows.map Grid.ofRows
private theorem box27686_24_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1302_run0 0 0 3 7 (84280726046032) false = box27686_24_gram1302_left := by decide +kernel

private def box27686_24_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1302_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1302_right : Option (Grid 12) := box27686_24_gram1302_rightRows.map Grid.ofRows
private theorem box27686_24_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1302_run0 0 0 3 7 (84280726046032) true = box27686_24_gram1302_right := by decide +kernel

private def box27686_24_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1302_left.bind (run row27686Orientation.signs 32 0x765276327532768186b996b863b8b39898b652868193827391739671867186b996b898b66175978396718671762196b898b661759783857391738173967186717621983096b86175807387a18671762198306175978391738173807387a176219830617597838173807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270))).map Grid.toRows)
private def box27686_24_gram1303_run0 : Option (Grid 12) := box27686_24_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1303_run0_eq : (box27686_24_gram1302_left.bind (run row27686Orientation.signs 32 0x765276327532768186b996b863b8b39898b652868193827391739671867186b996b898b66175978396718671762196b898b661759783857391738173967186717621983096b86175807387a18671762198306175978391738173807387a176219830617597838173807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270)) = box27686_24_gram1303_run0 := by decide +kernel

private def box27686_24_gram1303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1303_run0.bind (run row27686Orientation.signs 32 0x765276327532768186b996b863b8b39898b652868193827391739671867186b996b898b66175978396718671762196b898b661759783857391738173967186717621983096b86175807387a1867176219830))).map Grid.toRows)
private def box27686_24_gram1303_run32 : Option (Grid 12) := box27686_24_gram1303_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1303_run32_eq : (box27686_24_gram1303_run0.bind (run row27686Orientation.signs 32 0x765276327532768186b996b863b8b39898b652868193827391739671867186b996b898b66175978396718671762196b898b661759783857391738173967186717621983096b86175807387a1867176219830)) = box27686_24_gram1303_run32 := by decide +kernel

private def box27686_24_gram1303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1303_run32.bind (run row27686Orientation.signs 9 0x765276327532768186b996b863b8b39898b6))).map Grid.toRows)
private def box27686_24_gram1303_run64 : Option (Grid 12) := box27686_24_gram1303_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1303_run64_eq : (box27686_24_gram1303_run32.bind (run row27686Orientation.signs 9 0x765276327532768186b996b863b8b39898b6)) = box27686_24_gram1303_run64 := by decide +kernel

private theorem box27686_24_gram1303_run : box27686_24_gram1302_left.bind (run row27686Orientation.signs 73 0x765276327532768186b996b863b8b39898b652868193827391739671867186b996b898b66175978396718671762196b898b661759783857391738173967186717621983096b86175807387a18671762198306175978391738173807387a176219830617597838173807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270) = box27686_24_gram1303_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x765276327532768186b996b863b8b39898b652868193827391739671867186b996b898b66175978396718671762196b898b661759783857391738173967186717621983096b86175807387a18671762198306175978391738173807387a176219830617597838173807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270 box27686_24_gram1303_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x765276327532768186b996b863b8b39898b652868193827391739671867186b996b898b66175978396718671762196b898b661759783857391738173967186717621983096b86175807387a1867176219830 box27686_24_gram1303_run32_eq (box27686_24_gram1303_run64_eq))

def box27686_24_gram1303 : Tree 12 := .close 73 0x765276327532768186b996b863b8b39898b652868193827391739671867186b996b898b66175978396718671762196b898b661759783857391738173967186717621983096b86175807387a18671762198306175978391738173807387a176219830617597838173807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270
private theorem box27686_24_gram1303_checked : box27686_24_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1302_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1303_run (by decide +kernel)

private def box27686_24_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1302_right.bind (run row27686Orientation.signs 32 0x968086b996b8609898b696718671762186b996b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a176216175762161a581732173a65376539143635287a132705273817363726072a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1304_run0 : Option (Grid 12) := box27686_24_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1304_run0_eq : (box27686_24_gram1302_right.bind (run row27686Orientation.signs 32 0x968086b996b8609898b696718671762186b996b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a176216175762161a581732173a65376539143635287a132705273817363726072a3715371437170313270)) = box27686_24_gram1304_run0 := by decide +kernel

private def box27686_24_gram1304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1304_run0.bind (run row27686Orientation.signs 19 0x968086b996b8609898b696718671762186b996b898b661759783967186717621983096b86175))).map Grid.toRows)
private def box27686_24_gram1304_run32 : Option (Grid 12) := box27686_24_gram1304_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1304_run32_eq : (box27686_24_gram1304_run0.bind (run row27686Orientation.signs 19 0x968086b996b8609898b696718671762186b996b898b661759783967186717621983096b86175)) = box27686_24_gram1304_run32 := by decide +kernel

private theorem box27686_24_gram1304_run : box27686_24_gram1302_right.bind (run row27686Orientation.signs 51 0x968086b996b8609898b696718671762186b996b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a176216175762161a581732173a65376539143635287a132705273817363726072a3715371437170313270) = box27686_24_gram1304_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x968086b996b8609898b696718671762186b996b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a176216175762161a581732173a65376539143635287a132705273817363726072a3715371437170313270 box27686_24_gram1304_run0_eq (box27686_24_gram1304_run32_eq)

def box27686_24_gram1304 : Tree 12 := .close 51 0x968086b996b8609898b696718671762186b996b898b661759783967186717621983096b8617597838173807387a186717621983061758173807387a176216175762161a581732173a65376539143635287a132705273817363726072a3715371437170313270
private theorem box27686_24_gram1304_checked : box27686_24_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1302_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1304_run (by decide +kernel)

def box27686_24_gram1302 : Tree 12 := .split 11 0x765363727653637287a17653637276536372537175a1 3 7 (84280726046032) box27686_24_gram1303 box27686_24_gram1304
private theorem box27686_24_gram1302_checked : box27686_24_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1294_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1302_run box27686_24_gram1302_left_eq box27686_24_gram1302_right_eq box27686_24_gram1303_checked box27686_24_gram1304_checked

def box27686_24_gram1294 : Tree 12 := .split 1 0x7031 1 10 (83406183512805) box27686_24_gram1295 box27686_24_gram1302
theorem box27686_24_gram1294_checked : box27686_24_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1288_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1294_run box27686_24_gram1294_left_eq box27686_24_gram1294_right_eq box27686_24_gram1295_checked box27686_24_gram1302_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
