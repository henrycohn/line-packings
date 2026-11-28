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
private def box27686_20_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1610_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_20_gram1624_run0 : Option (Grid 12) := box27686_20_gram1624_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1624_run0_eq : (box27686_20_gram1610_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_20_gram1624_run0 := by decide +kernel

private theorem box27686_20_gram1624_run : box27686_20_gram1610_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_20_gram1624_run0 :=
  box27686_20_gram1624_run0_eq

private def box27686_20_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1624_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram1624_left : Option (Grid 12) := box27686_20_gram1624_leftRows.map Grid.ofRows
private theorem box27686_20_gram1624_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1624_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1624_left := by decide +kernel

private def box27686_20_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1624_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram1624_right : Option (Grid 12) := box27686_20_gram1624_rightRows.map Grid.ofRows
private theorem box27686_20_gram1624_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1624_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1624_right := by decide +kernel

private def box27686_20_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1624_left.bind (run row27686Orientation.signs 6 0x403132709143a07243717031))).map Grid.toRows)
private def box27686_20_gram1625_run0 : Option (Grid 12) := box27686_20_gram1625_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1625_run0_eq : (box27686_20_gram1624_left.bind (run row27686Orientation.signs 6 0x403132709143a07243717031)) = box27686_20_gram1625_run0 := by decide +kernel

private theorem box27686_20_gram1625_run : box27686_20_gram1624_left.bind (run row27686Orientation.signs 6 0x403132709143a07243717031) = box27686_20_gram1625_run0 :=
  box27686_20_gram1625_run0_eq

private def box27686_20_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1625_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1625_left : Option (Grid 12) := box27686_20_gram1625_leftRows.map Grid.ofRows
private theorem box27686_20_gram1625_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1625_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1625_left := by decide +kernel

private def box27686_20_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1625_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1625_right : Option (Grid 12) := box27686_20_gram1625_rightRows.map Grid.ofRows
private theorem box27686_20_gram1625_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1625_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1625_right := by decide +kernel

private def box27686_20_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1625_left.bind (run row27686Orientation.signs 14 0x7051503198a0a940807350735471537187a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1626_run0 : Option (Grid 12) := box27686_20_gram1626_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1626_run0_eq : (box27686_20_gram1625_left.bind (run row27686Orientation.signs 14 0x7051503198a0a940807350735471537187a3a07387a175a1a471a371)) = box27686_20_gram1626_run0 := by decide +kernel

private theorem box27686_20_gram1626_run : box27686_20_gram1625_left.bind (run row27686Orientation.signs 14 0x7051503198a0a940807350735471537187a3a07387a175a1a471a371) = box27686_20_gram1626_run0 :=
  box27686_20_gram1626_run0_eq

private def box27686_20_gram1626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1626_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram1626_left : Option (Grid 12) := box27686_20_gram1626_leftRows.map Grid.ofRows
private theorem box27686_20_gram1626_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1626_run0 0 0 3 7 (82927099768930) false = box27686_20_gram1626_left := by decide +kernel

private def box27686_20_gram1626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1626_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram1626_right : Option (Grid 12) := box27686_20_gram1626_rightRows.map Grid.ofRows
private theorem box27686_20_gram1626_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1626_run0 0 0 3 7 (82927099768930) true = box27686_20_gram1626_right := by decide +kernel

private def box27686_20_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1626_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b8967561758273217397539671957195419731862176213270984061a58193827321738073a65376539143635287a170515031403198a084a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1627_run0 : Option (Grid 12) := box27686_20_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1627_run0_eq : (box27686_20_gram1626_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b8967561758273217397539671957195419731862176213270984061a58193827321738073a65376539143635287a170515031403198a084a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270)) = box27686_20_gram1627_run0 := by decide +kernel

private def box27686_20_gram1627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1627_run0.bind (run row27686Orientation.signs 23 0x6082807260727681608186718261762186b996b89675617582732173975396719571954197318621762132709840))).map Grid.toRows)
private def box27686_20_gram1627_run32 : Option (Grid 12) := box27686_20_gram1627_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1627_run32_eq : (box27686_20_gram1627_run0.bind (run row27686Orientation.signs 23 0x6082807260727681608186718261762186b996b89675617582732173975396719571954197318621762132709840)) = box27686_20_gram1627_run32 := by decide +kernel

private theorem box27686_20_gram1627_run : box27686_20_gram1626_left.bind (run row27686Orientation.signs 55 0x6082807260727681608186718261762186b996b8967561758273217397539671957195419731862176213270984061a58193827321738073a65376539143635287a170515031403198a084a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270) = box27686_20_gram1627_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x6082807260727681608186718261762186b996b8967561758273217397539671957195419731862176213270984061a58193827321738073a65376539143635287a170515031403198a084a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270 box27686_20_gram1627_run0_eq (box27686_20_gram1627_run32_eq)

def box27686_20_gram1627 : Tree 12 := .close 55 0x6082807260727681608186718261762186b996b8967561758273217397539671957195419731862176213270984061a58193827321738073a65376539143635287a170515031403198a084a03270632043a787a3849381935273a07380739143a0726072a3715371437170313270
private theorem box27686_20_gram1627_checked : box27686_20_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1626_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1627_run (by decide +kernel)

private def box27686_20_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1626_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759671957186217621984096b861a5975376539541a621862184a0984021a761a581939783a273827321738073a6539143635298a084a03270632043a787a384935273a073a0726072a371537170313270))).map Grid.toRows)
private def box27686_20_gram1628_run0 : Option (Grid 12) := box27686_20_gram1628_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1628_run0_eq : (box27686_20_gram1626_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759671957186217621984096b861a5975376539541a621862184a0984021a761a581939783a273827321738073a6539143635298a084a03270632043a787a384935273a073a0726072a371537170313270)) = box27686_20_gram1628_run0 := by decide +kernel

private def box27686_20_gram1628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1628_run0.bind (run row27686Orientation.signs 14 0x826186b996b898b6967561759671957186217621984096b861a59753))).map Grid.toRows)
private def box27686_20_gram1628_run32 : Option (Grid 12) := box27686_20_gram1628_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1628_run32_eq : (box27686_20_gram1628_run0.bind (run row27686Orientation.signs 14 0x826186b996b898b6967561759671957186217621984096b861a59753)) = box27686_20_gram1628_run32 := by decide +kernel

private theorem box27686_20_gram1628_run : box27686_20_gram1626_right.bind (run row27686Orientation.signs 46 0x826186b996b898b6967561759671957186217621984096b861a5975376539541a621862184a0984021a761a581939783a273827321738073a6539143635298a084a03270632043a787a384935273a073a0726072a371537170313270) = box27686_20_gram1628_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b898b6967561759671957186217621984096b861a5975376539541a621862184a0984021a761a581939783a273827321738073a6539143635298a084a03270632043a787a384935273a073a0726072a371537170313270 box27686_20_gram1628_run0_eq (box27686_20_gram1628_run32_eq)

def box27686_20_gram1628 : Tree 12 := .close 46 0x826186b996b898b6967561759671957186217621984096b861a5975376539541a621862184a0984021a761a581939783a273827321738073a6539143635298a084a03270632043a787a384935273a073a0726072a371537170313270
private theorem box27686_20_gram1628_checked : box27686_20_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1626_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1628_run (by decide +kernel)

def box27686_20_gram1626 : Tree 12 := .split 14 0x7051503198a0a940807350735471537187a3a07387a175a1a471a371 3 7 (82927099768930) box27686_20_gram1627 box27686_20_gram1628
private theorem box27686_20_gram1626_checked : box27686_20_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1625_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1626_run box27686_20_gram1626_left_eq box27686_20_gram1626_right_eq box27686_20_gram1627_checked box27686_20_gram1628_checked

private def box27686_20_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1625_right.bind (run row27686Orientation.signs 32 0x218682a3a273a382826186b996b898b6862186b996b898b68261862186b996b898b696718261862186b998b661759671826186217621617582a3217382618621762132a021a76175a2732173762132a061a5a62161a5a2732173a6537653635298a032a0a940974021a7807397536372a051705195415031a2738273527376a25471537132a032a787a3a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1629_run0 : Option (Grid 12) := box27686_20_gram1629_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1629_run0_eq : (box27686_20_gram1625_right.bind (run row27686Orientation.signs 32 0x218682a3a273a382826186b996b898b6862186b996b898b68261862186b996b898b696718261862186b998b661759671826186217621617582a3217382618621762132a021a76175a2732173762132a061a5a62161a5a2732173a6537653635298a032a0a940974021a7807397536372a051705195415031a2738273527376a25471537132a032a787a3a273a073507387a175a1a471a371)) = box27686_20_gram1629_run0 := by decide +kernel

private def box27686_20_gram1629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1629_run0.bind (run row27686Orientation.signs 32 0x218682a3a273a382826186b996b898b6862186b996b898b68261862186b996b898b696718261862186b998b661759671826186217621617582a3217382618621762132a021a76175a2732173762132a061a5a62161a5a273))).map Grid.toRows)
private def box27686_20_gram1629_run32 : Option (Grid 12) := box27686_20_gram1629_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1629_run32_eq : (box27686_20_gram1629_run0.bind (run row27686Orientation.signs 32 0x218682a3a273a382826186b996b898b6862186b996b898b68261862186b996b898b696718261862186b998b661759671826186217621617582a3217382618621762132a021a76175a2732173762132a061a5a62161a5a273)) = box27686_20_gram1629_run32 := by decide +kernel

private def box27686_20_gram1629_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1629_run32.bind (run row27686Orientation.signs 12 0x218682a3a273a382826186b996b898b6862186b996b898b6))).map Grid.toRows)
private def box27686_20_gram1629_run64 : Option (Grid 12) := box27686_20_gram1629_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1629_run64_eq : (box27686_20_gram1629_run32.bind (run row27686Orientation.signs 12 0x218682a3a273a382826186b996b898b6862186b996b898b6)) = box27686_20_gram1629_run64 := by decide +kernel

private theorem box27686_20_gram1629_run : box27686_20_gram1625_right.bind (run row27686Orientation.signs 76 0x218682a3a273a382826186b996b898b6862186b996b898b68261862186b996b898b696718261862186b998b661759671826186217621617582a3217382618621762132a021a76175a2732173762132a061a5a62161a5a2732173a6537653635298a032a0a940974021a7807397536372a051705195415031a2738273527376a25471537132a032a787a3a273a073507387a175a1a471a371) = box27686_20_gram1629_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x218682a3a273a382826186b996b898b6862186b996b898b68261862186b996b898b696718261862186b998b661759671826186217621617582a3217382618621762132a021a76175a2732173762132a061a5a62161a5a2732173a6537653635298a032a0a940974021a7807397536372a051705195415031a2738273527376a25471537132a032a787a3a273a073507387a175a1a471a371 box27686_20_gram1629_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x218682a3a273a382826186b996b898b6862186b996b898b68261862186b996b898b696718261862186b998b661759671826186217621617582a3217382618621762132a021a76175a2732173762132a061a5a62161a5a273 box27686_20_gram1629_run32_eq (box27686_20_gram1629_run64_eq))

def box27686_20_gram1629 : Tree 12 := .close 76 0x218682a3a273a382826186b996b898b6862186b996b898b68261862186b996b898b696718261862186b998b661759671826186217621617582a3217382618621762132a021a76175a2732173762132a061a5a62161a5a2732173a6537653635298a032a0a940974021a7807397536372a051705195415031a2738273527376a25471537132a032a787a3a273a073507387a175a1a471a371
private theorem box27686_20_gram1629_checked : box27686_20_gram1629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1625_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1629_run (by decide +kernel)

def box27686_20_gram1625 : Tree 12 := .split 6 0x403132709143a07243717031 1 10 (127490167093844) box27686_20_gram1626 box27686_20_gram1629
private theorem box27686_20_gram1625_checked : box27686_20_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1624_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1625_run box27686_20_gram1625_left_eq box27686_20_gram1625_right_eq box27686_20_gram1626_checked box27686_20_gram1629_checked

private def box27686_20_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1624_right.bind (run row27686Orientation.signs 13 0x6320914353714031327043a7a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_20_gram1630_run0 : Option (Grid 12) := box27686_20_gram1630_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1630_run0_eq : (box27686_20_gram1624_right.bind (run row27686Orientation.signs 13 0x6320914353714031327043a7a072607275a15471a37143717031)) = box27686_20_gram1630_run0 := by decide +kernel

private theorem box27686_20_gram1630_run : box27686_20_gram1624_right.bind (run row27686Orientation.signs 13 0x6320914353714031327043a7a072607275a15471a37143717031) = box27686_20_gram1630_run0 :=
  box27686_20_gram1630_run0_eq

private def box27686_20_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1630_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1630_left : Option (Grid 12) := box27686_20_gram1630_leftRows.map Grid.ofRows
private theorem box27686_20_gram1630_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1630_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1630_left := by decide +kernel

private def box27686_20_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1630_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1630_right : Option (Grid 12) := box27686_20_gram1630_rightRows.map Grid.ofRows
private theorem box27686_20_gram1630_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1630_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1630_right := by decide +kernel

private def box27686_20_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1630_left.bind (run row27686Orientation.signs 27 0x6175762132a06175a273217387a1762132a021a761a5a2732173a653765363525371954132a087a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1631_run0 : Option (Grid 12) := box27686_20_gram1631_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1631_run0_eq : (box27686_20_gram1630_left.bind (run row27686Orientation.signs 27 0x6175762132a06175a273217387a1762132a021a761a5a2732173a653765363525371954132a087a3a2735273a07375a154a1a471a371)) = box27686_20_gram1631_run0 := by decide +kernel

private theorem box27686_20_gram1631_run : box27686_20_gram1630_left.bind (run row27686Orientation.signs 27 0x6175762132a06175a273217387a1762132a021a761a5a2732173a653765363525371954132a087a3a2735273a07375a154a1a471a371) = box27686_20_gram1631_run0 :=
  box27686_20_gram1631_run0_eq

private def box27686_20_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1631_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram1631_left : Option (Grid 12) := box27686_20_gram1631_leftRows.map Grid.ofRows
private theorem box27686_20_gram1631_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1631_run0 0 0 3 7 (82927099768930) false = box27686_20_gram1631_left := by decide +kernel

private def box27686_20_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1631_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram1631_right : Option (Grid 12) := box27686_20_gram1631_rightRows.map Grid.ofRows
private theorem box27686_20_gram1631_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1631_run0 0 0 3 7 (82927099768930) true = box27686_20_gram1631_right := by decide +kernel

private def box27686_20_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1631_left.bind (run row27686Orientation.signs 32 0xa09898b69675978386719541762198a0a94086b996b898b696756175817321738073914386714031762198a032a0a940974043a787a3a27381732173a07380739753a072a37153717031))).map Grid.toRows)
private def box27686_20_gram1632_run0 : Option (Grid 12) := box27686_20_gram1632_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1632_run0_eq : (box27686_20_gram1631_left.bind (run row27686Orientation.signs 32 0xa09898b69675978386719541762198a0a94086b996b898b696756175817321738073914386714031762198a032a0a940974043a787a3a27381732173a07380739753a072a37153717031)) = box27686_20_gram1632_run0 := by decide +kernel

private def box27686_20_gram1632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1632_run0.bind (run row27686Orientation.signs 5 0xa09898b6967597838671))).map Grid.toRows)
private def box27686_20_gram1632_run32 : Option (Grid 12) := box27686_20_gram1632_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1632_run32_eq : (box27686_20_gram1632_run0.bind (run row27686Orientation.signs 5 0xa09898b6967597838671)) = box27686_20_gram1632_run32 := by decide +kernel

private theorem box27686_20_gram1632_run : box27686_20_gram1631_left.bind (run row27686Orientation.signs 37 0xa09898b69675978386719541762198a0a94086b996b898b696756175817321738073914386714031762198a032a0a940974043a787a3a27381732173a07380739753a072a37153717031) = box27686_20_gram1632_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa09898b69675978386719541762198a0a94086b996b898b696756175817321738073914386714031762198a032a0a940974043a787a3a27381732173a07380739753a072a37153717031 box27686_20_gram1632_run0_eq (box27686_20_gram1632_run32_eq)

def box27686_20_gram1632 : Tree 12 := .close 37 0xa09898b69675978386719541762198a0a94086b996b898b696756175817321738073914386714031762198a032a0a940974043a787a3a27381732173a07380739753a072a37153717031
private theorem box27686_20_gram1632_checked : box27686_20_gram1632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1631_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1632_run (by decide +kernel)

private def box27686_20_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1631_right.bind (run row27686Orientation.signs 20 0x86b996b898b69675975386719541762198a0a940213032a78173a07380739143a072a37143717031))).map Grid.toRows)
private def box27686_20_gram1633_run0 : Option (Grid 12) := box27686_20_gram1633_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1633_run0_eq : (box27686_20_gram1631_right.bind (run row27686Orientation.signs 20 0x86b996b898b69675975386719541762198a0a940213032a78173a07380739143a072a37143717031)) = box27686_20_gram1633_run0 := by decide +kernel

private theorem box27686_20_gram1633_run : box27686_20_gram1631_right.bind (run row27686Orientation.signs 20 0x86b996b898b69675975386719541762198a0a940213032a78173a07380739143a072a37143717031) = box27686_20_gram1633_run0 :=
  box27686_20_gram1633_run0_eq

def box27686_20_gram1633 : Tree 12 := .close 20 0x86b996b898b69675975386719541762198a0a940213032a78173a07380739143a072a37143717031
private theorem box27686_20_gram1633_checked : box27686_20_gram1633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1631_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1633_run (by decide +kernel)

def box27686_20_gram1631 : Tree 12 := .split 27 0x6175762132a06175a273217387a1762132a021a761a5a2732173a653765363525371954132a087a3a2735273a07375a154a1a471a371 3 7 (82927099768930) box27686_20_gram1632 box27686_20_gram1633
private theorem box27686_20_gram1631_checked : box27686_20_gram1631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1630_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1631_run box27686_20_gram1631_left_eq box27686_20_gram1631_right_eq box27686_20_gram1632_checked box27686_20_gram1633_checked

private def box27686_20_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1630_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637587a385a38573a37285417621a321984097402130321084a721a761a587a380a3a27380739753a653a37263525371a27195415341403132a0213043a732a721a7a2735273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1634_run0 : Option (Grid 12) := box27686_20_gram1634_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1634_run0_eq : (box27686_20_gram1630_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637587a385a38573a37285417621a321984097402130321084a721a761a587a380a3a27380739753a653a37263525371a27195415341403132a0213043a732a721a7a2735273a07387a175a154a1a471a371)) = box27686_20_gram1634_run0 := by decide +kernel

private def box27686_20_gram1634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1634_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696758675637587a385a38573a37285417621a3219840))).map Grid.toRows)
private def box27686_20_gram1634_run32 : Option (Grid 12) := box27686_20_gram1634_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1634_run32_eq : (box27686_20_gram1634_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696758675637587a385a38573a37285417621a3219840)) = box27686_20_gram1634_run32 := by decide +kernel

private theorem box27686_20_gram1634_run : box27686_20_gram1630_right.bind (run row27686Orientation.signs 47 0x63b996b8b39898b696758675637587a385a38573a37285417621a321984097402130321084a721a761a587a380a3a27380739753a653a37263525371a27195415341403132a0213043a732a721a7a2735273a07387a175a154a1a471a371) = box27686_20_gram1634_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b696758675637587a385a38573a37285417621a321984097402130321084a721a761a587a380a3a27380739753a653a37263525371a27195415341403132a0213043a732a721a7a2735273a07387a175a154a1a471a371 box27686_20_gram1634_run0_eq (box27686_20_gram1634_run32_eq)

def box27686_20_gram1634 : Tree 12 := .close 47 0x63b996b8b39898b696758675637587a385a38573a37285417621a321984097402130321084a721a761a587a380a3a27380739753a653a37263525371a27195415341403132a0213043a732a721a7a2735273a07387a175a154a1a471a371
private theorem box27686_20_gram1634_checked : box27686_20_gram1634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1630_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1634_run (by decide +kernel)

def box27686_20_gram1630 : Tree 12 := .split 13 0x6320914353714031327043a7a072607275a15471a37143717031 1 10 (127490167093844) box27686_20_gram1631 box27686_20_gram1634
private theorem box27686_20_gram1630_checked : box27686_20_gram1630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1624_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1630_run box27686_20_gram1630_left_eq box27686_20_gram1630_right_eq box27686_20_gram1631_checked box27686_20_gram1634_checked

def box27686_20_gram1624 : Tree 12 := .split 2 0x43a7a371 1 7 (-35859546445317) box27686_20_gram1625 box27686_20_gram1630
theorem box27686_20_gram1624_checked : box27686_20_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1610_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1624_run box27686_20_gram1624_left_eq box27686_20_gram1624_right_eq box27686_20_gram1625_checked box27686_20_gram1630_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
