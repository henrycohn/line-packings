module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram1301_run : box27686_27_gram1293_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1293_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1293_right

private def box27686_27_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1293_right 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1301_left : Option (Grid 12) := box27686_27_gram1301_leftRows.map Grid.ofRows
private theorem box27686_27_gram1301_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1293_right 0 0 1 7 (-39416545444152) false = box27686_27_gram1301_left := by decide +kernel

private def box27686_27_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1293_right 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1301_right : Option (Grid 12) := box27686_27_gram1301_rightRows.map Grid.ofRows
private theorem box27686_27_gram1301_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1293_right 0 0 1 7 (-39416545444152) true = box27686_27_gram1301_right := by decide +kernel

private def box27686_27_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1301_left.bind (run row27686Orientation.signs 11 0x8173637254715371327043a787a375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1302_run0 : Option (Grid 12) := box27686_27_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1302_run0_eq : (box27686_27_gram1301_left.bind (run row27686Orientation.signs 11 0x8173637254715371327043a787a375a1a471a3717031)) = box27686_27_gram1302_run0 := by decide +kernel

private theorem box27686_27_gram1302_run : box27686_27_gram1301_left.bind (run row27686Orientation.signs 11 0x8173637254715371327043a787a375a1a471a3717031) = box27686_27_gram1302_run0 :=
  box27686_27_gram1302_run0_eq

private def box27686_27_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1302_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram1302_left : Option (Grid 12) := box27686_27_gram1302_leftRows.map Grid.ofRows
private theorem box27686_27_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1302_run0 0 0 3 7 (61749709646715) false = box27686_27_gram1302_left := by decide +kernel

private def box27686_27_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1302_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram1302_right : Option (Grid 12) := box27686_27_gram1302_rightRows.map Grid.ofRows
private theorem box27686_27_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1302_run0 0 0 3 7 (61749709646715) true = box27686_27_gram1302_right := by decide +kernel

private def box27686_27_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1302_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661758273817387a1967186217621984096b86175978384a1973186217621984061a584938273817321738073a653765391439043635287a184a1534140313270984084a743a787a352738173807387a1a371537143717031))).map Grid.toRows)
private def box27686_27_gram1303_run0 : Option (Grid 12) := box27686_27_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1303_run0_eq : (box27686_27_gram1302_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661758273817387a1967186217621984096b86175978384a1973186217621984061a584938273817321738073a653765391439043635287a184a1534140313270984084a743a787a352738173807387a1a371537143717031)) = box27686_27_gram1303_run0 := by decide +kernel

private def box27686_27_gram1303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1303_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b661758273817387a1967186217621984096b86175978384a1))).map Grid.toRows)
private def box27686_27_gram1303_run32 : Option (Grid 12) := box27686_27_gram1303_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1303_run32_eq : (box27686_27_gram1303_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b661758273817387a1967186217621984096b86175978384a1)) = box27686_27_gram1303_run32 := by decide +kernel

private theorem box27686_27_gram1303_run : box27686_27_gram1302_left.bind (run row27686Orientation.signs 48 0x826186b996b898b661758273817387a1967186217621984096b86175978384a1973186217621984061a584938273817321738073a653765391439043635287a184a1534140313270984084a743a787a352738173807387a1a371537143717031) = box27686_27_gram1303_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x826186b996b898b661758273817387a1967186217621984096b86175978384a1973186217621984061a584938273817321738073a653765391439043635287a184a1534140313270984084a743a787a352738173807387a1a371537143717031 box27686_27_gram1303_run0_eq (box27686_27_gram1303_run32_eq)

def box27686_27_gram1303 : Tree 12 := .close 48 0x826186b996b898b661758273817387a1967186217621984096b86175978384a1973186217621984061a584938273817321738073a653765391439043635287a184a1534140313270984084a743a787a352738173807387a1a371537143717031
private theorem box27686_27_gram1303_checked : box27686_27_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1302_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1303_run (by decide +kernel)

private def box27686_27_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1302_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b898b66175967186217621984096b861758273817387a184a1973186217621984084a761a584938273817321738073a65376539143635287a1534140313270984084a743a787a352738173807387a1a371437170313270))).map Grid.toRows)
private def box27686_27_gram1304_run0 : Option (Grid 12) := box27686_27_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1304_run0_eq : (box27686_27_gram1302_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b898b66175967186217621984096b861758273817387a184a1973186217621984084a761a584938273817321738073a65376539143635287a1534140313270984084a743a787a352738173807387a1a371437170313270)) = box27686_27_gram1304_run0 := by decide +kernel

private def box27686_27_gram1304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1304_run0.bind (run row27686Orientation.signs 20 0x608280726072768160818261862186b996b898b66175967186217621984096b861758273817387a1))).map Grid.toRows)
private def box27686_27_gram1304_run32 : Option (Grid 12) := box27686_27_gram1304_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1304_run32_eq : (box27686_27_gram1304_run0.bind (run row27686Orientation.signs 20 0x608280726072768160818261862186b996b898b66175967186217621984096b861758273817387a1)) = box27686_27_gram1304_run32 := by decide +kernel

private theorem box27686_27_gram1304_run : box27686_27_gram1302_right.bind (run row27686Orientation.signs 52 0x608280726072768160818261862186b996b898b66175967186217621984096b861758273817387a184a1973186217621984084a761a584938273817321738073a65376539143635287a1534140313270984084a743a787a352738173807387a1a371437170313270) = box27686_27_gram1304_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x608280726072768160818261862186b996b898b66175967186217621984096b861758273817387a184a1973186217621984084a761a584938273817321738073a65376539143635287a1534140313270984084a743a787a352738173807387a1a371437170313270 box27686_27_gram1304_run0_eq (box27686_27_gram1304_run32_eq)

def box27686_27_gram1304 : Tree 12 := .close 52 0x608280726072768160818261862186b996b898b66175967186217621984096b861758273817387a184a1973186217621984084a761a584938273817321738073a65376539143635287a1534140313270984084a743a787a352738173807387a1a371437170313270
private theorem box27686_27_gram1304_checked : box27686_27_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1302_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1304_run (by decide +kernel)

def box27686_27_gram1302 : Tree 12 := .split 11 0x8173637254715371327043a787a375a1a471a3717031 3 7 (61749709646715) box27686_27_gram1303 box27686_27_gram1304
private theorem box27686_27_gram1302_checked : box27686_27_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1301_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1302_run box27686_27_gram1302_left_eq box27686_27_gram1302_right_eq box27686_27_gram1303_checked box27686_27_gram1304_checked

private def box27686_27_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1301_right.bind (run row27686Orientation.signs 16 0x61a5a6537653635232105273217354715371632032102173607275a1a4717031))).map Grid.toRows)
private def box27686_27_gram1305_run0 : Option (Grid 12) := box27686_27_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1305_run0_eq : (box27686_27_gram1301_right.bind (run row27686Orientation.signs 16 0x61a5a6537653635232105273217354715371632032102173607275a1a4717031)) = box27686_27_gram1305_run0 := by decide +kernel

private theorem box27686_27_gram1305_run : box27686_27_gram1301_right.bind (run row27686Orientation.signs 16 0x61a5a6537653635232105273217354715371632032102173607275a1a4717031) = box27686_27_gram1305_run0 :=
  box27686_27_gram1305_run0_eq

private def box27686_27_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1305_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram1305_left : Option (Grid 12) := box27686_27_gram1305_leftRows.map Grid.ofRows
private theorem box27686_27_gram1305_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1305_run0 0 0 3 7 (61749709646715) false = box27686_27_gram1305_left := by decide +kernel

private def box27686_27_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1305_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram1305_right : Option (Grid 12) := box27686_27_gram1305_rightRows.map Grid.ofRows
private theorem box27686_27_gram1305_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1305_run0 0 0 3 7 (61749709646715) true = box27686_27_gram1305_right := by decide +kernel

private def box27686_27_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1305_left.bind (run row27686Orientation.signs 32 0xa2738273527381732173807387a184a1321061758173217387a17621321061758173217387a17621321081732173914350314031321084a743a787a32173507387a1a37153717031))).map Grid.toRows)
private def box27686_27_gram1306_run0 : Option (Grid 12) := box27686_27_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1306_run0_eq : (box27686_27_gram1305_left.bind (run row27686Orientation.signs 32 0xa2738273527381732173807387a184a1321061758173217387a17621321061758173217387a17621321081732173914350314031321084a743a787a32173507387a1a37153717031)) = box27686_27_gram1306_run0 := by decide +kernel

private def box27686_27_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1306_run0.bind (run row27686Orientation.signs 4 0xa273827352738173))).map Grid.toRows)
private def box27686_27_gram1306_run32 : Option (Grid 12) := box27686_27_gram1306_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1306_run32_eq : (box27686_27_gram1306_run0.bind (run row27686Orientation.signs 4 0xa273827352738173)) = box27686_27_gram1306_run32 := by decide +kernel

private theorem box27686_27_gram1306_run : box27686_27_gram1305_left.bind (run row27686Orientation.signs 36 0xa2738273527381732173807387a184a1321061758173217387a17621321061758173217387a17621321081732173914350314031321084a743a787a32173507387a1a37153717031) = box27686_27_gram1306_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa2738273527381732173807387a184a1321061758173217387a17621321061758173217387a17621321081732173914350314031321084a743a787a32173507387a1a37153717031 box27686_27_gram1306_run0_eq (box27686_27_gram1306_run32_eq)

private def box27686_27_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1306_run32 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1306_left : Option (Grid 12) := box27686_27_gram1306_leftRows.map Grid.ofRows
private theorem box27686_27_gram1306_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1306_run32 0 0 1 10 (112947225877595) false = box27686_27_gram1306_left := by decide +kernel

private def box27686_27_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1306_run32 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1306_right : Option (Grid 12) := box27686_27_gram1306_rightRows.map Grid.ofRows
private theorem box27686_27_gram1306_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1306_run32 0 0 1 10 (112947225877595) true = box27686_27_gram1306_right := by decide +kernel

private def box27686_27_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1306_left.bind (run row27686Orientation.signs 32 0x8641649086b960a996b898b6a974978381739753605287a184a1a6818671954176219840964096b864a561a5a68561758573527381732173a0738073605287a185a175a184a154a1a4716471a6218621762198403210))).map Grid.toRows)
private def box27686_27_gram1307_run0 : Option (Grid 12) := box27686_27_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1307_run0_eq : (box27686_27_gram1306_left.bind (run row27686Orientation.signs 32 0x8641649086b960a996b898b6a974978381739753605287a184a1a6818671954176219840964096b864a561a5a68561758573527381732173a0738073605287a185a175a184a154a1a4716471a6218621762198403210)) = box27686_27_gram1307_run0 := by decide +kernel

private def box27686_27_gram1307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1307_run0.bind (run row27686Orientation.signs 11 0x8641649086b960a996b898b6a9749783817397536052))).map Grid.toRows)
private def box27686_27_gram1307_run32 : Option (Grid 12) := box27686_27_gram1307_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1307_run32_eq : (box27686_27_gram1307_run0.bind (run row27686Orientation.signs 11 0x8641649086b960a996b898b6a9749783817397536052)) = box27686_27_gram1307_run32 := by decide +kernel

private theorem box27686_27_gram1307_run : box27686_27_gram1306_left.bind (run row27686Orientation.signs 43 0x8641649086b960a996b898b6a974978381739753605287a184a1a6818671954176219840964096b864a561a5a68561758573527381732173a0738073605287a185a175a184a154a1a4716471a6218621762198403210) = box27686_27_gram1307_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8641649086b960a996b898b6a974978381739753605287a184a1a6818671954176219840964096b864a561a5a68561758573527381732173a0738073605287a185a175a184a154a1a4716471a6218621762198403210 box27686_27_gram1307_run0_eq (box27686_27_gram1307_run32_eq)

def box27686_27_gram1307 : Tree 12 := .close 43 0x8641649086b960a996b898b6a974978381739753605287a184a1a6818671954176219840964096b864a561a5a68561758573527381732173a0738073605287a185a175a184a154a1a4716471a6218621762198403210
private theorem box27686_27_gram1307_checked : box27686_27_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1306_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1307_run (by decide +kernel)

private def box27686_27_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1306_right.bind (run row27686Orientation.signs 32 0x8641649086b996b898b6967595749783817397539543605287a184a186719840964096b843a764a5a6856175957497838573527381738073605287a185a175a184a154a1a4716471a371a621862176219840))).map Grid.toRows)
private def box27686_27_gram1308_run0 : Option (Grid 12) := box27686_27_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1308_run0_eq : (box27686_27_gram1306_right.bind (run row27686Orientation.signs 32 0x8641649086b996b898b6967595749783817397539543605287a184a186719840964096b843a764a5a6856175957497838573527381738073605287a185a175a184a154a1a4716471a371a621862176219840)) = box27686_27_gram1308_run0 := by decide +kernel

private def box27686_27_gram1308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1308_run0.bind (run row27686Orientation.signs 9 0x8641649086b996b898b69675957497838173))).map Grid.toRows)
private def box27686_27_gram1308_run32 : Option (Grid 12) := box27686_27_gram1308_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1308_run32_eq : (box27686_27_gram1308_run0.bind (run row27686Orientation.signs 9 0x8641649086b996b898b69675957497838173)) = box27686_27_gram1308_run32 := by decide +kernel

private theorem box27686_27_gram1308_run : box27686_27_gram1306_right.bind (run row27686Orientation.signs 41 0x8641649086b996b898b6967595749783817397539543605287a184a186719840964096b843a764a5a6856175957497838573527381738073605287a185a175a184a154a1a4716471a371a621862176219840) = box27686_27_gram1308_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8641649086b996b898b6967595749783817397539543605287a184a186719840964096b843a764a5a6856175957497838573527381738073605287a185a175a184a154a1a4716471a371a621862176219840 box27686_27_gram1308_run0_eq (box27686_27_gram1308_run32_eq)

def box27686_27_gram1308 : Tree 12 := .close 41 0x8641649086b996b898b6967595749783817397539543605287a184a186719840964096b843a764a5a6856175957497838573527381738073605287a185a175a184a154a1a4716471a371a621862176219840
private theorem box27686_27_gram1308_checked : box27686_27_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1306_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1308_run (by decide +kernel)

def box27686_27_gram1306 : Tree 12 := .split 36 0xa2738273527381732173807387a184a1321061758173217387a17621321061758173217387a17621321081732173914350314031321084a743a787a32173507387a1a37153717031 1 10 (112947225877595) box27686_27_gram1307 box27686_27_gram1308
private theorem box27686_27_gram1306_checked : box27686_27_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1305_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1306_run box27686_27_gram1306_left_eq box27686_27_gram1306_right_eq box27686_27_gram1307_checked box27686_27_gram1308_checked

private def box27686_27_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1305_right.bind (run row27686Orientation.signs 32 0x81732173807387a184a1321061758173217387a17621321061758173217387a1762132108173217387a1321084a781732173914387a195414031321043a787a381732173914387a1a37143717031))).map Grid.toRows)
private def box27686_27_gram1309_run0 : Option (Grid 12) := box27686_27_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1309_run0_eq : (box27686_27_gram1305_right.bind (run row27686Orientation.signs 32 0x81732173807387a184a1321061758173217387a17621321061758173217387a1762132108173217387a1321084a781732173914387a195414031321043a787a381732173914387a1a37143717031)) = box27686_27_gram1309_run0 := by decide +kernel

private def box27686_27_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1309_run0.bind (run row27686Orientation.signs 7 0x81732173807387a184a132106175))).map Grid.toRows)
private def box27686_27_gram1309_run32 : Option (Grid 12) := box27686_27_gram1309_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1309_run32_eq : (box27686_27_gram1309_run0.bind (run row27686Orientation.signs 7 0x81732173807387a184a132106175)) = box27686_27_gram1309_run32 := by decide +kernel

private theorem box27686_27_gram1309_run : box27686_27_gram1305_right.bind (run row27686Orientation.signs 39 0x81732173807387a184a1321061758173217387a17621321061758173217387a1762132108173217387a1321084a781732173914387a195414031321043a787a381732173914387a1a37143717031) = box27686_27_gram1309_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x81732173807387a184a1321061758173217387a17621321061758173217387a1762132108173217387a1321084a781732173914387a195414031321043a787a381732173914387a1a37143717031 box27686_27_gram1309_run0_eq (box27686_27_gram1309_run32_eq)

private def box27686_27_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1309_run32 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1309_left : Option (Grid 12) := box27686_27_gram1309_leftRows.map Grid.ofRows
private theorem box27686_27_gram1309_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1309_run32 0 0 1 10 (112947225877595) false = box27686_27_gram1309_left := by decide +kernel

private def box27686_27_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1309_run32 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1309_right : Option (Grid 12) := box27686_27_gram1309_rightRows.map Grid.ofRows
private theorem box27686_27_gram1309_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1309_run32 0 0 1 10 (112947225877595) true = box27686_27_gram1309_right := by decide +kernel

private def box27686_27_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1309_left.bind (run row27686Orientation.signs 32 0x8641649086b960a996b898b664a561a59675a974978381739753605287a184a1a681967186716471537195417621984096b861759783527381732173a07380735073975387a175a184a154a18671a471a621762198403210))).map Grid.toRows)
private def box27686_27_gram1310_run0 : Option (Grid 12) := box27686_27_gram1310_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1310_run0_eq : (box27686_27_gram1309_left.bind (run row27686Orientation.signs 32 0x8641649086b960a996b898b664a561a59675a974978381739753605287a184a1a681967186716471537195417621984096b861759783527381732173a07380735073975387a175a184a154a18671a471a621762198403210)) = box27686_27_gram1310_run0 := by decide +kernel

private def box27686_27_gram1310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1310_run0.bind (run row27686Orientation.signs 12 0x8641649086b960a996b898b664a561a59675a97497838173))).map Grid.toRows)
private def box27686_27_gram1310_run32 : Option (Grid 12) := box27686_27_gram1310_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1310_run32_eq : (box27686_27_gram1310_run0.bind (run row27686Orientation.signs 12 0x8641649086b960a996b898b664a561a59675a97497838173)) = box27686_27_gram1310_run32 := by decide +kernel

private theorem box27686_27_gram1310_run : box27686_27_gram1309_left.bind (run row27686Orientation.signs 44 0x8641649086b960a996b898b664a561a59675a974978381739753605287a184a1a681967186716471537195417621984096b861759783527381732173a07380735073975387a175a184a154a18671a471a621762198403210) = box27686_27_gram1310_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x8641649086b960a996b898b664a561a59675a974978381739753605287a184a1a681967186716471537195417621984096b861759783527381732173a07380735073975387a175a184a154a18671a471a621762198403210 box27686_27_gram1310_run0_eq (box27686_27_gram1310_run32_eq)

def box27686_27_gram1310 : Tree 12 := .close 44 0x8641649086b960a996b898b664a561a59675a974978381739753605287a184a1a681967186716471537195417621984096b861759783527381732173a07380735073975387a175a184a154a18671a471a621762198403210
private theorem box27686_27_gram1310_checked : box27686_27_gram1310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1309_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1310_run (by decide +kernel)

private def box27686_27_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1309_right.bind (run row27686Orientation.signs 27 0x826186b996b898b6967597838273975387a19671867153719541984096b8617581738073975387a175a184a154a18671a47176219840))).map Grid.toRows)
private def box27686_27_gram1311_run0 : Option (Grid 12) := box27686_27_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1311_run0_eq : (box27686_27_gram1309_right.bind (run row27686Orientation.signs 27 0x826186b996b898b6967597838273975387a19671867153719541984096b8617581738073975387a175a184a154a18671a47176219840)) = box27686_27_gram1311_run0 := by decide +kernel

private theorem box27686_27_gram1311_run : box27686_27_gram1309_right.bind (run row27686Orientation.signs 27 0x826186b996b898b6967597838273975387a19671867153719541984096b8617581738073975387a175a184a154a18671a47176219840) = box27686_27_gram1311_run0 :=
  box27686_27_gram1311_run0_eq

def box27686_27_gram1311 : Tree 12 := .close 27 0x826186b996b898b6967597838273975387a19671867153719541984096b8617581738073975387a175a184a154a18671a47176219840
private theorem box27686_27_gram1311_checked : box27686_27_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1309_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1311_run (by decide +kernel)

def box27686_27_gram1309 : Tree 12 := .split 39 0x81732173807387a184a1321061758173217387a17621321061758173217387a1762132108173217387a1321084a781732173914387a195414031321043a787a381732173914387a1a37143717031 1 10 (112947225877595) box27686_27_gram1310 box27686_27_gram1311
private theorem box27686_27_gram1309_checked : box27686_27_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1305_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1309_run box27686_27_gram1309_left_eq box27686_27_gram1309_right_eq box27686_27_gram1310_checked box27686_27_gram1311_checked

def box27686_27_gram1305 : Tree 12 := .split 16 0x61a5a6537653635232105273217354715371632032102173607275a1a4717031 3 7 (61749709646715) box27686_27_gram1306 box27686_27_gram1309
private theorem box27686_27_gram1305_checked : box27686_27_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1301_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1305_run box27686_27_gram1305_left_eq box27686_27_gram1305_right_eq box27686_27_gram1306_checked box27686_27_gram1309_checked

def box27686_27_gram1301 : Tree 12 := .split 0 0x0 1 7 (-39416545444152) box27686_27_gram1302 box27686_27_gram1305
theorem box27686_27_gram1301_checked : box27686_27_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1293_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1301_run box27686_27_gram1301_left_eq box27686_27_gram1301_right_eq box27686_27_gram1302_checked box27686_27_gram1305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
