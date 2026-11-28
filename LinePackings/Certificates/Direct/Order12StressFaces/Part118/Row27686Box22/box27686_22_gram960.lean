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
private def box27686_22_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram959_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_22_gram960_run0 : Option (Grid 12) := box27686_22_gram960_run0Rows.map Grid.ofRows
private theorem box27686_22_gram960_run0_eq : (box27686_22_gram959_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram960_run0 := by decide +kernel

private theorem box27686_22_gram960_run : box27686_22_gram959_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram960_run0 :=
  box27686_22_gram960_run0_eq

private def box27686_22_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram960_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram960_left : Option (Grid 12) := box27686_22_gram960_leftRows.map Grid.ofRows
private theorem box27686_22_gram960_left_eq : splitChild? row27686Orientation.signs box27686_22_gram960_run0 0 0 3 7 (53975386756422) false = box27686_22_gram960_left := by decide +kernel

private def box27686_22_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram960_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram960_right : Option (Grid 12) := box27686_22_gram960_rightRows.map Grid.ofRows
private theorem box27686_22_gram960_right_eq : splitChild? row27686Orientation.signs box27686_22_gram960_run0 0 0 3 7 (53975386756422) true = box27686_22_gram960_right := by decide +kernel

private def box27686_22_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram960_left.bind (run row27686Orientation.signs 29 0x213032108173217387a1849021303210817321738073703287a19830213032108173217380736372703287a12130321081732173213087a18471))).map Grid.toRows)
private def box27686_22_gram961_run0 : Option (Grid 12) := box27686_22_gram961_run0Rows.map Grid.ofRows
private theorem box27686_22_gram961_run0_eq : (box27686_22_gram960_left.bind (run row27686Orientation.signs 29 0x213032108173217387a1849021303210817321738073703287a19830213032108173217380736372703287a12130321081732173213087a18471)) = box27686_22_gram961_run0 := by decide +kernel

private theorem box27686_22_gram961_run : box27686_22_gram960_left.bind (run row27686Orientation.signs 29 0x213032108173217387a1849021303210817321738073703287a19830213032108173217380736372703287a12130321081732173213087a18471) = box27686_22_gram961_run0 :=
  box27686_22_gram961_run0_eq

private def box27686_22_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram961_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram961_left : Option (Grid 12) := box27686_22_gram961_leftRows.map Grid.ofRows
private theorem box27686_22_gram961_left_eq : splitChild? row27686Orientation.signs box27686_22_gram961_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram961_left := by decide +kernel

private def box27686_22_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram961_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram961_right : Option (Grid 12) := box27686_22_gram961_rightRows.map Grid.ofRows
private theorem box27686_22_gram961_right_eq : splitChild? row27686Orientation.signs box27686_22_gram961_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram961_right := by decide +kernel

private def box27686_22_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram961_left.bind (run row27686Orientation.signs 32 0x719661759174619397839173763287a196716371973163b996b8b398619761759174978386737632984063b996b8b3988173807387a18471973190318621984061a59174849397838273917381738073a65376539843635287a184714031849397835273817387a184a153714371984084a743a78173807387a175a1a471a371407170313210))).map Grid.toRows)
private def box27686_22_gram962_run0 : Option (Grid 12) := box27686_22_gram962_run0Rows.map Grid.ofRows
private theorem box27686_22_gram962_run0_eq : (box27686_22_gram961_left.bind (run row27686Orientation.signs 32 0x719661759174619397839173763287a196716371973163b996b8b398619761759174978386737632984063b996b8b3988173807387a18471973190318621984061a59174849397838273917381738073a65376539843635287a184714031849397835273817387a184a153714371984084a743a78173807387a175a1a471a371407170313210)) = box27686_22_gram962_run0 := by decide +kernel

private def box27686_22_gram962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram962_run0.bind (run row27686Orientation.signs 32 0x719661759174619397839173763287a196716371973163b996b8b398619761759174978386737632984063b996b8b3988173807387a18471973190318621984061a591748493))).map Grid.toRows)
private def box27686_22_gram962_run32 : Option (Grid 12) := box27686_22_gram962_run32Rows.map Grid.ofRows
private theorem box27686_22_gram962_run32_eq : (box27686_22_gram962_run0.bind (run row27686Orientation.signs 32 0x719661759174619397839173763287a196716371973163b996b8b398619761759174978386737632984063b996b8b3988173807387a18471973190318621984061a591748493)) = box27686_22_gram962_run32 := by decide +kernel

private def box27686_22_gram962_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram962_run32.bind (run row27686Orientation.signs 3 0x719661759174))).map Grid.toRows)
private def box27686_22_gram962_run64 : Option (Grid 12) := box27686_22_gram962_run64Rows.map Grid.ofRows
private theorem box27686_22_gram962_run64_eq : (box27686_22_gram962_run32.bind (run row27686Orientation.signs 3 0x719661759174)) = box27686_22_gram962_run64 := by decide +kernel

private theorem box27686_22_gram962_run : box27686_22_gram961_left.bind (run row27686Orientation.signs 67 0x719661759174619397839173763287a196716371973163b996b8b398619761759174978386737632984063b996b8b3988173807387a18471973190318621984061a59174849397838273917381738073a65376539843635287a184714031849397835273817387a184a153714371984084a743a78173807387a175a1a471a371407170313210) = box27686_22_gram962_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x719661759174619397839173763287a196716371973163b996b8b398619761759174978386737632984063b996b8b3988173807387a18471973190318621984061a59174849397838273917381738073a65376539843635287a184714031849397835273817387a184a153714371984084a743a78173807387a175a1a471a371407170313210 box27686_22_gram962_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x719661759174619397839173763287a196716371973163b996b8b398619761759174978386737632984063b996b8b3988173807387a18471973190318621984061a591748493 box27686_22_gram962_run32_eq (box27686_22_gram962_run64_eq))

def box27686_22_gram962 : Tree 12 := .close 67 0x719661759174619397839173763287a196716371973163b996b8b398619761759174978386737632984063b996b8b3988173807387a18471973190318621984061a59174849397838273917381738073a65376539843635287a184714031849397835273817387a184a153714371984084a743a78173807387a175a1a471a371407170313210
private theorem box27686_22_gram962_checked : box27686_22_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram961_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram962_run (by decide +kernel)

private def box27686_22_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram961_right.bind (run row27686Orientation.signs 32 0x82718261618721866175827361737563763287a186716371321063876175817376322130321063876352763287a186212130321063a861a5a68552738173635287a1a62186212130321061758573a27382735273817387a176212130321061a581732173a6537653635287a153712130321052738173217387a175a1a37153713210))).map Grid.toRows)
private def box27686_22_gram963_run0 : Option (Grid 12) := box27686_22_gram963_run0Rows.map Grid.ofRows
private theorem box27686_22_gram963_run0_eq : (box27686_22_gram961_right.bind (run row27686Orientation.signs 32 0x82718261618721866175827361737563763287a186716371321063876175817376322130321063876352763287a186212130321063a861a5a68552738173635287a1a62186212130321061758573a27382735273817387a176212130321061a581732173a6537653635287a153712130321052738173217387a175a1a37153713210)) = box27686_22_gram963_run0 := by decide +kernel

private def box27686_22_gram963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram963_run0.bind (run row27686Orientation.signs 32 0x82718261618721866175827361737563763287a186716371321063876175817376322130321063876352763287a186212130321063a861a5a68552738173635287a1))).map Grid.toRows)
private def box27686_22_gram963_run32 : Option (Grid 12) := box27686_22_gram963_run32Rows.map Grid.ofRows
private theorem box27686_22_gram963_run32_eq : (box27686_22_gram963_run0.bind (run row27686Orientation.signs 32 0x82718261618721866175827361737563763287a186716371321063876175817376322130321063876352763287a186212130321063a861a5a68552738173635287a1)) = box27686_22_gram963_run32 := by decide +kernel

private def box27686_22_gram963_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram963_run32.bind (run row27686Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27686_22_gram963_run64 : Option (Grid 12) := box27686_22_gram963_run64Rows.map Grid.ofRows
private theorem box27686_22_gram963_run64_eq : (box27686_22_gram963_run32.bind (run row27686Orientation.signs 1 0x8271)) = box27686_22_gram963_run64 := by decide +kernel

private theorem box27686_22_gram963_run : box27686_22_gram961_right.bind (run row27686Orientation.signs 65 0x82718261618721866175827361737563763287a186716371321063876175817376322130321063876352763287a186212130321063a861a5a68552738173635287a1a62186212130321061758573a27382735273817387a176212130321061a581732173a6537653635287a153712130321052738173217387a175a1a37153713210) = box27686_22_gram963_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x82718261618721866175827361737563763287a186716371321063876175817376322130321063876352763287a186212130321063a861a5a68552738173635287a1a62186212130321061758573a27382735273817387a176212130321061a581732173a6537653635287a153712130321052738173217387a175a1a37153713210 box27686_22_gram963_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x82718261618721866175827361737563763287a186716371321063876175817376322130321063876352763287a186212130321063a861a5a68552738173635287a1 box27686_22_gram963_run32_eq (box27686_22_gram963_run64_eq))

def box27686_22_gram963 : Tree 12 := .close 65 0x82718261618721866175827361737563763287a186716371321063876175817376322130321063876352763287a186212130321063a861a5a68552738173635287a1a62186212130321061758573a27382735273817387a176212130321061a581732173a6537653635287a153712130321052738173217387a175a1a37153713210
private theorem box27686_22_gram963_checked : box27686_22_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram961_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram963_run (by decide +kernel)

def box27686_22_gram961 : Tree 12 := .split 29 0x213032108173217387a1849021303210817321738073703287a19830213032108173217380736372703287a12130321081732173213087a18471 1 7 (-36904747009045) box27686_22_gram962 box27686_22_gram963
private theorem box27686_22_gram961_checked : box27686_22_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram960_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram961_run box27686_22_gram961_left_eq box27686_22_gram961_right_eq box27686_22_gram962_checked box27686_22_gram963_checked

private def box27686_22_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram960_right.bind (run row27686Orientation.signs 6 0x817387a121308173217387a1))).map Grid.toRows)
private def box27686_22_gram964_run0 : Option (Grid 12) := box27686_22_gram964_run0Rows.map Grid.ofRows
private theorem box27686_22_gram964_run0_eq : (box27686_22_gram960_right.bind (run row27686Orientation.signs 6 0x817387a121308173217387a1)) = box27686_22_gram964_run0 := by decide +kernel

private theorem box27686_22_gram964_run : box27686_22_gram960_right.bind (run row27686Orientation.signs 6 0x817387a121308173217387a1) = box27686_22_gram964_run0 :=
  box27686_22_gram964_run0_eq

private def box27686_22_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram964_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram964_left : Option (Grid 12) := box27686_22_gram964_leftRows.map Grid.ofRows
private theorem box27686_22_gram964_left_eq : splitChild? row27686Orientation.signs box27686_22_gram964_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram964_left := by decide +kernel

private def box27686_22_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram964_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram964_right : Option (Grid 12) := box27686_22_gram964_rightRows.map Grid.ofRows
private theorem box27686_22_gram964_right_eq : splitChild? row27686Orientation.signs box27686_22_gram964_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram964_right := by decide +kernel

private def box27686_22_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram964_left.bind (run row27686Orientation.signs 32 0x8193917321739840321091749783217387a18471321081939173217398403210917497832173807387a18193917332109174978387a1819391732173984032109174849397834031984087a184a15371437184a743a7817321738073607287a175a1a471a37170313210))).map Grid.toRows)
private def box27686_22_gram965_run0 : Option (Grid 12) := box27686_22_gram965_run0Rows.map Grid.ofRows
private theorem box27686_22_gram965_run0_eq : (box27686_22_gram964_left.bind (run row27686Orientation.signs 32 0x8193917321739840321091749783217387a18471321081939173217398403210917497832173807387a18193917332109174978387a1819391732173984032109174849397834031984087a184a15371437184a743a7817321738073607287a175a1a471a37170313210)) = box27686_22_gram965_run0 := by decide +kernel

private def box27686_22_gram965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram965_run0.bind (run row27686Orientation.signs 21 0x8193917321739840321091749783217387a18471321081939173217398403210917497832173807387a1))).map Grid.toRows)
private def box27686_22_gram965_run32 : Option (Grid 12) := box27686_22_gram965_run32Rows.map Grid.ofRows
private theorem box27686_22_gram965_run32_eq : (box27686_22_gram965_run0.bind (run row27686Orientation.signs 21 0x8193917321739840321091749783217387a18471321081939173217398403210917497832173807387a1)) = box27686_22_gram965_run32 := by decide +kernel

private theorem box27686_22_gram965_run : box27686_22_gram964_left.bind (run row27686Orientation.signs 53 0x8193917321739840321091749783217387a18471321081939173217398403210917497832173807387a18193917332109174978387a1819391732173984032109174849397834031984087a184a15371437184a743a7817321738073607287a175a1a471a37170313210) = box27686_22_gram965_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x8193917321739840321091749783217387a18471321081939173217398403210917497832173807387a18193917332109174978387a1819391732173984032109174849397834031984087a184a15371437184a743a7817321738073607287a175a1a471a37170313210 box27686_22_gram965_run0_eq (box27686_22_gram965_run32_eq)

private def box27686_22_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram965_run32 0 0 1 10 (82539853424829) false).map Grid.toRows)
private def box27686_22_gram965_left : Option (Grid 12) := box27686_22_gram965_leftRows.map Grid.ofRows
private theorem box27686_22_gram965_left_eq : splitChild? row27686Orientation.signs box27686_22_gram965_run32 0 0 1 10 (82539853424829) false = box27686_22_gram965_left := by decide +kernel

private def box27686_22_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram965_run32 0 0 1 10 (82539853424829) true).map Grid.toRows)
private def box27686_22_gram965_right : Option (Grid 12) := box27686_22_gram965_rightRows.map Grid.ofRows
private theorem box27686_22_gram965_right_eq : splitChild? row27686Orientation.signs box27686_22_gram965_run32 0 0 1 10 (82539853424829) true = box27686_22_gram965_right := by decide +kernel

private def box27686_22_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram965_left.bind (run row27686Orientation.signs 32 0x649096806480984086b960a996b896a586a564a5a685a97495738573a6536352a081847154715371954197319031984032109174a983978352732173a0738073637287a185a175a184a154a18571a471a37190313210))).map Grid.toRows)
private def box27686_22_gram966_run0 : Option (Grid 12) := box27686_22_gram966_run0Rows.map Grid.ofRows
private theorem box27686_22_gram966_run0_eq : (box27686_22_gram965_left.bind (run row27686Orientation.signs 32 0x649096806480984086b960a996b896a586a564a5a685a97495738573a6536352a081847154715371954197319031984032109174a983978352732173a0738073637287a185a175a184a154a18571a471a37190313210)) = box27686_22_gram966_run0 := by decide +kernel

private def box27686_22_gram966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram966_run0.bind (run row27686Orientation.signs 11 0x649096806480984086b960a996b896a586a564a5a685))).map Grid.toRows)
private def box27686_22_gram966_run32 : Option (Grid 12) := box27686_22_gram966_run32Rows.map Grid.ofRows
private theorem box27686_22_gram966_run32_eq : (box27686_22_gram966_run0.bind (run row27686Orientation.signs 11 0x649096806480984086b960a996b896a586a564a5a685)) = box27686_22_gram966_run32 := by decide +kernel

private theorem box27686_22_gram966_run : box27686_22_gram965_left.bind (run row27686Orientation.signs 43 0x649096806480984086b960a996b896a586a564a5a685a97495738573a6536352a081847154715371954197319031984032109174a983978352732173a0738073637287a185a175a184a154a18571a471a37190313210) = box27686_22_gram966_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x649096806480984086b960a996b896a586a564a5a685a97495738573a6536352a081847154715371954197319031984032109174a983978352732173a0738073637287a185a175a184a154a18571a471a37190313210 box27686_22_gram966_run0_eq (box27686_22_gram966_run32_eq)

def box27686_22_gram966 : Tree 12 := .close 43 0x649096806480984086b960a996b896a586a564a5a685a97495738573a6536352a081847154715371954197319031984032109174a983978352732173a0738073637287a185a175a184a154a18571a471a37190313210
private theorem box27686_22_gram966_checked : box27686_22_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram965_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram966_run (by decide +kernel)

private def box27686_22_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram965_right.bind (run row27686Orientation.signs 32 0x876363727632768186b963b996b8b39896a586a561a5a974a653765363528571537195418541973198409174a983978395735273637287a175a154a1a4718471a3719031))).map Grid.toRows)
private def box27686_22_gram967_run0 : Option (Grid 12) := box27686_22_gram967_run0Rows.map Grid.ofRows
private theorem box27686_22_gram967_run0_eq : (box27686_22_gram965_right.bind (run row27686Orientation.signs 32 0x876363727632768186b963b996b8b39896a586a561a5a974a653765363528571537195418541973198409174a983978395735273637287a175a154a1a4718471a3719031)) = box27686_22_gram967_run0 := by decide +kernel

private def box27686_22_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram967_run0.bind (run row27686Orientation.signs 2 0x87636372))).map Grid.toRows)
private def box27686_22_gram967_run32 : Option (Grid 12) := box27686_22_gram967_run32Rows.map Grid.ofRows
private theorem box27686_22_gram967_run32_eq : (box27686_22_gram967_run0.bind (run row27686Orientation.signs 2 0x87636372)) = box27686_22_gram967_run32 := by decide +kernel

private theorem box27686_22_gram967_run : box27686_22_gram965_right.bind (run row27686Orientation.signs 34 0x876363727632768186b963b996b8b39896a586a561a5a974a653765363528571537195418541973198409174a983978395735273637287a175a154a1a4718471a3719031) = box27686_22_gram967_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x876363727632768186b963b996b8b39896a586a561a5a974a653765363528571537195418541973198409174a983978395735273637287a175a154a1a4718471a3719031 box27686_22_gram967_run0_eq (box27686_22_gram967_run32_eq)

def box27686_22_gram967 : Tree 12 := .close 34 0x876363727632768186b963b996b8b39896a586a561a5a974a653765363528571537195418541973198409174a983978395735273637287a175a154a1a4718471a3719031
private theorem box27686_22_gram967_checked : box27686_22_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram965_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram967_run (by decide +kernel)

def box27686_22_gram965 : Tree 12 := .split 53 0x8193917321739840321091749783217387a18471321081939173217398403210917497832173807387a18193917332109174978387a1819391732173984032109174849397834031984087a184a15371437184a743a7817321738073607287a175a1a471a37170313210 1 10 (82539853424829) box27686_22_gram966 box27686_22_gram967
private theorem box27686_22_gram965_checked : box27686_22_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram964_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram965_run box27686_22_gram965_left_eq box27686_22_gram965_right_eq box27686_22_gram966_checked box27686_22_gram967_checked

private def box27686_22_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram964_right.bind (run row27686Orientation.signs 21 0x6352213032105273817387a121303210213032102173537121306320321081732173607275a170313210))).map Grid.toRows)
private def box27686_22_gram968_run0 : Option (Grid 12) := box27686_22_gram968_run0Rows.map Grid.ofRows
private theorem box27686_22_gram968_run0_eq : (box27686_22_gram964_right.bind (run row27686Orientation.signs 21 0x6352213032105273817387a121303210213032102173537121306320321081732173607275a170313210)) = box27686_22_gram968_run0 := by decide +kernel

private theorem box27686_22_gram968_run : box27686_22_gram964_right.bind (run row27686Orientation.signs 21 0x6352213032105273817387a121303210213032102173537121306320321081732173607275a170313210) = box27686_22_gram968_run0 :=
  box27686_22_gram968_run0_eq

private def box27686_22_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram968_run0 0 0 1 10 (82539853424829) false).map Grid.toRows)
private def box27686_22_gram968_left : Option (Grid 12) := box27686_22_gram968_leftRows.map Grid.ofRows
private theorem box27686_22_gram968_left_eq : splitChild? row27686Orientation.signs box27686_22_gram968_run0 0 0 1 10 (82539853424829) false = box27686_22_gram968_left := by decide +kernel

private def box27686_22_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram968_run0 0 0 1 10 (82539853424829) true).map Grid.toRows)
private def box27686_22_gram968_right : Option (Grid 12) := box27686_22_gram968_rightRows.map Grid.ofRows
private theorem box27686_22_gram968_right_eq : splitChild? row27686Orientation.signs box27686_22_gram968_run0 0 0 1 10 (82539853424829) true = box27686_22_gram968_right := by decide +kernel

private def box27686_22_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram968_left.bind (run row27686Orientation.signs 26 0x85628671826161875286617586738273763287a163a8a6858573a65363528571862161a5827352738173a653765387a175a1a371))).map Grid.toRows)
private def box27686_22_gram969_run0 : Option (Grid 12) := box27686_22_gram969_run0Rows.map Grid.ofRows
private theorem box27686_22_gram969_run0_eq : (box27686_22_gram968_left.bind (run row27686Orientation.signs 26 0x85628671826161875286617586738273763287a163a8a6858573a65363528571862161a5827352738173a653765387a175a1a371)) = box27686_22_gram969_run0 := by decide +kernel

private theorem box27686_22_gram969_run : box27686_22_gram968_left.bind (run row27686Orientation.signs 26 0x85628671826161875286617586738273763287a163a8a6858573a65363528571862161a5827352738173a653765387a175a1a371) = box27686_22_gram969_run0 :=
  box27686_22_gram969_run0_eq

def box27686_22_gram969 : Tree 12 := .close 26 0x85628671826161875286617586738273763287a163a8a6858573a65363528571862161a5827352738173a653765387a175a1a371
private theorem box27686_22_gram969_checked : box27686_22_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram968_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram969_run (by decide +kernel)

private def box27686_22_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram968_right.bind (run row27686Orientation.signs 32 0x7152528685768273763286718571637163876175763287a163a88173635287a18671a62161a5a685617585735273817387a153718621762161a5a27382738173a653765387a175a1a371))).map Grid.toRows)
private def box27686_22_gram970_run0 : Option (Grid 12) := box27686_22_gram970_run0Rows.map Grid.ofRows
private theorem box27686_22_gram970_run0_eq : (box27686_22_gram968_right.bind (run row27686Orientation.signs 32 0x7152528685768273763286718571637163876175763287a163a88173635287a18671a62161a5a685617585735273817387a153718621762161a5a27382738173a653765387a175a1a371)) = box27686_22_gram970_run0 := by decide +kernel

private def box27686_22_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram970_run0.bind (run row27686Orientation.signs 5 0x71525286857682737632))).map Grid.toRows)
private def box27686_22_gram970_run32 : Option (Grid 12) := box27686_22_gram970_run32Rows.map Grid.ofRows
private theorem box27686_22_gram970_run32_eq : (box27686_22_gram970_run0.bind (run row27686Orientation.signs 5 0x71525286857682737632)) = box27686_22_gram970_run32 := by decide +kernel

private theorem box27686_22_gram970_run : box27686_22_gram968_right.bind (run row27686Orientation.signs 37 0x7152528685768273763286718571637163876175763287a163a88173635287a18671a62161a5a685617585735273817387a153718621762161a5a27382738173a653765387a175a1a371) = box27686_22_gram970_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x7152528685768273763286718571637163876175763287a163a88173635287a18671a62161a5a685617585735273817387a153718621762161a5a27382738173a653765387a175a1a371 box27686_22_gram970_run0_eq (box27686_22_gram970_run32_eq)

def box27686_22_gram970 : Tree 12 := .close 37 0x7152528685768273763286718571637163876175763287a163a88173635287a18671a62161a5a685617585735273817387a153718621762161a5a27382738173a653765387a175a1a371
private theorem box27686_22_gram970_checked : box27686_22_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram968_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram970_run (by decide +kernel)

def box27686_22_gram968 : Tree 12 := .split 21 0x6352213032105273817387a121303210213032102173537121306320321081732173607275a170313210 1 10 (82539853424829) box27686_22_gram969 box27686_22_gram970
private theorem box27686_22_gram968_checked : box27686_22_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram964_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram968_run box27686_22_gram968_left_eq box27686_22_gram968_right_eq box27686_22_gram969_checked box27686_22_gram970_checked

def box27686_22_gram964 : Tree 12 := .split 6 0x817387a121308173217387a1 1 7 (-36904747009045) box27686_22_gram965 box27686_22_gram968
private theorem box27686_22_gram964_checked : box27686_22_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram960_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram964_run box27686_22_gram964_left_eq box27686_22_gram964_right_eq box27686_22_gram965_checked box27686_22_gram968_checked

def box27686_22_gram960 : Tree 12 := .split 1 0x75a1 3 7 (53975386756422) box27686_22_gram961 box27686_22_gram964
theorem box27686_22_gram960_checked : box27686_22_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram959_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram960_run box27686_22_gram960_left_eq box27686_22_gram960_right_eq box27686_22_gram961_checked box27686_22_gram964_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
