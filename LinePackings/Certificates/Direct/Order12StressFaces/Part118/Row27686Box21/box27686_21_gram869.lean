module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram857_right.bind (run row27686Orientation.signs 13 0x213032102173213032102173213032102130321075a121303210))).map Grid.toRows)
private def box27686_21_gram869_run0 : Option (Grid 12) := box27686_21_gram869_run0Rows.map Grid.ofRows
private theorem box27686_21_gram869_run0_eq : (box27686_21_gram857_right.bind (run row27686Orientation.signs 13 0x213032102173213032102173213032102130321075a121303210)) = box27686_21_gram869_run0 := by decide +kernel

private theorem box27686_21_gram869_run : box27686_21_gram857_right.bind (run row27686Orientation.signs 13 0x213032102173213032102173213032102130321075a121303210) = box27686_21_gram869_run0 :=
  box27686_21_gram869_run0_eq

private def box27686_21_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram869_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram869_left : Option (Grid 12) := box27686_21_gram869_leftRows.map Grid.ofRows
private theorem box27686_21_gram869_left_eq : splitChild? row27686Orientation.signs box27686_21_gram869_run0 0 0 3 7 (53600824158824) false = box27686_21_gram869_left := by decide +kernel

private def box27686_21_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram869_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram869_right : Option (Grid 12) := box27686_21_gram869_rightRows.map Grid.ofRows
private theorem box27686_21_gram869_right_eq : splitChild? row27686Orientation.signs box27686_21_gram869_run0 0 0 3 7 (53600824158824) true = box27686_21_gram869_right := by decide +kernel

private def box27686_21_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram869_left.bind (run row27686Orientation.signs 17 0x2130321021732130321021303210217321303210217363722130321087a32173a371))).map Grid.toRows)
private def box27686_21_gram870_run0 : Option (Grid 12) := box27686_21_gram870_run0Rows.map Grid.ofRows
private theorem box27686_21_gram870_run0_eq : (box27686_21_gram869_left.bind (run row27686Orientation.signs 17 0x2130321021732130321021303210217321303210217363722130321087a32173a371)) = box27686_21_gram870_run0 := by decide +kernel

private theorem box27686_21_gram870_run : box27686_21_gram869_left.bind (run row27686Orientation.signs 17 0x2130321021732130321021303210217321303210217363722130321087a32173a371) = box27686_21_gram870_run0 :=
  box27686_21_gram870_run0_eq

private def box27686_21_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram870_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram870_left : Option (Grid 12) := box27686_21_gram870_leftRows.map Grid.ofRows
private theorem box27686_21_gram870_left_eq : splitChild? row27686Orientation.signs box27686_21_gram870_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram870_left := by decide +kernel

private def box27686_21_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram870_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram870_right : Option (Grid 12) := box27686_21_gram870_rightRows.map Grid.ofRows
private theorem box27686_21_gram870_right_eq : splitChild? row27686Orientation.signs box27686_21_gram870_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram870_right := by decide +kernel

private def box27686_21_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram870_left.bind (run row27686Orientation.signs 32 0x61758493847382738173807387a17621984061a584738173807387a1a62161a5817387a1a62161a58493817387a1a62161a5817387a1a62161a5817387a1a62161a58173765387a197314031a62161a58173a6539143635287a15371437143a7a2735273817387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_21_gram871_run0 : Option (Grid 12) := box27686_21_gram871_run0Rows.map Grid.ofRows
private theorem box27686_21_gram871_run0_eq : (box27686_21_gram870_left.bind (run row27686Orientation.signs 32 0x61758493847382738173807387a17621984061a584738173807387a1a62161a5817387a1a62161a58493817387a1a62161a5817387a1a62161a5817387a1a62161a58173765387a197314031a62161a58173a6539143635287a15371437143a7a2735273817387a175a1a471a37153717031)) = box27686_21_gram871_run0 := by decide +kernel

private def box27686_21_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram871_run0.bind (run row27686Orientation.signs 25 0x61758493847382738173807387a17621984061a584738173807387a1a62161a5817387a1a62161a58493817387a1a62161a5))).map Grid.toRows)
private def box27686_21_gram871_run32 : Option (Grid 12) := box27686_21_gram871_run32Rows.map Grid.ofRows
private theorem box27686_21_gram871_run32_eq : (box27686_21_gram871_run0.bind (run row27686Orientation.signs 25 0x61758493847382738173807387a17621984061a584738173807387a1a62161a5817387a1a62161a58493817387a1a62161a5)) = box27686_21_gram871_run32 := by decide +kernel

private theorem box27686_21_gram871_run : box27686_21_gram870_left.bind (run row27686Orientation.signs 57 0x61758493847382738173807387a17621984061a584738173807387a1a62161a5817387a1a62161a58493817387a1a62161a5817387a1a62161a5817387a1a62161a58173765387a197314031a62161a58173a6539143635287a15371437143a7a2735273817387a175a1a471a37153717031) = box27686_21_gram871_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x61758493847382738173807387a17621984061a584738173807387a1a62161a5817387a1a62161a58493817387a1a62161a5817387a1a62161a5817387a1a62161a58173765387a197314031a62161a58173a6539143635287a15371437143a7a2735273817387a175a1a471a37153717031 box27686_21_gram871_run0_eq (box27686_21_gram871_run32_eq)

private def box27686_21_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram871_run32 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram871_left : Option (Grid 12) := box27686_21_gram871_leftRows.map Grid.ofRows
private theorem box27686_21_gram871_left_eq : splitChild? row27686Orientation.signs box27686_21_gram871_run32 0 0 1 10 (104969822908416) false = box27686_21_gram871_left := by decide +kernel

private def box27686_21_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram871_run32 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram871_right : Option (Grid 12) := box27686_21_gram871_rightRows.map Grid.ofRows
private theorem box27686_21_gram871_right_eq : splitChild? row27686Orientation.signs box27686_21_gram871_run32 0 0 1 10 (104969822908416) true = box27686_21_gram871_right := by decide +kernel

private def box27686_21_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram871_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6635296715371973186217621984096b86175917484939783827352738173807387a175a184a1a471862176219840))).map Grid.toRows)
private def box27686_21_gram872_run0 : Option (Grid 12) := box27686_21_gram872_run0Rows.map Grid.ofRows
private theorem box27686_21_gram872_run0_eq : (box27686_21_gram871_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6635296715371973186217621984096b86175917484939783827352738173807387a175a184a1a471862176219840)) = box27686_21_gram872_run0 := by decide +kernel

private theorem box27686_21_gram872_run : box27686_21_gram871_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6635296715371973186217621984096b86175917484939783827352738173807387a175a184a1a471862176219840) = box27686_21_gram872_run0 :=
  box27686_21_gram872_run0_eq

def box27686_21_gram872 : Tree 12 := .close 27 0x63b996b8b39898b6635296715371973186217621984096b86175917484939783827352738173807387a175a184a1a471862176219840
private theorem box27686_21_gram872_checked : box27686_21_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram871_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram872_run (by decide +kernel)

private def box27686_21_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram871_right.bind (run row27686Orientation.signs 18 0x86b996b898b6967186217621984061758493978382738173807387a175a184a176219840))).map Grid.toRows)
private def box27686_21_gram873_run0 : Option (Grid 12) := box27686_21_gram873_run0Rows.map Grid.ofRows
private theorem box27686_21_gram873_run0_eq : (box27686_21_gram871_right.bind (run row27686Orientation.signs 18 0x86b996b898b6967186217621984061758493978382738173807387a175a184a176219840)) = box27686_21_gram873_run0 := by decide +kernel

private theorem box27686_21_gram873_run : box27686_21_gram871_right.bind (run row27686Orientation.signs 18 0x86b996b898b6967186217621984061758493978382738173807387a175a184a176219840) = box27686_21_gram873_run0 :=
  box27686_21_gram873_run0_eq

def box27686_21_gram873 : Tree 12 := .close 18 0x86b996b898b6967186217621984061758493978382738173807387a175a184a176219840
private theorem box27686_21_gram873_checked : box27686_21_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram871_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram873_run (by decide +kernel)

def box27686_21_gram871 : Tree 12 := .split 57 0x61758493847382738173807387a17621984061a584738173807387a1a62161a5817387a1a62161a58493817387a1a62161a5817387a1a62161a5817387a1a62161a58173765387a197314031a62161a58173a6539143635287a15371437143a7a2735273817387a175a1a471a37153717031 1 10 (104969822908416) box27686_21_gram872 box27686_21_gram873
private theorem box27686_21_gram871_checked : box27686_21_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram870_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram871_run box27686_21_gram871_left_eq box27686_21_gram871_right_eq box27686_21_gram872_checked box27686_21_gram873_checked

private def box27686_21_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram870_right.bind (run row27686Orientation.signs 27 0x6175a273817387a176216175817387a1817387a176212130321081732173615287a121303210527381732173765387a175a1a3715371))).map Grid.toRows)
private def box27686_21_gram874_run0 : Option (Grid 12) := box27686_21_gram874_run0Rows.map Grid.ofRows
private theorem box27686_21_gram874_run0_eq : (box27686_21_gram870_right.bind (run row27686Orientation.signs 27 0x6175a273817387a176216175817387a1817387a176212130321081732173615287a121303210527381732173765387a175a1a3715371)) = box27686_21_gram874_run0 := by decide +kernel

private theorem box27686_21_gram874_run : box27686_21_gram870_right.bind (run row27686Orientation.signs 27 0x6175a273817387a176216175817387a1817387a176212130321081732173615287a121303210527381732173765387a175a1a3715371) = box27686_21_gram874_run0 :=
  box27686_21_gram874_run0_eq

private def box27686_21_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram874_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram874_left : Option (Grid 12) := box27686_21_gram874_leftRows.map Grid.ofRows
private theorem box27686_21_gram874_left_eq : splitChild? row27686Orientation.signs box27686_21_gram874_run0 0 0 1 10 (104969822908416) false = box27686_21_gram874_left := by decide +kernel

private def box27686_21_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram874_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram874_right : Option (Grid 12) := box27686_21_gram874_rightRows.map Grid.ofRows
private theorem box27686_21_gram874_right_eq : splitChild? row27686Orientation.signs box27686_21_gram874_run0 0 0 1 10 (104969822908416) true = box27686_21_gram874_right := by decide +kernel

private def box27686_21_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram874_left.bind (run row27686Orientation.signs 26 0x6321321063b8b3a6ba86218661a561758273763287a1a68186716371826163a8a685617585738273817387a175a18671a371a621))).map Grid.toRows)
private def box27686_21_gram875_run0 : Option (Grid 12) := box27686_21_gram875_run0Rows.map Grid.ofRows
private theorem box27686_21_gram875_run0_eq : (box27686_21_gram874_left.bind (run row27686Orientation.signs 26 0x6321321063b8b3a6ba86218661a561758273763287a1a68186716371826163a8a685617585738273817387a175a18671a371a621)) = box27686_21_gram875_run0 := by decide +kernel

private theorem box27686_21_gram875_run : box27686_21_gram874_left.bind (run row27686Orientation.signs 26 0x6321321063b8b3a6ba86218661a561758273763287a1a68186716371826163a8a685617585738273817387a175a18671a371a621) = box27686_21_gram875_run0 :=
  box27686_21_gram875_run0_eq

def box27686_21_gram875 : Tree 12 := .close 26 0x6321321063b8b3a6ba86218661a561758273763287a1a68186716371826163a8a685617585738273817387a175a18671a371a621
private theorem box27686_21_gram875_checked : box27686_21_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram874_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram875_run (by decide +kernel)

private def box27686_21_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram874_right.bind (run row27686Orientation.signs 26 0x536263b8b3a6ba86b375b794b781a681867163715371a62163a8b5866175b1838573a2735273817387a185a175a18671a371a621))).map Grid.toRows)
private def box27686_21_gram876_run0 : Option (Grid 12) := box27686_21_gram876_run0Rows.map Grid.ofRows
private theorem box27686_21_gram876_run0_eq : (box27686_21_gram874_right.bind (run row27686Orientation.signs 26 0x536263b8b3a6ba86b375b794b781a681867163715371a62163a8b5866175b1838573a2735273817387a185a175a18671a371a621)) = box27686_21_gram876_run0 := by decide +kernel

private theorem box27686_21_gram876_run : box27686_21_gram874_right.bind (run row27686Orientation.signs 26 0x536263b8b3a6ba86b375b794b781a681867163715371a62163a8b5866175b1838573a2735273817387a185a175a18671a371a621) = box27686_21_gram876_run0 :=
  box27686_21_gram876_run0_eq

def box27686_21_gram876 : Tree 12 := .close 26 0x536263b8b3a6ba86b375b794b781a681867163715371a62163a8b5866175b1838573a2735273817387a185a175a18671a371a621
private theorem box27686_21_gram876_checked : box27686_21_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram874_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram876_run (by decide +kernel)

def box27686_21_gram874 : Tree 12 := .split 27 0x6175a273817387a176216175817387a1817387a176212130321081732173615287a121303210527381732173765387a175a1a3715371 1 10 (104969822908416) box27686_21_gram875 box27686_21_gram876
private theorem box27686_21_gram874_checked : box27686_21_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram870_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram874_run box27686_21_gram874_left_eq box27686_21_gram874_right_eq box27686_21_gram875_checked box27686_21_gram876_checked

def box27686_21_gram870 : Tree 12 := .split 17 0x2130321021732130321021303210217321303210217363722130321087a32173a371 1 7 (-36381919437511) box27686_21_gram871 box27686_21_gram874
private theorem box27686_21_gram870_checked : box27686_21_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram869_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram870_run box27686_21_gram870_left_eq box27686_21_gram870_right_eq box27686_21_gram871_checked box27686_21_gram874_checked

private def box27686_21_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram869_right.bind (run row27686Orientation.signs 9 0x21303210217332102130321087a32173a371))).map Grid.toRows)
private def box27686_21_gram877_run0 : Option (Grid 12) := box27686_21_gram877_run0Rows.map Grid.ofRows
private theorem box27686_21_gram877_run0_eq : (box27686_21_gram869_right.bind (run row27686Orientation.signs 9 0x21303210217332102130321087a32173a371)) = box27686_21_gram877_run0 := by decide +kernel

private theorem box27686_21_gram877_run : box27686_21_gram869_right.bind (run row27686Orientation.signs 9 0x21303210217332102130321087a32173a371) = box27686_21_gram877_run0 :=
  box27686_21_gram877_run0_eq

private def box27686_21_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram877_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram877_left : Option (Grid 12) := box27686_21_gram877_leftRows.map Grid.ofRows
private theorem box27686_21_gram877_left_eq : splitChild? row27686Orientation.signs box27686_21_gram877_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram877_left := by decide +kernel

private def box27686_21_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram877_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram877_right : Option (Grid 12) := box27686_21_gram877_rightRows.map Grid.ofRows
private theorem box27686_21_gram877_right_eq : splitChild? row27686Orientation.signs box27686_21_gram877_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram877_right := by decide +kernel

private def box27686_21_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram877_left.bind (run row27686Orientation.signs 29 0x8173217387a132108173217387a132108173217387a13210817387a1817321734031914387a153714371321043a78173217387a175a1a4717031))).map Grid.toRows)
private def box27686_21_gram878_run0 : Option (Grid 12) := box27686_21_gram878_run0Rows.map Grid.ofRows
private theorem box27686_21_gram878_run0_eq : (box27686_21_gram877_left.bind (run row27686Orientation.signs 29 0x8173217387a132108173217387a132108173217387a13210817387a1817321734031914387a153714371321043a78173217387a175a1a4717031)) = box27686_21_gram878_run0 := by decide +kernel

private theorem box27686_21_gram878_run : box27686_21_gram877_left.bind (run row27686Orientation.signs 29 0x8173217387a132108173217387a132108173217387a13210817387a1817321734031914387a153714371321043a78173217387a175a1a4717031) = box27686_21_gram878_run0 :=
  box27686_21_gram878_run0_eq

private def box27686_21_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram878_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram878_left : Option (Grid 12) := box27686_21_gram878_leftRows.map Grid.ofRows
private theorem box27686_21_gram878_left_eq : splitChild? row27686Orientation.signs box27686_21_gram878_run0 0 0 1 10 (104969822908416) false = box27686_21_gram878_left := by decide +kernel

private def box27686_21_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram878_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram878_right : Option (Grid 12) := box27686_21_gram878_rightRows.map Grid.ofRows
private theorem box27686_21_gram878_right_eq : splitChild? row27686Orientation.signs box27686_21_gram878_run0 0 0 1 10 (104969822908416) true = box27686_21_gram878_right := by decide +kernel

private def box27686_21_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram878_left.bind (run row27686Orientation.signs 32 0x649096806480984086b960a996b898b664a5a685a97485738073605287a1967184716471973186217621984086b996b86175917497838273527391738173217387a196718471854197315031862176219840321061a591748493a983978382738173217380735073a6537653635287a184a1547153719840321084a7527381732173a0738073637287a175a1a471a3713210))).map Grid.toRows)
private def box27686_21_gram879_run0 : Option (Grid 12) := box27686_21_gram879_run0Rows.map Grid.ofRows
private theorem box27686_21_gram879_run0_eq : (box27686_21_gram878_left.bind (run row27686Orientation.signs 32 0x649096806480984086b960a996b898b664a5a685a97485738073605287a1967184716471973186217621984086b996b86175917497838273527391738173217387a196718471854197315031862176219840321061a591748493a983978382738173217380735073a6537653635287a184a1547153719840321084a7527381732173a0738073637287a175a1a471a3713210)) = box27686_21_gram879_run0 := by decide +kernel

private def box27686_21_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram879_run0.bind (run row27686Orientation.signs 32 0x649096806480984086b960a996b898b664a5a685a97485738073605287a1967184716471973186217621984086b996b86175917497838273527391738173217387a196718471854197315031862176219840))).map Grid.toRows)
private def box27686_21_gram879_run32 : Option (Grid 12) := box27686_21_gram879_run32Rows.map Grid.ofRows
private theorem box27686_21_gram879_run32_eq : (box27686_21_gram879_run0.bind (run row27686Orientation.signs 32 0x649096806480984086b960a996b898b664a5a685a97485738073605287a1967184716471973186217621984086b996b86175917497838273527391738173217387a196718471854197315031862176219840)) = box27686_21_gram879_run32 := by decide +kernel

private def box27686_21_gram879_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram879_run32.bind (run row27686Orientation.signs 9 0x649096806480984086b960a996b898b664a5))).map Grid.toRows)
private def box27686_21_gram879_run64 : Option (Grid 12) := box27686_21_gram879_run64Rows.map Grid.ofRows
private theorem box27686_21_gram879_run64_eq : (box27686_21_gram879_run32.bind (run row27686Orientation.signs 9 0x649096806480984086b960a996b898b664a5)) = box27686_21_gram879_run64 := by decide +kernel

private theorem box27686_21_gram879_run : box27686_21_gram878_left.bind (run row27686Orientation.signs 73 0x649096806480984086b960a996b898b664a5a685a97485738073605287a1967184716471973186217621984086b996b86175917497838273527391738173217387a196718471854197315031862176219840321061a591748493a983978382738173217380735073a6537653635287a184a1547153719840321084a7527381732173a0738073637287a175a1a471a3713210) = box27686_21_gram879_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x649096806480984086b960a996b898b664a5a685a97485738073605287a1967184716471973186217621984086b996b86175917497838273527391738173217387a196718471854197315031862176219840321061a591748493a983978382738173217380735073a6537653635287a184a1547153719840321084a7527381732173a0738073637287a175a1a471a3713210 box27686_21_gram879_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x649096806480984086b960a996b898b664a5a685a97485738073605287a1967184716471973186217621984086b996b86175917497838273527391738173217387a196718471854197315031862176219840 box27686_21_gram879_run32_eq (box27686_21_gram879_run64_eq))

def box27686_21_gram879 : Tree 12 := .close 73 0x649096806480984086b960a996b898b664a5a685a97485738073605287a1967184716471973186217621984086b996b86175917497838273527391738173217387a196718471854197315031862176219840321061a591748493a983978382738173217380735073a6537653635287a184a1547153719840321084a7527381732173a0738073637287a175a1a471a3713210
private theorem box27686_21_gram879_checked : box27686_21_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram878_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram879_run (by decide +kernel)

private def box27686_21_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram878_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758173807387a1967186217621984096b8617597838273817387a1847186217621984061a5849382738173217380739753a653765395439143635287a184a154715371954140319840321084a743a75273817321738073637287a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_21_gram880_run0 : Option (Grid 12) := box27686_21_gram880_run0Rows.map Grid.ofRows
private theorem box27686_21_gram880_run0_eq : (box27686_21_gram878_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758173807387a1967186217621984096b8617597838273817387a1847186217621984061a5849382738173217380739753a653765395439143635287a184a154715371954140319840321084a743a75273817321738073637287a175a154a1a471a3713210)) = box27686_21_gram880_run0 := by decide +kernel

private def box27686_21_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram880_run0.bind (run row27686Orientation.signs 25 0x70627681608186b996b898b661758173807387a1967186217621984096b8617597838273817387a1847186217621984061a5))).map Grid.toRows)
private def box27686_21_gram880_run32 : Option (Grid 12) := box27686_21_gram880_run32Rows.map Grid.ofRows
private theorem box27686_21_gram880_run32_eq : (box27686_21_gram880_run0.bind (run row27686Orientation.signs 25 0x70627681608186b996b898b661758173807387a1967186217621984096b8617597838273817387a1847186217621984061a5)) = box27686_21_gram880_run32 := by decide +kernel

private theorem box27686_21_gram880_run : box27686_21_gram878_right.bind (run row27686Orientation.signs 57 0x70627681608186b996b898b661758173807387a1967186217621984096b8617597838273817387a1847186217621984061a5849382738173217380739753a653765395439143635287a184a154715371954140319840321084a743a75273817321738073637287a175a154a1a471a3713210) = box27686_21_gram880_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x70627681608186b996b898b661758173807387a1967186217621984096b8617597838273817387a1847186217621984061a5849382738173217380739753a653765395439143635287a184a154715371954140319840321084a743a75273817321738073637287a175a154a1a471a3713210 box27686_21_gram880_run0_eq (box27686_21_gram880_run32_eq)

def box27686_21_gram880 : Tree 12 := .close 57 0x70627681608186b996b898b661758173807387a1967186217621984096b8617597838273817387a1847186217621984061a5849382738173217380739753a653765395439143635287a184a154715371954140319840321084a743a75273817321738073637287a175a154a1a471a3713210
private theorem box27686_21_gram880_checked : box27686_21_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram878_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram880_run (by decide +kernel)

def box27686_21_gram878 : Tree 12 := .split 29 0x8173217387a132108173217387a132108173217387a13210817387a1817321734031914387a153714371321043a78173217387a175a1a4717031 1 10 (104969822908416) box27686_21_gram879 box27686_21_gram880
private theorem box27686_21_gram878_checked : box27686_21_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram877_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram878_run box27686_21_gram878_left_eq box27686_21_gram878_right_eq box27686_21_gram879_checked box27686_21_gram880_checked

private def box27686_21_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram877_right.bind (run row27686Orientation.signs 32 0x7621213032106175817387a17621213032106175817387a176216175817387a1817387a1817387a176212130321061a581737653635287a15031a6212130321061a5a273527381732173a653635287a15371403121306320321043a7527381732173607287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_21_gram881_run0 : Option (Grid 12) := box27686_21_gram881_run0Rows.map Grid.ofRows
private theorem box27686_21_gram881_run0_eq : (box27686_21_gram877_right.bind (run row27686Orientation.signs 32 0x7621213032106175817387a17621213032106175817387a176216175817387a1817387a1817387a176212130321061a581737653635287a15031a6212130321061a5a273527381732173a653635287a15371403121306320321043a7527381732173607287a175a1a471a371537143717031)) = box27686_21_gram881_run0 := by decide +kernel

private def box27686_21_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram881_run0.bind (run row27686Orientation.signs 25 0x7621213032106175817387a17621213032106175817387a176216175817387a1817387a1817387a176212130321061a58173))).map Grid.toRows)
private def box27686_21_gram881_run32 : Option (Grid 12) := box27686_21_gram881_run32Rows.map Grid.ofRows
private theorem box27686_21_gram881_run32_eq : (box27686_21_gram881_run0.bind (run row27686Orientation.signs 25 0x7621213032106175817387a17621213032106175817387a176216175817387a1817387a1817387a176212130321061a58173)) = box27686_21_gram881_run32 := by decide +kernel

private theorem box27686_21_gram881_run : box27686_21_gram877_right.bind (run row27686Orientation.signs 57 0x7621213032106175817387a17621213032106175817387a176216175817387a1817387a1817387a176212130321061a581737653635287a15031a6212130321061a5a273527381732173a653635287a15371403121306320321043a7527381732173607287a175a1a471a371537143717031) = box27686_21_gram881_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x7621213032106175817387a17621213032106175817387a176216175817387a1817387a1817387a176212130321061a581737653635287a15031a6212130321061a5a273527381732173a653635287a15371403121306320321043a7527381732173607287a175a1a471a371537143717031 box27686_21_gram881_run0_eq (box27686_21_gram881_run32_eq)

private def box27686_21_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram881_run32 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram881_left : Option (Grid 12) := box27686_21_gram881_leftRows.map Grid.ofRows
private theorem box27686_21_gram881_left_eq : splitChild? row27686Orientation.signs box27686_21_gram881_run32 0 0 1 10 (104969822908416) false = box27686_21_gram881_left := by decide +kernel

private def box27686_21_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram881_run32 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram881_right : Option (Grid 12) := box27686_21_gram881_rightRows.map Grid.ofRows
private theorem box27686_21_gram881_right_eq : splitChild? row27686Orientation.signs box27686_21_gram881_run32 0 0 1 10 (104969822908416) true = box27686_21_gram881_right := by decide +kernel

private def box27686_21_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram881_left.bind (run row27686Orientation.signs 32 0x6453637273625362763254a17681a4614361649086b996b863b898b6b3a6ba86617581736072763287a1a6817681608186716371a62176219840964096b8b3a863a8ba8664a561a5527381738073605287a184a1a68160818671647154715371a621984084a7a68561758573a273527381738073507387a185a175a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram882_run0 : Option (Grid 12) := box27686_21_gram882_run0Rows.map Grid.ofRows
private theorem box27686_21_gram882_run0_eq : (box27686_21_gram881_left.bind (run row27686Orientation.signs 32 0x6453637273625362763254a17681a4614361649086b996b863b898b6b3a6ba86617581736072763287a1a6817681608186716371a62176219840964096b8b3a863a8ba8664a561a5527381738073605287a184a1a68160818671647154715371a621984084a7a68561758573a273527381738073507387a185a175a154a1a471a371)) = box27686_21_gram882_run0 := by decide +kernel

private def box27686_21_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram882_run0.bind (run row27686Orientation.signs 32 0x6453637273625362763254a17681a4614361649086b996b863b898b6b3a6ba86617581736072763287a1a6817681608186716371a62176219840964096b8b3a863a8))).map Grid.toRows)
private def box27686_21_gram882_run32 : Option (Grid 12) := box27686_21_gram882_run32Rows.map Grid.ofRows
private theorem box27686_21_gram882_run32_eq : (box27686_21_gram882_run0.bind (run row27686Orientation.signs 32 0x6453637273625362763254a17681a4614361649086b996b863b898b6b3a6ba86617581736072763287a1a6817681608186716371a62176219840964096b8b3a863a8)) = box27686_21_gram882_run32 := by decide +kernel

private def box27686_21_gram882_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram882_run32.bind (run row27686Orientation.signs 1 0x6453))).map Grid.toRows)
private def box27686_21_gram882_run64 : Option (Grid 12) := box27686_21_gram882_run64Rows.map Grid.ofRows
private theorem box27686_21_gram882_run64_eq : (box27686_21_gram882_run32.bind (run row27686Orientation.signs 1 0x6453)) = box27686_21_gram882_run64 := by decide +kernel

private theorem box27686_21_gram882_run : box27686_21_gram881_left.bind (run row27686Orientation.signs 65 0x6453637273625362763254a17681a4614361649086b996b863b898b6b3a6ba86617581736072763287a1a6817681608186716371a62176219840964096b8b3a863a8ba8664a561a5527381738073605287a184a1a68160818671647154715371a621984084a7a68561758573a273527381738073507387a185a175a154a1a471a371) = box27686_21_gram882_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x6453637273625362763254a17681a4614361649086b996b863b898b6b3a6ba86617581736072763287a1a6817681608186716371a62176219840964096b8b3a863a8ba8664a561a5527381738073605287a184a1a68160818671647154715371a621984084a7a68561758573a273527381738073507387a185a175a154a1a471a371 box27686_21_gram882_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x6453637273625362763254a17681a4614361649086b996b863b898b6b3a6ba86617581736072763287a1a6817681608186716371a62176219840964096b8b3a863a8 box27686_21_gram882_run32_eq (box27686_21_gram882_run64_eq))

def box27686_21_gram882 : Tree 12 := .close 65 0x6453637273625362763254a17681a4614361649086b996b863b898b6b3a6ba86617581736072763287a1a6817681608186716371a62176219840964096b8b3a863a8ba8664a561a5527381738073605287a184a1a68160818671647154715371a621984084a7a68561758573a273527381738073507387a185a175a154a1a471a371
private theorem box27686_21_gram882_checked : box27686_21_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram881_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram882_run (by decide +kernel)

private def box27686_21_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram881_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b686719840964096b88073605287a184a16481867184715031984082735273817387a184a164a1a67164715371403184a743a7617581738073507387a175a1a371))).map Grid.toRows)
private def box27686_21_gram883_run0 : Option (Grid 12) := box27686_21_gram883_run0Rows.map Grid.ofRows
private theorem box27686_21_gram883_run0_eq : (box27686_21_gram881_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b686719840964096b88073605287a184a16481867184715031984082735273817387a184a164a1a67164715371403184a743a7617581738073507387a175a1a371)) = box27686_21_gram883_run0 := by decide +kernel

private def box27686_21_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram883_run0.bind (run row27686Orientation.signs 5 0x8162826186b996b898b6))).map Grid.toRows)
private def box27686_21_gram883_run32 : Option (Grid 12) := box27686_21_gram883_run32Rows.map Grid.ofRows
private theorem box27686_21_gram883_run32_eq : (box27686_21_gram883_run0.bind (run row27686Orientation.signs 5 0x8162826186b996b898b6)) = box27686_21_gram883_run32 := by decide +kernel

private theorem box27686_21_gram883_run : box27686_21_gram881_right.bind (run row27686Orientation.signs 37 0x8162826186b996b898b686719840964096b88073605287a184a16481867184715031984082735273817387a184a164a1a67164715371403184a743a7617581738073507387a175a1a371) = box27686_21_gram883_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8162826186b996b898b686719840964096b88073605287a184a16481867184715031984082735273817387a184a164a1a67164715371403184a743a7617581738073507387a175a1a371 box27686_21_gram883_run0_eq (box27686_21_gram883_run32_eq)

def box27686_21_gram883 : Tree 12 := .close 37 0x8162826186b996b898b686719840964096b88073605287a184a16481867184715031984082735273817387a184a164a1a67164715371403184a743a7617581738073507387a175a1a371
private theorem box27686_21_gram883_checked : box27686_21_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram881_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram883_run (by decide +kernel)

def box27686_21_gram881 : Tree 12 := .split 57 0x7621213032106175817387a17621213032106175817387a176216175817387a1817387a1817387a176212130321061a581737653635287a15031a6212130321061a5a273527381732173a653635287a15371403121306320321043a7527381732173607287a175a1a471a371537143717031 1 10 (104969822908416) box27686_21_gram882 box27686_21_gram883
private theorem box27686_21_gram881_checked : box27686_21_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram877_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram881_run box27686_21_gram881_left_eq box27686_21_gram881_right_eq box27686_21_gram882_checked box27686_21_gram883_checked

def box27686_21_gram877 : Tree 12 := .split 9 0x21303210217332102130321087a32173a371 1 7 (-36381919437511) box27686_21_gram878 box27686_21_gram881
private theorem box27686_21_gram877_checked : box27686_21_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram869_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram877_run box27686_21_gram877_left_eq box27686_21_gram877_right_eq box27686_21_gram878_checked box27686_21_gram881_checked

def box27686_21_gram869 : Tree 12 := .split 13 0x213032102173213032102173213032102130321075a121303210 3 7 (53600824158824) box27686_21_gram870 box27686_21_gram877
theorem box27686_21_gram869_checked : box27686_21_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram857_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram869_run box27686_21_gram869_left_eq box27686_21_gram869_right_eq box27686_21_gram870_checked box27686_21_gram877_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
