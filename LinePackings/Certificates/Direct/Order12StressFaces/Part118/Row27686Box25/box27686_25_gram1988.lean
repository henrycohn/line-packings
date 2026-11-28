module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1962_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_25_gram1988_run0 : Option (Grid 12) := box27686_25_gram1988_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1988_run0_eq : (box27686_25_gram1962_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_25_gram1988_run0 := by decide +kernel

private theorem box27686_25_gram1988_run : box27686_25_gram1962_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_25_gram1988_run0 :=
  box27686_25_gram1988_run0_eq

private def box27686_25_gram1988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1988_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1988_left : Option (Grid 12) := box27686_25_gram1988_leftRows.map Grid.ofRows
private theorem box27686_25_gram1988_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1988_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1988_left := by decide +kernel

private def box27686_25_gram1988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1988_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1988_right : Option (Grid 12) := box27686_25_gram1988_rightRows.map Grid.ofRows
private theorem box27686_25_gram1988_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1988_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1988_right := by decide +kernel

private def box27686_25_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1988_left.bind (run row27686Orientation.signs 5 0x637253713270a0727031))).map Grid.toRows)
private def box27686_25_gram1989_run0 : Option (Grid 12) := box27686_25_gram1989_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1989_run0_eq : (box27686_25_gram1988_left.bind (run row27686Orientation.signs 5 0x637253713270a0727031)) = box27686_25_gram1989_run0 := by decide +kernel

private theorem box27686_25_gram1989_run : box27686_25_gram1988_left.bind (run row27686Orientation.signs 5 0x637253713270a0727031) = box27686_25_gram1989_run0 :=
  box27686_25_gram1989_run0_eq

private def box27686_25_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1989_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1989_left : Option (Grid 12) := box27686_25_gram1989_leftRows.map Grid.ofRows
private theorem box27686_25_gram1989_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1989_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1989_left := by decide +kernel

private def box27686_25_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1989_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1989_right : Option (Grid 12) := box27686_25_gram1989_rightRows.map Grid.ofRows
private theorem box27686_25_gram1989_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1989_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1989_right := by decide +kernel

private def box27686_25_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1989_left.bind (run row27686Orientation.signs 4 0x5273537175a1a471))).map Grid.toRows)
private def box27686_25_gram1990_run0 : Option (Grid 12) := box27686_25_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1990_run0_eq : (box27686_25_gram1989_left.bind (run row27686Orientation.signs 4 0x5273537175a1a471)) = box27686_25_gram1990_run0 := by decide +kernel

private theorem box27686_25_gram1990_run : box27686_25_gram1989_left.bind (run row27686Orientation.signs 4 0x5273537175a1a471) = box27686_25_gram1990_run0 :=
  box27686_25_gram1990_run0_eq

private def box27686_25_gram1990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1990_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1990_left : Option (Grid 12) := box27686_25_gram1990_leftRows.map Grid.ofRows
private theorem box27686_25_gram1990_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1990_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1990_left := by decide +kernel

private def box27686_25_gram1990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1990_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1990_right : Option (Grid 12) := box27686_25_gram1990_rightRows.map Grid.ofRows
private theorem box27686_25_gram1990_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1990_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1990_right := by decide +kernel

private def box27686_25_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1990_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186217621984096b884a7617582738173217387a19731862176219840321084a761a582738173217380737653914387a14031a621327043a761a587a3a2732173a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1991_run0 : Option (Grid 12) := box27686_25_gram1991_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1991_run0_eq : (box27686_25_gram1990_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186217621984096b884a7617582738173217387a19731862176219840321084a761a582738173217380737653914387a14031a621327043a761a587a3a2732173a6536352a3715371437170313270)) = box27686_25_gram1991_run0 := by decide +kernel

private def box27686_25_gram1991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1991_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b898b66175967186217621984096b884a761758273))).map Grid.toRows)
private def box27686_25_gram1991_run32 : Option (Grid 12) := box27686_25_gram1991_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1991_run32_eq : (box27686_25_gram1991_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b898b66175967186217621984096b884a761758273)) = box27686_25_gram1991_run32 := by decide +kernel

private theorem box27686_25_gram1991_run : box27686_25_gram1990_left.bind (run row27686Orientation.signs 47 0x70627681608186b996b898b66175967186217621984096b884a7617582738173217387a19731862176219840321084a761a582738173217380737653914387a14031a621327043a761a587a3a2732173a6536352a3715371437170313270) = box27686_25_gram1991_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x70627681608186b996b898b66175967186217621984096b884a7617582738173217387a19731862176219840321084a761a582738173217380737653914387a14031a621327043a761a587a3a2732173a6536352a3715371437170313270 box27686_25_gram1991_run0_eq (box27686_25_gram1991_run32_eq)

def box27686_25_gram1991 : Tree 12 := .close 47 0x70627681608186b996b898b66175967186217621984096b884a7617582738173217387a19731862176219840321084a761a582738173217380737653914387a14031a621327043a761a587a3a2732173a6536352a3715371437170313270
private theorem box27686_25_gram1991_checked : box27686_25_gram1991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1990_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1991_run (by decide +kernel)

private def box27686_25_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1990_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b898b66175967197318621762184a0984084a7617582738173217380739143904387a140317621327043a761a587a32173a073a6537653a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1992_run0 : Option (Grid 12) := box27686_25_gram1992_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1992_run0_eq : (box27686_25_gram1990_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b898b66175967197318621762184a0984084a7617582738173217380739143904387a140317621327043a761a587a32173a073a6537653a0726352a3715371437170313270)) = box27686_25_gram1992_run0 := by decide +kernel

private def box27686_25_gram1992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1992_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b69671637186217621984086b996b898b66175))).map Grid.toRows)
private def box27686_25_gram1992_run32 : Option (Grid 12) := box27686_25_gram1992_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1992_run32_eq : (box27686_25_gram1992_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b69671637186217621984086b996b898b66175)) = box27686_25_gram1992_run32 := by decide +kernel

private theorem box27686_25_gram1992_run : box27686_25_gram1990_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b69671637186217621984086b996b898b66175967197318621762184a0984084a7617582738173217380739143904387a140317621327043a761a587a32173a073a6537653a0726352a3715371437170313270) = box27686_25_gram1992_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b69671637186217621984086b996b898b66175967197318621762184a0984084a7617582738173217380739143904387a140317621327043a761a587a32173a073a6537653a0726352a3715371437170313270 box27686_25_gram1992_run0_eq (box27686_25_gram1992_run32_eq)

def box27686_25_gram1992 : Tree 12 := .close 45 0x63b996b8b39898b69671637186217621984086b996b898b66175967197318621762184a0984084a7617582738173217380739143904387a140317621327043a761a587a32173a073a6537653a0726352a3715371437170313270
private theorem box27686_25_gram1992_checked : box27686_25_gram1992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1990_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1992_run (by decide +kernel)

def box27686_25_gram1990 : Tree 12 := .split 4 0x5273537175a1a471 3 7 (61007627871623) box27686_25_gram1991 box27686_25_gram1992
private theorem box27686_25_gram1990_checked : box27686_25_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1989_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1990_run box27686_25_gram1990_left_eq box27686_25_gram1990_right_eq box27686_25_gram1991_checked box27686_25_gram1992_checked

private def box27686_25_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1989_right.bind (run row27686Orientation.signs 32 0x32a06175a273a0737051762132a06175a2732173762132a061a5a2732173a0735073a6537653635254715371705132a0a2735273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1993_run0 : Option (Grid 12) := box27686_25_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1993_run0_eq : (box27686_25_gram1989_right.bind (run row27686Orientation.signs 32 0x32a06175a273a0737051762132a06175a2732173762132a061a5a2732173a0735073a6537653635254715371705132a0a2735273a073507387a175a1a471a371)) = box27686_25_gram1993_run0 := by decide +kernel

private theorem box27686_25_gram1993_run : box27686_25_gram1989_right.bind (run row27686Orientation.signs 32 0x32a06175a273a0737051762132a06175a2732173762132a061a5a2732173a0735073a6537653635254715371705132a0a2735273a073507387a175a1a471a371) = box27686_25_gram1993_run0 :=
  box27686_25_gram1993_run0_eq

private def box27686_25_gram1993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1993_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1993_left : Option (Grid 12) := box27686_25_gram1993_leftRows.map Grid.ofRows
private theorem box27686_25_gram1993_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1993_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1993_left := by decide +kernel

private def box27686_25_gram1993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1993_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1993_right : Option (Grid 12) := box27686_25_gram1993_rightRows.map Grid.ofRows
private theorem box27686_25_gram1993_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1993_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1993_right := by decide +kernel

private def box27686_25_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1993_left.bind (run row27686Orientation.signs 26 0x86216175762182738173217387a132a08573a2738173914382a1403132a043a7957487a3a2732173a073a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1994_run0 : Option (Grid 12) := box27686_25_gram1994_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1994_run0_eq : (box27686_25_gram1993_left.bind (run row27686Orientation.signs 26 0x86216175762182738173217387a132a08573a2738173914382a1403132a043a7957487a3a2732173a073a072a371537143717031)) = box27686_25_gram1994_run0 := by decide +kernel

private theorem box27686_25_gram1994_run : box27686_25_gram1993_left.bind (run row27686Orientation.signs 26 0x86216175762182738173217387a132a08573a2738173914382a1403132a043a7957487a3a2732173a073a072a371537143717031) = box27686_25_gram1994_run0 :=
  box27686_25_gram1994_run0_eq

private def box27686_25_gram1994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1994_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1994_left : Option (Grid 12) := box27686_25_gram1994_leftRows.map Grid.ofRows
private theorem box27686_25_gram1994_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1994_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1994_left := by decide +kernel

private def box27686_25_gram1994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1994_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1994_right : Option (Grid 12) := box27686_25_gram1994_rightRows.map Grid.ofRows
private theorem box27686_25_gram1994_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1994_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1994_right := by decide +kernel

private def box27686_25_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1994_left.bind (run row27686Orientation.signs 32 0x819798b69783984387a196718471973186217621984086b984a798b6617587a382a380a3a2738173217398539543914375a196719571a4715471a3715371437197317621))).map Grid.toRows)
private def box27686_25_gram1995_run0 : Option (Grid 12) := box27686_25_gram1995_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1995_run0_eq : (box27686_25_gram1994_left.bind (run row27686Orientation.signs 32 0x819798b69783984387a196718471973186217621984086b984a798b6617587a382a380a3a2738173217398539543914375a196719571a4715471a3715371437197317621)) = box27686_25_gram1995_run0 := by decide +kernel

private def box27686_25_gram1995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1995_run0.bind (run row27686Orientation.signs 2 0x819798b6))).map Grid.toRows)
private def box27686_25_gram1995_run32 : Option (Grid 12) := box27686_25_gram1995_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1995_run32_eq : (box27686_25_gram1995_run0.bind (run row27686Orientation.signs 2 0x819798b6)) = box27686_25_gram1995_run32 := by decide +kernel

private theorem box27686_25_gram1995_run : box27686_25_gram1994_left.bind (run row27686Orientation.signs 34 0x819798b69783984387a196718471973186217621984086b984a798b6617587a382a380a3a2738173217398539543914375a196719571a4715471a3715371437197317621) = box27686_25_gram1995_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x819798b69783984387a196718471973186217621984086b984a798b6617587a382a380a3a2738173217398539543914375a196719571a4715471a3715371437197317621 box27686_25_gram1995_run0_eq (box27686_25_gram1995_run32_eq)

def box27686_25_gram1995 : Tree 12 := .close 34 0x819798b69783984387a196718471973186217621984086b984a798b6617587a382a380a3a2738173217398539543914375a196719571a4715471a3715371437197317621
private theorem box27686_25_gram1995_checked : box27686_25_gram1995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1994_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1995_run (by decide +kernel)

private def box27686_25_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1994_right.bind (run row27686Orientation.signs 12 0x96b898b69871967186719731617587a39143a37143717621))).map Grid.toRows)
private def box27686_25_gram1996_run0 : Option (Grid 12) := box27686_25_gram1996_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1996_run0_eq : (box27686_25_gram1994_right.bind (run row27686Orientation.signs 12 0x96b898b69871967186719731617587a39143a37143717621)) = box27686_25_gram1996_run0 := by decide +kernel

private theorem box27686_25_gram1996_run : box27686_25_gram1994_right.bind (run row27686Orientation.signs 12 0x96b898b69871967186719731617587a39143a37143717621) = box27686_25_gram1996_run0 :=
  box27686_25_gram1996_run0_eq

def box27686_25_gram1996 : Tree 12 := .close 12 0x96b898b69871967186719731617587a39143a37143717621
private theorem box27686_25_gram1996_checked : box27686_25_gram1996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1994_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1996_run (by decide +kernel)

def box27686_25_gram1994 : Tree 12 := .split 26 0x86216175762182738173217387a132a08573a2738173914382a1403132a043a7957487a3a2732173a073a072a371537143717031 1 7 (-44146443623975) box27686_25_gram1995 box27686_25_gram1996
private theorem box27686_25_gram1994_checked : box27686_25_gram1994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1993_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1994_run box27686_25_gram1994_left_eq box27686_25_gram1994_right_eq box27686_25_gram1995_checked box27686_25_gram1996_checked

private def box27686_25_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1993_right.bind (run row27686Orientation.signs 32 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a3217396718621762198a032a086b998b6617582a3a27381732173807387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a7957487a3a2732173a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1997_run0 : Option (Grid 12) := box27686_25_gram1997_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1997_run0_eq : (box27686_25_gram1993_right.bind (run row27686Orientation.signs 32 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a3217396718621762198a032a086b998b6617582a3a27381732173807387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a7957487a3a2732173a0739143a072a371537143717031)) = box27686_25_gram1997_run0 := by decide +kernel

private def box27686_25_gram1997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1997_run0.bind (run row27686Orientation.signs 32 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a3217396718621762198a032a086b998b6617582a3a27381732173807387a1967197318621762198a032a0))).map Grid.toRows)
private def box27686_25_gram1997_run32 : Option (Grid 12) := box27686_25_gram1997_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1997_run32_eq : (box27686_25_gram1997_run0.bind (run row27686Orientation.signs 32 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a3217396718621762198a032a086b998b6617582a3a27381732173807387a1967197318621762198a032a0)) = box27686_25_gram1997_run32 := by decide +kernel

private def box27686_25_gram1997_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1997_run32.bind (run row27686Orientation.signs 15 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b9))).map Grid.toRows)
private def box27686_25_gram1997_run64 : Option (Grid 12) := box27686_25_gram1997_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1997_run64_eq : (box27686_25_gram1997_run32.bind (run row27686Orientation.signs 15 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b9)) = box27686_25_gram1997_run64 := by decide +kernel

private theorem box27686_25_gram1997_run : box27686_25_gram1993_right.bind (run row27686Orientation.signs 79 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a3217396718621762198a032a086b998b6617582a3a27381732173807387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a7957487a3a2732173a0739143a072a371537143717031) = box27686_25_gram1997_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a3217396718621762198a032a086b998b6617582a3a27381732173807387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a7957487a3a2732173a0739143a072a371537143717031 box27686_25_gram1997_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a3217396718621762198a032a086b998b6617582a3a27381732173807387a1967197318621762198a032a0 box27686_25_gram1997_run32_eq (box27686_25_gram1997_run64_eq))

def box27686_25_gram1997 : Tree 12 := .close 79 0x8176617587a376a375a371a3a6738173a653a382873276326371826186b963b996b8b39898b69671862186b996b898b6617582a3217396718621762198a032a086b998b6617582a3a27381732173807387a1967197318621762198a032a0a940617582a3a273827381732173a073807397539543914382a195717051973150314031762132a043a7957487a3a2732173a0739143a072a371537143717031
private theorem box27686_25_gram1997_checked : box27686_25_gram1997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1993_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1997_run (by decide +kernel)

def box27686_25_gram1993 : Tree 12 := .split 32 0x32a06175a273a0737051762132a06175a2732173762132a061a5a2732173a0735073a6537653635254715371705132a0a2735273a073507387a175a1a471a371 3 7 (61007627871623) box27686_25_gram1994 box27686_25_gram1997
private theorem box27686_25_gram1993_checked : box27686_25_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1989_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1993_run box27686_25_gram1993_left_eq box27686_25_gram1993_right_eq box27686_25_gram1994_checked box27686_25_gram1997_checked

def box27686_25_gram1989 : Tree 12 := .split 5 0x637253713270a0727031 1 10 (128847213238437) box27686_25_gram1990 box27686_25_gram1993
private theorem box27686_25_gram1989_checked : box27686_25_gram1989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1988_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1989_run box27686_25_gram1989_left_eq box27686_25_gram1989_right_eq box27686_25_gram1990_checked box27686_25_gram1993_checked

private def box27686_25_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1988_right.bind (run row27686Orientation.signs 17 0x61a5a653765363523210527321732130632032102173607275a15471537143717031))).map Grid.toRows)
private def box27686_25_gram1998_run0 : Option (Grid 12) := box27686_25_gram1998_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1998_run0_eq : (box27686_25_gram1988_right.bind (run row27686Orientation.signs 17 0x61a5a653765363523210527321732130632032102173607275a15471537143717031)) = box27686_25_gram1998_run0 := by decide +kernel

private theorem box27686_25_gram1998_run : box27686_25_gram1988_right.bind (run row27686Orientation.signs 17 0x61a5a653765363523210527321732130632032102173607275a15471537143717031) = box27686_25_gram1998_run0 :=
  box27686_25_gram1998_run0_eq

private def box27686_25_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1998_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1998_left : Option (Grid 12) := box27686_25_gram1998_leftRows.map Grid.ofRows
private theorem box27686_25_gram1998_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1998_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1998_left := by decide +kernel

private def box27686_25_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1998_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1998_right : Option (Grid 12) := box27686_25_gram1998_rightRows.map Grid.ofRows
private theorem box27686_25_gram1998_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1998_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1998_right := by decide +kernel

private def box27686_25_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1998_left.bind (run row27686Orientation.signs 3 0x954175a154a1))).map Grid.toRows)
private def box27686_25_gram1999_run0 : Option (Grid 12) := box27686_25_gram1999_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1999_run0_eq : (box27686_25_gram1998_left.bind (run row27686Orientation.signs 3 0x954175a154a1)) = box27686_25_gram1999_run0 := by decide +kernel

private theorem box27686_25_gram1999_run : box27686_25_gram1998_left.bind (run row27686Orientation.signs 3 0x954175a154a1) = box27686_25_gram1999_run0 :=
  box27686_25_gram1999_run0_eq

private def box27686_25_gram1999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1999_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1999_left : Option (Grid 12) := box27686_25_gram1999_leftRows.map Grid.ofRows
private theorem box27686_25_gram1999_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1999_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1999_left := by decide +kernel

private def box27686_25_gram1999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1999_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1999_right : Option (Grid 12) := box27686_25_gram1999_rightRows.map Grid.ofRows
private theorem box27686_25_gram1999_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1999_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1999_right := by decide +kernel

private def box27686_25_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1999_left.bind (run row27686Orientation.signs 32 0x96b898b6862196b898b6967561758273217386217621321096b898b6967561758273217386217621321096b898b62173862196b898b6967561758273862176219840321084a76175827381732173807387a176213210957481732173975387a182a196719541973176213210617581732173975395439143403176212130321043a787a32173a37153717031))).map Grid.toRows)
private def box27686_25_gram2000_run0 : Option (Grid 12) := box27686_25_gram2000_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2000_run0_eq : (box27686_25_gram1999_left.bind (run row27686Orientation.signs 32 0x96b898b6862196b898b6967561758273217386217621321096b898b6967561758273217386217621321096b898b62173862196b898b6967561758273862176219840321084a76175827381732173807387a176213210957481732173975387a182a196719541973176213210617581732173975395439143403176212130321043a787a32173a37153717031)) = box27686_25_gram2000_run0 := by decide +kernel

private def box27686_25_gram2000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2000_run0.bind (run row27686Orientation.signs 32 0x96b898b6862196b898b6967561758273217386217621321096b898b6967561758273217386217621321096b898b62173862196b898b6967561758273862176219840321084a7617582738173))).map Grid.toRows)
private def box27686_25_gram2000_run32 : Option (Grid 12) := box27686_25_gram2000_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2000_run32_eq : (box27686_25_gram2000_run0.bind (run row27686Orientation.signs 32 0x96b898b6862196b898b6967561758273217386217621321096b898b6967561758273217386217621321096b898b62173862196b898b6967561758273862176219840321084a7617582738173)) = box27686_25_gram2000_run32 := by decide +kernel

private def box27686_25_gram2000_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2000_run32.bind (run row27686Orientation.signs 6 0x96b898b6862196b898b69675))).map Grid.toRows)
private def box27686_25_gram2000_run64 : Option (Grid 12) := box27686_25_gram2000_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2000_run64_eq : (box27686_25_gram2000_run32.bind (run row27686Orientation.signs 6 0x96b898b6862196b898b69675)) = box27686_25_gram2000_run64 := by decide +kernel

private theorem box27686_25_gram2000_run : box27686_25_gram1999_left.bind (run row27686Orientation.signs 70 0x96b898b6862196b898b6967561758273217386217621321096b898b6967561758273217386217621321096b898b62173862196b898b6967561758273862176219840321084a76175827381732173807387a176213210957481732173975387a182a196719541973176213210617581732173975395439143403176212130321043a787a32173a37153717031) = box27686_25_gram2000_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x96b898b6862196b898b6967561758273217386217621321096b898b6967561758273217386217621321096b898b62173862196b898b6967561758273862176219840321084a76175827381732173807387a176213210957481732173975387a182a196719541973176213210617581732173975395439143403176212130321043a787a32173a37153717031 box27686_25_gram2000_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x96b898b6862196b898b6967561758273217386217621321096b898b6967561758273217386217621321096b898b62173862196b898b6967561758273862176219840321084a7617582738173 box27686_25_gram2000_run32_eq (box27686_25_gram2000_run64_eq))

private def box27686_25_gram2000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2000_run64 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram2000_left : Option (Grid 12) := box27686_25_gram2000_leftRows.map Grid.ofRows
private theorem box27686_25_gram2000_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2000_run64 0 0 1 7 (-32805470775377) false = box27686_25_gram2000_left := by decide +kernel

private def box27686_25_gram2000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2000_run64 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram2000_right : Option (Grid 12) := box27686_25_gram2000_rightRows.map Grid.ofRows
private theorem box27686_25_gram2000_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2000_run64 0 0 1 7 (-32805470775377) true = box27686_25_gram2000_right := by decide +kernel

private def box27686_25_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2000_left.bind (run row27686Orientation.signs 26 0x7632768163717621321086b963b996b8b39898b69675617587a3817321739753954387a175a15471a37153714371973176213210))).map Grid.toRows)
private def box27686_25_gram2001_run0 : Option (Grid 12) := box27686_25_gram2001_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2001_run0_eq : (box27686_25_gram2000_left.bind (run row27686Orientation.signs 26 0x7632768163717621321086b963b996b8b39898b69675617587a3817321739753954387a175a15471a37153714371973176213210)) = box27686_25_gram2001_run0 := by decide +kernel

private theorem box27686_25_gram2001_run : box27686_25_gram2000_left.bind (run row27686Orientation.signs 26 0x7632768163717621321086b963b996b8b39898b69675617587a3817321739753954387a175a15471a37153714371973176213210) = box27686_25_gram2001_run0 :=
  box27686_25_gram2001_run0_eq

def box27686_25_gram2001 : Tree 12 := .close 26 0x7632768163717621321086b963b996b8b39898b69675617587a3817321739753954387a175a15471a37153714371973176213210
private theorem box27686_25_gram2001_checked : box27686_25_gram2001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2000_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2001_run (by decide +kernel)

private def box27686_25_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2000_right.bind (run row27686Orientation.signs 25 0x76327681637186b963b996b8b39898b696756175957487a3817397539743954387a175a186715471a3715371437197317621))).map Grid.toRows)
private def box27686_25_gram2002_run0 : Option (Grid 12) := box27686_25_gram2002_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2002_run0_eq : (box27686_25_gram2000_right.bind (run row27686Orientation.signs 25 0x76327681637186b963b996b8b39898b696756175957487a3817397539743954387a175a186715471a3715371437197317621)) = box27686_25_gram2002_run0 := by decide +kernel

private theorem box27686_25_gram2002_run : box27686_25_gram2000_right.bind (run row27686Orientation.signs 25 0x76327681637186b963b996b8b39898b696756175957487a3817397539743954387a175a186715471a3715371437197317621) = box27686_25_gram2002_run0 :=
  box27686_25_gram2002_run0_eq

def box27686_25_gram2002 : Tree 12 := .close 25 0x76327681637186b963b996b8b39898b696756175957487a3817397539743954387a175a186715471a3715371437197317621
private theorem box27686_25_gram2002_checked : box27686_25_gram2002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2000_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2002_run (by decide +kernel)

def box27686_25_gram2000 : Tree 12 := .split 70 0x96b898b6862196b898b6967561758273217386217621321096b898b6967561758273217386217621321096b898b62173862196b898b6967561758273862176219840321084a76175827381732173807387a176213210957481732173975387a182a196719541973176213210617581732173975395439143403176212130321043a787a32173a37153717031 1 7 (-32805470775377) box27686_25_gram2001 box27686_25_gram2002
private theorem box27686_25_gram2000_checked : box27686_25_gram2000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1999_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2000_run box27686_25_gram2000_left_eq box27686_25_gram2000_right_eq box27686_25_gram2001_checked box27686_25_gram2002_checked

private def box27686_25_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1999_right.bind (run row27686Orientation.signs 32 0x96b898b6967561758671762196b898b66175217386717621321096b898b696756175217386717621321096b898b696756175217386717621321096b898b6967561752173867176219840321096b884a781732173807387a186719840321084a76175817321738073975387a19671954197317621321061758173217397539543914387a14031762132a043a787a3a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_25_gram2003_run0 : Option (Grid 12) := box27686_25_gram2003_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2003_run0_eq : (box27686_25_gram1999_right.bind (run row27686Orientation.signs 32 0x96b898b6967561758671762196b898b66175217386717621321096b898b696756175217386717621321096b898b696756175217386717621321096b898b6967561752173867176219840321096b884a781732173807387a186719840321084a76175817321738073975387a19671954197317621321061758173217397539543914387a14031762132a043a787a3a2732173a073a072a37143717031)) = box27686_25_gram2003_run0 := by decide +kernel

private def box27686_25_gram2003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2003_run0.bind (run row27686Orientation.signs 32 0x96b898b6967561758671762196b898b66175217386717621321096b898b696756175217386717621321096b898b696756175217386717621321096b898b6967561752173867176219840321096b884a781732173807387a186719840))).map Grid.toRows)
private def box27686_25_gram2003_run32 : Option (Grid 12) := box27686_25_gram2003_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2003_run32_eq : (box27686_25_gram2003_run0.bind (run row27686Orientation.signs 32 0x96b898b6967561758671762196b898b66175217386717621321096b898b696756175217386717621321096b898b696756175217386717621321096b898b6967561752173867176219840321096b884a781732173807387a186719840)) = box27686_25_gram2003_run32 := by decide +kernel

private def box27686_25_gram2003_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2003_run32.bind (run row27686Orientation.signs 14 0x96b898b6967561758671762196b898b66175217386717621321096b8))).map Grid.toRows)
private def box27686_25_gram2003_run64 : Option (Grid 12) := box27686_25_gram2003_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2003_run64_eq : (box27686_25_gram2003_run32.bind (run row27686Orientation.signs 14 0x96b898b6967561758671762196b898b66175217386717621321096b8)) = box27686_25_gram2003_run64 := by decide +kernel

private theorem box27686_25_gram2003_run : box27686_25_gram1999_right.bind (run row27686Orientation.signs 78 0x96b898b6967561758671762196b898b66175217386717621321096b898b696756175217386717621321096b898b696756175217386717621321096b898b6967561752173867176219840321096b884a781732173807387a186719840321084a76175817321738073975387a19671954197317621321061758173217397539543914387a14031762132a043a787a3a2732173a073a072a37143717031) = box27686_25_gram2003_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x96b898b6967561758671762196b898b66175217386717621321096b898b696756175217386717621321096b898b696756175217386717621321096b898b6967561752173867176219840321096b884a781732173807387a186719840321084a76175817321738073975387a19671954197317621321061758173217397539543914387a14031762132a043a787a3a2732173a073a072a37143717031 box27686_25_gram2003_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x96b898b6967561758671762196b898b66175217386717621321096b898b696756175217386717621321096b898b696756175217386717621321096b898b6967561752173867176219840321096b884a781732173807387a186719840 box27686_25_gram2003_run32_eq (box27686_25_gram2003_run64_eq))

private def box27686_25_gram2003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2003_run64 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram2003_left : Option (Grid 12) := box27686_25_gram2003_leftRows.map Grid.ofRows
private theorem box27686_25_gram2003_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2003_run64 0 0 1 7 (-32805470775377) false = box27686_25_gram2003_left := by decide +kernel

private def box27686_25_gram2003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2003_run64 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram2003_right : Option (Grid 12) := box27686_25_gram2003_rightRows.map Grid.ofRows
private theorem box27686_25_gram2003_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2003_run64 0 0 1 7 (-32805470775377) true = box27686_25_gram2003_right := by decide +kernel

private def box27686_25_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2003_left.bind (run row27686Orientation.signs 30 0x763276816371762132a086b963b996b8b39898b69675617587a3a27381732173a07397539543a07275a186715471a371537143719731703176213210))).map Grid.toRows)
private def box27686_25_gram2004_run0 : Option (Grid 12) := box27686_25_gram2004_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2004_run0_eq : (box27686_25_gram2003_left.bind (run row27686Orientation.signs 30 0x763276816371762132a086b963b996b8b39898b69675617587a3a27381732173a07397539543a07275a186715471a371537143719731703176213210)) = box27686_25_gram2004_run0 := by decide +kernel

private theorem box27686_25_gram2004_run : box27686_25_gram2003_left.bind (run row27686Orientation.signs 30 0x763276816371762132a086b963b996b8b39898b69675617587a3a27381732173a07397539543a07275a186715471a371537143719731703176213210) = box27686_25_gram2004_run0 :=
  box27686_25_gram2004_run0_eq

def box27686_25_gram2004 : Tree 12 := .close 30 0x763276816371762132a086b963b996b8b39898b69675617587a3a27381732173a07397539543a07275a186715471a371537143719731703176213210
private theorem box27686_25_gram2004_checked : box27686_25_gram2004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2003_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2004_run (by decide +kernel)

private def box27686_25_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2003_right.bind (run row27686Orientation.signs 27 0x7632768132a086b963b996b8b39898b6967563756175957487a3a273817397539543a07287a175a186715471a3715371437170317621))).map Grid.toRows)
private def box27686_25_gram2005_run0 : Option (Grid 12) := box27686_25_gram2005_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2005_run0_eq : (box27686_25_gram2003_right.bind (run row27686Orientation.signs 27 0x7632768132a086b963b996b8b39898b6967563756175957487a3a273817397539543a07287a175a186715471a3715371437170317621)) = box27686_25_gram2005_run0 := by decide +kernel

private theorem box27686_25_gram2005_run : box27686_25_gram2003_right.bind (run row27686Orientation.signs 27 0x7632768132a086b963b996b8b39898b6967563756175957487a3a273817397539543a07287a175a186715471a3715371437170317621) = box27686_25_gram2005_run0 :=
  box27686_25_gram2005_run0_eq

def box27686_25_gram2005 : Tree 12 := .close 27 0x7632768132a086b963b996b8b39898b6967563756175957487a3a273817397539543a07287a175a186715471a3715371437170317621
private theorem box27686_25_gram2005_checked : box27686_25_gram2005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2003_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2005_run (by decide +kernel)

def box27686_25_gram2003 : Tree 12 := .split 78 0x96b898b6967561758671762196b898b66175217386717621321096b898b696756175217386717621321096b898b696756175217386717621321096b898b6967561752173867176219840321096b884a781732173807387a186719840321084a76175817321738073975387a19671954197317621321061758173217397539543914387a14031762132a043a787a3a2732173a073a072a37143717031 1 7 (-32805470775377) box27686_25_gram2004 box27686_25_gram2005
private theorem box27686_25_gram2003_checked : box27686_25_gram2003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1999_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2003_run box27686_25_gram2003_left_eq box27686_25_gram2003_right_eq box27686_25_gram2004_checked box27686_25_gram2005_checked

def box27686_25_gram1999 : Tree 12 := .split 3 0x954175a154a1 3 7 (61007627871623) box27686_25_gram2000 box27686_25_gram2003
private theorem box27686_25_gram1999_checked : box27686_25_gram1999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1998_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1999_run box27686_25_gram1999_left_eq box27686_25_gram1999_right_eq box27686_25_gram2000_checked box27686_25_gram2003_checked

private def box27686_25_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1998_right.bind (run row27686Orientation.signs 3 0x87a175a154a1))).map Grid.toRows)
private def box27686_25_gram2006_run0 : Option (Grid 12) := box27686_25_gram2006_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2006_run0_eq : (box27686_25_gram1998_right.bind (run row27686Orientation.signs 3 0x87a175a154a1)) = box27686_25_gram2006_run0 := by decide +kernel

private theorem box27686_25_gram2006_run : box27686_25_gram1998_right.bind (run row27686Orientation.signs 3 0x87a175a154a1) = box27686_25_gram2006_run0 :=
  box27686_25_gram2006_run0_eq

private def box27686_25_gram2006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2006_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram2006_left : Option (Grid 12) := box27686_25_gram2006_leftRows.map Grid.ofRows
private theorem box27686_25_gram2006_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2006_run0 0 0 3 7 (61007627871623) false = box27686_25_gram2006_left := by decide +kernel

private def box27686_25_gram2006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2006_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram2006_right : Option (Grid 12) := box27686_25_gram2006_rightRows.map Grid.ofRows
private theorem box27686_25_gram2006_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2006_run0 0 0 3 7 (61007627871623) true = box27686_25_gram2006_right := by decide +kernel

private def box27686_25_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2006_left.bind (run row27686Orientation.signs 13 0x617521734031762132a043a787a3a2732173a073a072a3717031))).map Grid.toRows)
private def box27686_25_gram2007_run0 : Option (Grid 12) := box27686_25_gram2007_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2007_run0_eq : (box27686_25_gram2006_left.bind (run row27686Orientation.signs 13 0x617521734031762132a043a787a3a2732173a073a072a3717031)) = box27686_25_gram2007_run0 := by decide +kernel

private theorem box27686_25_gram2007_run : box27686_25_gram2006_left.bind (run row27686Orientation.signs 13 0x617521734031762132a043a787a3a2732173a073a072a3717031) = box27686_25_gram2007_run0 :=
  box27686_25_gram2007_run0_eq

private def box27686_25_gram2007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2007_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram2007_left : Option (Grid 12) := box27686_25_gram2007_leftRows.map Grid.ofRows
private theorem box27686_25_gram2007_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2007_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram2007_left := by decide +kernel

private def box27686_25_gram2007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2007_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram2007_right : Option (Grid 12) := box27686_25_gram2007_rightRows.map Grid.ofRows
private theorem box27686_25_gram2007_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2007_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram2007_right := by decide +kernel

private def box27686_25_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2007_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671867163719731762198a0a940617587a380a381732173a073807391439043a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_25_gram2008_run0 : Option (Grid 12) := box27686_25_gram2008_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2008_run0_eq : (box27686_25_gram2007_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671867163719731762198a0a940617587a380a381732173a073807391439043a07275a1a471a371437170317621)) = box27686_25_gram2008_run0 := by decide +kernel

private theorem box27686_25_gram2008_run : box27686_25_gram2007_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671867163719731762198a0a940617587a380a381732173a073807391439043a07275a1a471a371437170317621) = box27686_25_gram2008_run0 :=
  box27686_25_gram2008_run0_eq

def box27686_25_gram2008 : Tree 12 := .close 27 0x63b996b8b39898b69671867163719731762198a0a940617587a380a381732173a073807391439043a07275a1a471a371437170317621
private theorem box27686_25_gram2008_checked : box27686_25_gram2008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2007_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2008_run (by decide +kernel)

private def box27686_25_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2007_right.bind (run row27686Orientation.signs 32 0x862186b996b898b698a5967586756175a97487a385a382a38573a2738273817321739753a37287a175a153719541854153419731762132a0a17487a3a2732173a0739143a07275a1a47184715471a37143717031))).map Grid.toRows)
private def box27686_25_gram2009_run0 : Option (Grid 12) := box27686_25_gram2009_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2009_run0_eq : (box27686_25_gram2007_right.bind (run row27686Orientation.signs 32 0x862186b996b898b698a5967586756175a97487a385a382a38573a2738273817321739753a37287a175a153719541854153419731762132a0a17487a3a2732173a0739143a07275a1a47184715471a37143717031)) = box27686_25_gram2009_run0 := by decide +kernel

private def box27686_25_gram2009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2009_run0.bind (run row27686Orientation.signs 10 0x862186b996b898b698a5967586756175a97487a3))).map Grid.toRows)
private def box27686_25_gram2009_run32 : Option (Grid 12) := box27686_25_gram2009_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2009_run32_eq : (box27686_25_gram2009_run0.bind (run row27686Orientation.signs 10 0x862186b996b898b698a5967586756175a97487a3)) = box27686_25_gram2009_run32 := by decide +kernel

private theorem box27686_25_gram2009_run : box27686_25_gram2007_right.bind (run row27686Orientation.signs 42 0x862186b996b898b698a5967586756175a97487a385a382a38573a2738273817321739753a37287a175a153719541854153419731762132a0a17487a3a2732173a0739143a07275a1a47184715471a37143717031) = box27686_25_gram2009_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862186b996b898b698a5967586756175a97487a385a382a38573a2738273817321739753a37287a175a153719541854153419731762132a0a17487a3a2732173a0739143a07275a1a47184715471a37143717031 box27686_25_gram2009_run0_eq (box27686_25_gram2009_run32_eq)

def box27686_25_gram2009 : Tree 12 := .close 42 0x862186b996b898b698a5967586756175a97487a385a382a38573a2738273817321739753a37287a175a153719541854153419731762132a0a17487a3a2732173a0739143a07275a1a47184715471a37143717031
private theorem box27686_25_gram2009_checked : box27686_25_gram2009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2007_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2009_run (by decide +kernel)

def box27686_25_gram2007 : Tree 12 := .split 13 0x617521734031762132a043a787a3a2732173a073a072a3717031 1 7 (-32805470775377) box27686_25_gram2008 box27686_25_gram2009
private theorem box27686_25_gram2007_checked : box27686_25_gram2007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2006_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2007_run box27686_25_gram2007_left_eq box27686_25_gram2007_right_eq box27686_25_gram2008_checked box27686_25_gram2009_checked

private def box27686_25_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2006_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621984086b996b884a798b6617587a381738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a14031762132a043a7a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_25_gram2010_run0 : Option (Grid 12) := box27686_25_gram2010_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2010_run0_eq : (box27686_25_gram2006_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621984086b996b884a798b6617587a381738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a14031762132a043a7a2732173a073a072a37143717031)) = box27686_25_gram2010_run0 := by decide +kernel

private def box27686_25_gram2010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2010_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6967163718621984086b996b884a798b6617587a381738073a37287a196718621762132a0984084a7617587a3))).map Grid.toRows)
private def box27686_25_gram2010_run32 : Option (Grid 12) := box27686_25_gram2010_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2010_run32_eq : (box27686_25_gram2010_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6967163718621984086b996b884a798b6617587a381738073a37287a196718621762132a0984084a7617587a3)) = box27686_25_gram2010_run32 := by decide +kernel

private theorem box27686_25_gram2010_run : box27686_25_gram2006_right.bind (run row27686Orientation.signs 58 0x63b996b8b39898b6967163718621984086b996b884a798b6617587a381738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a14031762132a043a7a2732173a073a072a37143717031) = box27686_25_gram2010_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b6967163718621984086b996b884a798b6617587a381738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a14031762132a043a7a2732173a073a072a37143717031 box27686_25_gram2010_run0_eq (box27686_25_gram2010_run32_eq)

def box27686_25_gram2010 : Tree 12 := .close 58 0x63b996b8b39898b6967163718621984086b996b884a798b6617587a381738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a14031762132a043a7a2732173a073a072a37143717031
private theorem box27686_25_gram2010_checked : box27686_25_gram2010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2006_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2010_run (by decide +kernel)

def box27686_25_gram2006 : Tree 12 := .split 3 0x87a175a154a1 3 7 (61007627871623) box27686_25_gram2007 box27686_25_gram2010
private theorem box27686_25_gram2006_checked : box27686_25_gram2006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1998_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2006_run box27686_25_gram2006_left_eq box27686_25_gram2006_right_eq box27686_25_gram2007_checked box27686_25_gram2010_checked

def box27686_25_gram1998 : Tree 12 := .split 17 0x61a5a653765363523210527321732130632032102173607275a15471537143717031 1 10 (128847213238437) box27686_25_gram1999 box27686_25_gram2006
private theorem box27686_25_gram1998_checked : box27686_25_gram1998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1988_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1998_run box27686_25_gram1998_left_eq box27686_25_gram1998_right_eq box27686_25_gram1999_checked box27686_25_gram2006_checked

def box27686_25_gram1988 : Tree 12 := .split 2 0x43a7a371 1 7 (-38475957199676) box27686_25_gram1989 box27686_25_gram1998
theorem box27686_25_gram1988_checked : box27686_25_gram1988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1962_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1988_run box27686_25_gram1988_left_eq box27686_25_gram1988_right_eq box27686_25_gram1989_checked box27686_25_gram1998_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
