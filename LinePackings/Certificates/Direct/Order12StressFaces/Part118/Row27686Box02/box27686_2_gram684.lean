module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram642_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_2_gram684_run0 : Option (Grid 12) := box27686_2_gram684_run0Rows.map Grid.ofRows
private theorem box27686_2_gram684_run0_eq : (box27686_2_gram642_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_2_gram684_run0 := by decide +kernel

private theorem box27686_2_gram684_run : box27686_2_gram642_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_2_gram684_run0 :=
  box27686_2_gram684_run0_eq

private def box27686_2_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram684_run0 0 0 3 7 (83039566869948) false).map Grid.toRows)
private def box27686_2_gram684_left : Option (Grid 12) := box27686_2_gram684_leftRows.map Grid.ofRows
private theorem box27686_2_gram684_left_eq : splitChild? row27686Orientation.signs box27686_2_gram684_run0 0 0 3 7 (83039566869948) false = box27686_2_gram684_left := by decide +kernel

private def box27686_2_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram684_run0 0 0 3 7 (83039566869948) true).map Grid.toRows)
private def box27686_2_gram684_right : Option (Grid 12) := box27686_2_gram684_rightRows.map Grid.ofRows
private theorem box27686_2_gram684_right_eq : splitChild? row27686Orientation.signs box27686_2_gram684_run0 0 0 3 7 (83039566869948) true = box27686_2_gram684_right := by decide +kernel

private def box27686_2_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram684_left.bind (run row27686Orientation.signs 3 0x9541547175a3))).map Grid.toRows)
private def box27686_2_gram685_run0 : Option (Grid 12) := box27686_2_gram685_run0Rows.map Grid.ofRows
private theorem box27686_2_gram685_run0_eq : (box27686_2_gram684_left.bind (run row27686Orientation.signs 3 0x9541547175a3)) = box27686_2_gram685_run0 := by decide +kernel

private theorem box27686_2_gram685_run : box27686_2_gram684_left.bind (run row27686Orientation.signs 3 0x9541547175a3) = box27686_2_gram685_run0 :=
  box27686_2_gram685_run0_eq

private def box27686_2_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram685_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram685_left : Option (Grid 12) := box27686_2_gram685_leftRows.map Grid.ofRows
private theorem box27686_2_gram685_left_eq : splitChild? row27686Orientation.signs box27686_2_gram685_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram685_left := by decide +kernel

private def box27686_2_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram685_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram685_right : Option (Grid 12) := box27686_2_gram685_rightRows.map Grid.ofRows
private theorem box27686_2_gram685_right_eq : splitChild? row27686Orientation.signs box27686_2_gram685_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram685_right := by decide +kernel

private def box27686_2_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram685_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531))).map Grid.toRows)
private def box27686_2_gram686_run0 : Option (Grid 12) := box27686_2_gram686_run0Rows.map Grid.ofRows
private theorem box27686_2_gram686_run0_eq : (box27686_2_gram685_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531)) = box27686_2_gram686_run0 := by decide +kernel

private theorem box27686_2_gram686_run : box27686_2_gram685_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531) = box27686_2_gram686_run0 :=
  box27686_2_gram686_run0_eq

def box27686_2_gram686 : Tree 12 := .close 5 0xa751753171a5a1757531
private theorem box27686_2_gram686_checked : box27686_2_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram685_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram686_run (by decide +kernel)

private def box27686_2_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram685_right.bind (run row27686Orientation.signs 3 0x327050737031))).map Grid.toRows)
private def box27686_2_gram687_run0 : Option (Grid 12) := box27686_2_gram687_run0Rows.map Grid.ofRows
private theorem box27686_2_gram687_run0_eq : (box27686_2_gram685_right.bind (run row27686Orientation.signs 3 0x327050737031)) = box27686_2_gram687_run0 := by decide +kernel

private theorem box27686_2_gram687_run : box27686_2_gram685_right.bind (run row27686Orientation.signs 3 0x327050737031) = box27686_2_gram687_run0 :=
  box27686_2_gram687_run0_eq

private def box27686_2_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram687_run0 0 0 1 10 (180504801797875) false).map Grid.toRows)
private def box27686_2_gram687_left : Option (Grid 12) := box27686_2_gram687_leftRows.map Grid.ofRows
private theorem box27686_2_gram687_left_eq : splitChild? row27686Orientation.signs box27686_2_gram687_run0 0 0 1 10 (180504801797875) false = box27686_2_gram687_left := by decide +kernel

private def box27686_2_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram687_run0 0 0 1 10 (180504801797875) true).map Grid.toRows)
private def box27686_2_gram687_right : Option (Grid 12) := box27686_2_gram687_rightRows.map Grid.ofRows
private theorem box27686_2_gram687_right_eq : splitChild? row27686Orientation.signs box27686_2_gram687_run0 0 0 1 10 (180504801797875) true = box27686_2_gram687_right := by decide +kernel

private def box27686_2_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram687_left.bind (run row27686Orientation.signs 7 0x954054715431403143a775a1a471))).map Grid.toRows)
private def box27686_2_gram688_run0 : Option (Grid 12) := box27686_2_gram688_run0Rows.map Grid.ofRows
private theorem box27686_2_gram688_run0_eq : (box27686_2_gram687_left.bind (run row27686Orientation.signs 7 0x954054715431403143a775a1a471)) = box27686_2_gram688_run0 := by decide +kernel

private theorem box27686_2_gram688_run : box27686_2_gram687_left.bind (run row27686Orientation.signs 7 0x954054715431403143a775a1a471) = box27686_2_gram688_run0 :=
  box27686_2_gram688_run0_eq

private def box27686_2_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram688_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram688_left : Option (Grid 12) := box27686_2_gram688_leftRows.map Grid.ofRows
private theorem box27686_2_gram688_left_eq : splitChild? row27686Orientation.signs box27686_2_gram688_run0 0 0 3 7 (70909319857051) false = box27686_2_gram688_left := by decide +kernel

private def box27686_2_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram688_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram688_right : Option (Grid 12) := box27686_2_gram688_rightRows.map Grid.ofRows
private theorem box27686_2_gram688_right_eq : splitChild? row27686Orientation.signs box27686_2_gram688_run0 0 0 3 7 (70909319857051) true = box27686_2_gram688_right := by decide +kernel

private def box27686_2_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram688_left.bind (run row27686Orientation.signs 3 0x327097537031))).map Grid.toRows)
private def box27686_2_gram689_run0 : Option (Grid 12) := box27686_2_gram689_run0Rows.map Grid.ofRows
private theorem box27686_2_gram689_run0_eq : (box27686_2_gram688_left.bind (run row27686Orientation.signs 3 0x327097537031)) = box27686_2_gram689_run0 := by decide +kernel

private theorem box27686_2_gram689_run : box27686_2_gram688_left.bind (run row27686Orientation.signs 3 0x327097537031) = box27686_2_gram689_run0 :=
  box27686_2_gram689_run0_eq

private def box27686_2_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram689_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram689_left : Option (Grid 12) := box27686_2_gram689_leftRows.map Grid.ofRows
private theorem box27686_2_gram689_left_eq : splitChild? row27686Orientation.signs box27686_2_gram689_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram689_left := by decide +kernel

private def box27686_2_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram689_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram689_right : Option (Grid 12) := box27686_2_gram689_rightRows.map Grid.ofRows
private theorem box27686_2_gram689_right_eq : splitChild? row27686Orientation.signs box27686_2_gram689_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram689_right := by decide +kernel

private def box27686_2_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram689_left.bind (run row27686Orientation.signs 32 0x96b898b6967575a3957396715371862176219740954061a581939873827376a2543190315031a62161a5a67575a387935371a621984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram690_run0 : Option (Grid 12) := box27686_2_gram690_run0Rows.map Grid.ofRows
private theorem box27686_2_gram690_run0_eq : (box27686_2_gram689_left.bind (run row27686Orientation.signs 32 0x96b898b6967575a3957396715371862176219740954061a581939873827376a2543190315031a62161a5a67575a387935371a621984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a1a471a37143717031)) = box27686_2_gram690_run0 := by decide +kernel

private def box27686_2_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram690_run0.bind (run row27686Orientation.signs 20 0x96b898b6967575a3957396715371862176219740954061a581939873827376a2543190315031a621))).map Grid.toRows)
private def box27686_2_gram690_run32 : Option (Grid 12) := box27686_2_gram690_run32Rows.map Grid.ofRows
private theorem box27686_2_gram690_run32_eq : (box27686_2_gram690_run0.bind (run row27686Orientation.signs 20 0x96b898b6967575a3957396715371862176219740954061a581939873827376a2543190315031a621)) = box27686_2_gram690_run32 := by decide +kernel

private theorem box27686_2_gram690_run : box27686_2_gram689_left.bind (run row27686Orientation.signs 52 0x96b898b6967575a3957396715371862176219740954061a581939873827376a2543190315031a62161a5a67575a387935371a621984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a1a471a37143717031) = box27686_2_gram690_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b6967575a3957396715371862176219740954061a581939873827376a2543190315031a62161a5a67575a387935371a621984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a1a471a37143717031 box27686_2_gram690_run0_eq (box27686_2_gram690_run32_eq)

def box27686_2_gram690 : Tree 12 := .close 52 0x96b898b6967575a3957396715371862176219740954061a581939873827376a2543190315031a62161a5a67575a387935371a621984097409140213084a732a761a5a67587a375a3a2738073914390435371a3414031327043a732a787a375a1a471a37143717031
private theorem box27686_2_gram690_checked : box27686_2_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram689_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram690_run (by decide +kernel)

private def box27686_2_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram689_right.bind (run row27686Orientation.signs 32 0x819798b6917696758675617597a387a375a3a98385739143a372967186719571857153717621a3219840974091402130321084a743a721a761a5a67587a375a390a380a3a2739143a3724031a62132a0a940213032a721a761a5a2735371a34132a032a7a273a073a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram691_run0 : Option (Grid 12) := box27686_2_gram691_run0Rows.map Grid.ofRows
private theorem box27686_2_gram691_run0_eq : (box27686_2_gram689_right.bind (run row27686Orientation.signs 32 0x819798b6917696758675617597a387a375a3a98385739143a372967186719571857153717621a3219840974091402130321084a743a721a761a5a67587a375a390a380a3a2739143a3724031a62132a0a940213032a721a761a5a2735371a34132a032a7a273a073a07287a175a1a471a37143717031)) = box27686_2_gram691_run0 := by decide +kernel

private def box27686_2_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram691_run0.bind (run row27686Orientation.signs 27 0x819798b6917696758675617597a387a375a3a98385739143a372967186719571857153717621a3219840974091402130321084a743a7))).map Grid.toRows)
private def box27686_2_gram691_run32 : Option (Grid 12) := box27686_2_gram691_run32Rows.map Grid.ofRows
private theorem box27686_2_gram691_run32_eq : (box27686_2_gram691_run0.bind (run row27686Orientation.signs 27 0x819798b6917696758675617597a387a375a3a98385739143a372967186719571857153717621a3219840974091402130321084a743a7)) = box27686_2_gram691_run32 := by decide +kernel

private theorem box27686_2_gram691_run : box27686_2_gram689_right.bind (run row27686Orientation.signs 59 0x819798b6917696758675617597a387a375a3a98385739143a372967186719571857153717621a3219840974091402130321084a743a721a761a5a67587a375a390a380a3a2739143a3724031a62132a0a940213032a721a761a5a2735371a34132a032a7a273a073a07287a175a1a471a37143717031) = box27686_2_gram691_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x819798b6917696758675617597a387a375a3a98385739143a372967186719571857153717621a3219840974091402130321084a743a721a761a5a67587a375a390a380a3a2739143a3724031a62132a0a940213032a721a761a5a2735371a34132a032a7a273a073a07287a175a1a471a37143717031 box27686_2_gram691_run0_eq (box27686_2_gram691_run32_eq)

def box27686_2_gram691 : Tree 12 := .close 59 0x819798b6917696758675617597a387a375a3a98385739143a372967186719571857153717621a3219840974091402130321084a743a721a761a5a67587a375a390a380a3a2739143a3724031a62132a0a940213032a721a761a5a2735371a34132a032a7a273a073a07287a175a1a471a37143717031
private theorem box27686_2_gram691_checked : box27686_2_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram689_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram691_run (by decide +kernel)

def box27686_2_gram689 : Tree 12 := .split 3 0x327097537031 1 7 (-73949891345038) box27686_2_gram690 box27686_2_gram691
private theorem box27686_2_gram689_checked : box27686_2_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram688_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram689_run box27686_2_gram689_left_eq box27686_2_gram689_right_eq box27686_2_gram690_checked box27686_2_gram691_checked

private def box27686_2_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram688_right.bind (run row27686Orientation.signs 32 0x86b998b6917661a59671a651a6218621762132a02130917661a5a273827396718261a651a6218621762132a0213061a5a2738273a651a62132a061a5a273a651a62132a0213061a5a273a62132a0213061a5a273a62132a0213061a5a2736472423132a09840974091402130a2739143403132a084a743a732a787a3a273a451a351a051543143a732a780735073975353717031))).map Grid.toRows)
private def box27686_2_gram692_run0 : Option (Grid 12) := box27686_2_gram692_run0Rows.map Grid.ofRows
private theorem box27686_2_gram692_run0_eq : (box27686_2_gram688_right.bind (run row27686Orientation.signs 32 0x86b998b6917661a59671a651a6218621762132a02130917661a5a273827396718261a651a6218621762132a0213061a5a2738273a651a62132a061a5a273a651a62132a0213061a5a273a62132a0213061a5a273a62132a0213061a5a2736472423132a09840974091402130a2739143403132a084a743a732a787a3a273a451a351a051543143a732a780735073975353717031)) = box27686_2_gram692_run0 := by decide +kernel

private def box27686_2_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram692_run0.bind (run row27686Orientation.signs 32 0x86b998b6917661a59671a651a6218621762132a02130917661a5a273827396718261a651a6218621762132a0213061a5a2738273a651a62132a061a5a273a651a62132a0213061a5a273a62132a0213061a5a273))).map Grid.toRows)
private def box27686_2_gram692_run32 : Option (Grid 12) := box27686_2_gram692_run32Rows.map Grid.ofRows
private theorem box27686_2_gram692_run32_eq : (box27686_2_gram692_run0.bind (run row27686Orientation.signs 32 0x86b998b6917661a59671a651a6218621762132a02130917661a5a273827396718261a651a6218621762132a0213061a5a2738273a651a62132a061a5a273a651a62132a0213061a5a273a62132a0213061a5a273)) = box27686_2_gram692_run32 := by decide +kernel

private def box27686_2_gram692_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram692_run32.bind (run row27686Orientation.signs 10 0x86b998b6917661a59671a651a6218621762132a0))).map Grid.toRows)
private def box27686_2_gram692_run64 : Option (Grid 12) := box27686_2_gram692_run64Rows.map Grid.ofRows
private theorem box27686_2_gram692_run64_eq : (box27686_2_gram692_run32.bind (run row27686Orientation.signs 10 0x86b998b6917661a59671a651a6218621762132a0)) = box27686_2_gram692_run64 := by decide +kernel

private theorem box27686_2_gram692_run : box27686_2_gram688_right.bind (run row27686Orientation.signs 74 0x86b998b6917661a59671a651a6218621762132a02130917661a5a273827396718261a651a6218621762132a0213061a5a2738273a651a62132a061a5a273a651a62132a0213061a5a273a62132a0213061a5a273a62132a0213061a5a2736472423132a09840974091402130a2739143403132a084a743a732a787a3a273a451a351a051543143a732a780735073975353717031) = box27686_2_gram692_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x86b998b6917661a59671a651a6218621762132a02130917661a5a273827396718261a651a6218621762132a0213061a5a2738273a651a62132a061a5a273a651a62132a0213061a5a273a62132a0213061a5a273a62132a0213061a5a2736472423132a09840974091402130a2739143403132a084a743a732a787a3a273a451a351a051543143a732a780735073975353717031 box27686_2_gram692_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x86b998b6917661a59671a651a6218621762132a02130917661a5a273827396718261a651a6218621762132a0213061a5a2738273a651a62132a061a5a273a651a62132a0213061a5a273a62132a0213061a5a273 box27686_2_gram692_run32_eq (box27686_2_gram692_run64_eq))

private def box27686_2_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram692_run64 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram692_left : Option (Grid 12) := box27686_2_gram692_leftRows.map Grid.ofRows
private theorem box27686_2_gram692_left_eq : splitChild? row27686Orientation.signs box27686_2_gram692_run64 0 0 1 7 (-73949891345038) false = box27686_2_gram692_left := by decide +kernel

private def box27686_2_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram692_run64 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram692_right : Option (Grid 12) := box27686_2_gram692_rightRows.map Grid.ofRows
private theorem box27686_2_gram692_right_eq : splitChild? row27686Orientation.signs box27686_2_gram692_run64 0 0 1 7 (-73949891345038) true = box27686_2_gram692_right := by decide +kernel

private def box27686_2_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram692_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_2_gram693_run0 : Option (Grid 12) := box27686_2_gram693_run0Rows.map Grid.ofRows
private theorem box27686_2_gram693_run0_eq : (box27686_2_gram692_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_2_gram693_run0 := by decide +kernel

private theorem box27686_2_gram693_run : box27686_2_gram692_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_2_gram693_run0 :=
  box27686_2_gram693_run0_eq

def box27686_2_gram693 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_2_gram693_checked : box27686_2_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram693_run (by decide +kernel)

private def box27686_2_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram692_right.bind (run row27686Orientation.signs 32 0x216561949174916497a36493a9835273a37264716371537152617621a321a94098402130321084a732a721a798b661a56394a273a0738073a07275a1a6719671a4716471a37143718761a6517031862176212130))).map Grid.toRows)
private def box27686_2_gram694_run0 : Option (Grid 12) := box27686_2_gram694_run0Rows.map Grid.ofRows
private theorem box27686_2_gram694_run0_eq : (box27686_2_gram692_right.bind (run row27686Orientation.signs 32 0x216561949174916497a36493a9835273a37264716371537152617621a321a94098402130321084a732a721a798b661a56394a273a0738073a07275a1a6719671a4716471a37143718761a6517031862176212130)) = box27686_2_gram694_run0 := by decide +kernel

private def box27686_2_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram694_run0.bind (run row27686Orientation.signs 10 0x216561949174916497a36493a9835273a3726471))).map Grid.toRows)
private def box27686_2_gram694_run32 : Option (Grid 12) := box27686_2_gram694_run32Rows.map Grid.ofRows
private theorem box27686_2_gram694_run32_eq : (box27686_2_gram694_run0.bind (run row27686Orientation.signs 10 0x216561949174916497a36493a9835273a3726471)) = box27686_2_gram694_run32 := by decide +kernel

private theorem box27686_2_gram694_run : box27686_2_gram692_right.bind (run row27686Orientation.signs 42 0x216561949174916497a36493a9835273a37264716371537152617621a321a94098402130321084a732a721a798b661a56394a273a0738073a07275a1a6719671a4716471a37143718761a6517031862176212130) = box27686_2_gram694_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x216561949174916497a36493a9835273a37264716371537152617621a321a94098402130321084a732a721a798b661a56394a273a0738073a07275a1a6719671a4716471a37143718761a6517031862176212130 box27686_2_gram694_run0_eq (box27686_2_gram694_run32_eq)

def box27686_2_gram694 : Tree 12 := .close 42 0x216561949174916497a36493a9835273a37264716371537152617621a321a94098402130321084a732a721a798b661a56394a273a0738073a07275a1a6719671a4716471a37143718761a6517031862176212130
private theorem box27686_2_gram694_checked : box27686_2_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram694_run (by decide +kernel)

def box27686_2_gram692 : Tree 12 := .split 74 0x86b998b6917661a59671a651a6218621762132a02130917661a5a273827396718261a651a6218621762132a0213061a5a2738273a651a62132a061a5a273a651a62132a0213061a5a273a62132a0213061a5a273a62132a0213061a5a2736472423132a09840974091402130a2739143403132a084a743a732a787a3a273a451a351a051543143a732a780735073975353717031 1 7 (-73949891345038) box27686_2_gram693 box27686_2_gram694
private theorem box27686_2_gram692_checked : box27686_2_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram688_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram692_run box27686_2_gram692_left_eq box27686_2_gram692_right_eq box27686_2_gram693_checked box27686_2_gram694_checked

def box27686_2_gram688 : Tree 12 := .split 7 0x954054715431403143a775a1a471 3 7 (70909319857051) box27686_2_gram689 box27686_2_gram692
private theorem box27686_2_gram688_checked : box27686_2_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram687_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram688_run box27686_2_gram688_left_eq box27686_2_gram688_right_eq box27686_2_gram689_checked box27686_2_gram692_checked

private def box27686_2_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram687_right.bind (run row27686Orientation.signs 11 0x312032a721a7a273a38132a032a781a3a273a351a051))).map Grid.toRows)
private def box27686_2_gram695_run0 : Option (Grid 12) := box27686_2_gram695_run0Rows.map Grid.ofRows
private theorem box27686_2_gram695_run0_eq : (box27686_2_gram687_right.bind (run row27686Orientation.signs 11 0x312032a721a7a273a38132a032a781a3a273a351a051)) = box27686_2_gram695_run0 := by decide +kernel

private theorem box27686_2_gram695_run : box27686_2_gram687_right.bind (run row27686Orientation.signs 11 0x312032a721a7a273a38132a032a781a3a273a351a051) = box27686_2_gram695_run0 :=
  box27686_2_gram695_run0_eq

def box27686_2_gram695 : Tree 12 := .close 11 0x312032a721a7a273a38132a032a781a3a273a351a051
private theorem box27686_2_gram695_checked : box27686_2_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram687_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram695_run (by decide +kernel)

def box27686_2_gram687 : Tree 12 := .split 3 0x327050737031 1 10 (180504801797875) box27686_2_gram688 box27686_2_gram695
private theorem box27686_2_gram687_checked : box27686_2_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram685_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram687_run box27686_2_gram687_left_eq box27686_2_gram687_right_eq box27686_2_gram688_checked box27686_2_gram695_checked

def box27686_2_gram685 : Tree 12 := .split 3 0x9541547175a3 1 7 (-85803722768117) box27686_2_gram686 box27686_2_gram687
private theorem box27686_2_gram685_checked : box27686_2_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram684_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram685_run box27686_2_gram685_left_eq box27686_2_gram685_right_eq box27686_2_gram686_checked box27686_2_gram687_checked

private def box27686_2_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram684_right.bind (run row27686Orientation.signs 14 0x4231213032104351547195415431213043a732a775a3a27391737531))).map Grid.toRows)
private def box27686_2_gram696_run0 : Option (Grid 12) := box27686_2_gram696_run0Rows.map Grid.ofRows
private theorem box27686_2_gram696_run0_eq : (box27686_2_gram684_right.bind (run row27686Orientation.signs 14 0x4231213032104351547195415431213043a732a775a3a27391737531)) = box27686_2_gram696_run0 := by decide +kernel

private theorem box27686_2_gram696_run : box27686_2_gram684_right.bind (run row27686Orientation.signs 14 0x4231213032104351547195415431213043a732a775a3a27391737531) = box27686_2_gram696_run0 :=
  box27686_2_gram696_run0_eq

private def box27686_2_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram696_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram696_left : Option (Grid 12) := box27686_2_gram696_leftRows.map Grid.ofRows
private theorem box27686_2_gram696_left_eq : splitChild? row27686Orientation.signs box27686_2_gram696_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram696_left := by decide +kernel

private def box27686_2_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram696_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram696_right : Option (Grid 12) := box27686_2_gram696_rightRows.map Grid.ofRows
private theorem box27686_2_gram696_right_eq : splitChild? row27686Orientation.signs box27686_2_gram696_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram696_right := by decide +kernel

private def box27686_2_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram696_left.bind (run row27686Orientation.signs 4 0x75a3537173517531))).map Grid.toRows)
private def box27686_2_gram697_run0 : Option (Grid 12) := box27686_2_gram697_run0Rows.map Grid.ofRows
private theorem box27686_2_gram697_run0_eq : (box27686_2_gram696_left.bind (run row27686Orientation.signs 4 0x75a3537173517531)) = box27686_2_gram697_run0 := by decide +kernel

private theorem box27686_2_gram697_run : box27686_2_gram696_left.bind (run row27686Orientation.signs 4 0x75a3537173517531) = box27686_2_gram697_run0 :=
  box27686_2_gram697_run0_eq

def box27686_2_gram697 : Tree 12 := .close 4 0x75a3537173517531
private theorem box27686_2_gram697_checked : box27686_2_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram696_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram697_run (by decide +kernel)

private def box27686_2_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram696_right.bind (run row27686Orientation.signs 32 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a37642547153714271a351435170515031a6212130321042a732a775a3a27364536352615254715371a451a351523163212130321032a7a17575a352735371a35175a3647253714271a35121306320321075a35371a35160212130321032a775a35371a35175a395715371a35175a35371a351543175a350735371437170519741))).map Grid.toRows)
private def box27686_2_gram698_run0 : Option (Grid 12) := box27686_2_gram698_run0Rows.map Grid.ofRows
private theorem box27686_2_gram698_run0_eq : (box27686_2_gram696_right.bind (run row27686Orientation.signs 32 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a37642547153714271a351435170515031a6212130321042a732a775a3a27364536352615254715371a451a351523163212130321032a7a17575a352735371a35175a3647253714271a35121306320321075a35371a35160212130321032a775a35371a35175a395715371a35175a35371a351543175a350735371437170519741)) = box27686_2_gram698_run0 := by decide +kernel

private def box27686_2_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram698_run0.bind (run row27686Orientation.signs 32 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a37642547153714271a351435170515031a6212130321042a732a775a3a27364536352615254715371a451a351523163212130321032a7a17575a352735371a351))).map Grid.toRows)
private def box27686_2_gram698_run32 : Option (Grid 12) := box27686_2_gram698_run32Rows.map Grid.ofRows
private theorem box27686_2_gram698_run32_eq : (box27686_2_gram698_run0.bind (run row27686Orientation.signs 32 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a37642547153714271a351435170515031a6212130321042a732a775a3a27364536352615254715371a451a351523163212130321032a7a17575a352735371a351)) = box27686_2_gram698_run32 := by decide +kernel

private def box27686_2_gram698_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram698_run32.bind (run row27686Orientation.signs 32 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a3))).map Grid.toRows)
private def box27686_2_gram698_run64 : Option (Grid 12) := box27686_2_gram698_run64Rows.map Grid.ofRows
private theorem box27686_2_gram698_run64_eq : (box27686_2_gram698_run32.bind (run row27686Orientation.signs 32 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a3)) = box27686_2_gram698_run64 := by decide +kernel

private def box27686_2_gram698_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram698_run64.bind (run row27686Orientation.signs 27 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675))).map Grid.toRows)
private def box27686_2_gram698_run96 : Option (Grid 12) := box27686_2_gram698_run96Rows.map Grid.ofRows
private theorem box27686_2_gram698_run96_eq : (box27686_2_gram698_run64.bind (run row27686Orientation.signs 27 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675)) = box27686_2_gram698_run96 := by decide +kernel

private theorem box27686_2_gram698_run : box27686_2_gram696_right.bind (run row27686Orientation.signs 123 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a37642547153714271a351435170515031a6212130321042a732a775a3a27364536352615254715371a451a351523163212130321032a7a17575a352735371a35175a3647253714271a35121306320321075a35371a35160212130321032a775a35371a35175a395715371a35175a35371a351543175a350735371437170519741) = box27686_2_gram698_run96 :=
  run_from_eq row27686Orientation.signs 32 91 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a37642547153714271a351435170515031a6212130321042a732a775a3a27364536352615254715371a451a351523163212130321032a7a17575a352735371a35175a3647253714271a35121306320321075a35371a35160212130321032a775a35371a35175a395715371a35175a35371a351543175a350735371437170519741 box27686_2_gram698_run0_eq (run_from_eq row27686Orientation.signs 32 59 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a37642547153714271a351435170515031a6212130321042a732a775a3a27364536352615254715371a451a351523163212130321032a7a17575a352735371a351 box27686_2_gram698_run32_eq (run_from_eq row27686Orientation.signs 32 27 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a3 box27686_2_gram698_run64_eq (box27686_2_gram698_run96_eq)))

private def box27686_2_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram698_run96 0 0 1 10 (177635727483920) false).map Grid.toRows)
private def box27686_2_gram698_left : Option (Grid 12) := box27686_2_gram698_leftRows.map Grid.ofRows
private theorem box27686_2_gram698_left_eq : splitChild? row27686Orientation.signs box27686_2_gram698_run96 0 0 1 10 (177635727483920) false = box27686_2_gram698_left := by decide +kernel

private def box27686_2_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram698_run96 0 0 1 10 (177635727483920) true).map Grid.toRows)
private def box27686_2_gram698_right : Option (Grid 12) := box27686_2_gram698_rightRows.map Grid.ofRows
private theorem box27686_2_gram698_right_eq : splitChild? row27686Orientation.signs box27686_2_gram698_run96 0 0 1 10 (177635727483920) true = box27686_2_gram698_right := by decide +kernel

private def box27686_2_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram698_left.bind (run row27686Orientation.signs 32 0x8062803282613261603160212130321086b963b996b8b39898b661a596752174975475a382739753a653a372a671547153714271753186217621632132a0984095402130321086b984a742a732a798b6957671a561a5967587a3a27382738073a653703275a1a6719571a4715471a451a351a05186217621632198409740954021303210))).map Grid.toRows)
private def box27686_2_gram699_run0 : Option (Grid 12) := box27686_2_gram699_run0Rows.map Grid.ofRows
private theorem box27686_2_gram699_run0_eq : (box27686_2_gram698_left.bind (run row27686Orientation.signs 32 0x8062803282613261603160212130321086b963b996b8b39898b661a596752174975475a382739753a653a372a671547153714271753186217621632132a0984095402130321086b984a742a732a798b6957671a561a5967587a3a27382738073a653703275a1a6719571a4715471a451a351a05186217621632198409740954021303210)) = box27686_2_gram699_run0 := by decide +kernel

private def box27686_2_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram699_run0.bind (run row27686Orientation.signs 32 0x8062803282613261603160212130321086b963b996b8b39898b661a596752174975475a382739753a653a372a671547153714271753186217621632132a0984095402130))).map Grid.toRows)
private def box27686_2_gram699_run32 : Option (Grid 12) := box27686_2_gram699_run32Rows.map Grid.ofRows
private theorem box27686_2_gram699_run32_eq : (box27686_2_gram699_run0.bind (run row27686Orientation.signs 32 0x8062803282613261603160212130321086b963b996b8b39898b661a596752174975475a382739753a653a372a671547153714271753186217621632132a0984095402130)) = box27686_2_gram699_run32 := by decide +kernel

private def box27686_2_gram699_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram699_run32.bind (run row27686Orientation.signs 2 0x80628032))).map Grid.toRows)
private def box27686_2_gram699_run64 : Option (Grid 12) := box27686_2_gram699_run64Rows.map Grid.ofRows
private theorem box27686_2_gram699_run64_eq : (box27686_2_gram699_run32.bind (run row27686Orientation.signs 2 0x80628032)) = box27686_2_gram699_run64 := by decide +kernel

private theorem box27686_2_gram699_run : box27686_2_gram698_left.bind (run row27686Orientation.signs 66 0x8062803282613261603160212130321086b963b996b8b39898b661a596752174975475a382739753a653a372a671547153714271753186217621632132a0984095402130321086b984a742a732a798b6957671a561a5967587a3a27382738073a653703275a1a6719571a4715471a451a351a05186217621632198409740954021303210) = box27686_2_gram699_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x8062803282613261603160212130321086b963b996b8b39898b661a596752174975475a382739753a653a372a671547153714271753186217621632132a0984095402130321086b984a742a732a798b6957671a561a5967587a3a27382738073a653703275a1a6719571a4715471a451a351a05186217621632198409740954021303210 box27686_2_gram699_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x8062803282613261603160212130321086b963b996b8b39898b661a596752174975475a382739753a653a372a671547153714271753186217621632132a0984095402130 box27686_2_gram699_run32_eq (box27686_2_gram699_run64_eq))

def box27686_2_gram699 : Tree 12 := .close 66 0x8062803282613261603160212130321086b963b996b8b39898b661a596752174975475a382739753a653a372a671547153714271753186217621632132a0984095402130321086b984a742a732a798b6957671a561a5967587a3a27382738073a653703275a1a6719571a4715471a451a351a05186217621632198409740954021303210
private theorem box27686_2_gram699_checked : box27686_2_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram698_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram699_run (by decide +kernel)

private def box27686_2_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram698_right.bind (run row27686Orientation.signs 3 0x71a575a3a351))).map Grid.toRows)
private def box27686_2_gram700_run0 : Option (Grid 12) := box27686_2_gram700_run0Rows.map Grid.ofRows
private theorem box27686_2_gram700_run0_eq : (box27686_2_gram698_right.bind (run row27686Orientation.signs 3 0x71a575a3a351)) = box27686_2_gram700_run0 := by decide +kernel

private theorem box27686_2_gram700_run : box27686_2_gram698_right.bind (run row27686Orientation.signs 3 0x71a575a3a351) = box27686_2_gram700_run0 :=
  box27686_2_gram700_run0_eq

def box27686_2_gram700 : Tree 12 := .close 3 0x71a575a3a351
private theorem box27686_2_gram700_checked : box27686_2_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram698_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram700_run (by decide +kernel)

def box27686_2_gram698 : Tree 12 := .split 123 0x84a732a791769675617587a375a382738073a47270329571547153714271a3517051503140317621974095402130321032a791769675617587a375a3a2737032967154715371a3514351705140317621974095402130321032a7617575a3703254715371a3514351403176212130321032a761a575a37642547153714271a351435170515031a6212130321042a732a775a3a27364536352615254715371a451a351523163212130321032a7a17575a352735371a35175a3647253714271a35121306320321075a35371a35160212130321032a775a35371a35175a395715371a35175a35371a351543175a350735371437170519741 1 10 (177635727483920) box27686_2_gram699 box27686_2_gram700
private theorem box27686_2_gram698_checked : box27686_2_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram696_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram698_run box27686_2_gram698_left_eq box27686_2_gram698_right_eq box27686_2_gram699_checked box27686_2_gram700_checked

def box27686_2_gram696 : Tree 12 := .split 14 0x4231213032104351547195415431213043a732a775a3a27391737531 1 7 (-85803722768117) box27686_2_gram697 box27686_2_gram698
private theorem box27686_2_gram696_checked : box27686_2_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram684_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram696_run box27686_2_gram696_left_eq box27686_2_gram696_right_eq box27686_2_gram697_checked box27686_2_gram698_checked

def box27686_2_gram684 : Tree 12 := .split 2 0x75a1a351 3 7 (83039566869948) box27686_2_gram685 box27686_2_gram696
theorem box27686_2_gram684_checked : box27686_2_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram642_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram684_run box27686_2_gram684_left_eq box27686_2_gram684_right_eq box27686_2_gram685_checked box27686_2_gram696_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
