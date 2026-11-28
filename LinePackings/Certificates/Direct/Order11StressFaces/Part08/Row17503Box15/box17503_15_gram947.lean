module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram946_left.bind (run row17503Orientation.signs 8 0x90414031431091a4a983a3414031438170818731))).map Grid.toRows)
private def box17503_15_gram947_run0 : Option (Grid 11) := box17503_15_gram947_run0Rows.map Grid.ofRows
private theorem box17503_15_gram947_run0_eq : (box17503_15_gram946_left.bind (run row17503Orientation.signs 8 0x90414031431091a4a983a3414031438170818731)) = box17503_15_gram947_run0 := by decide +kernel

private def box17503_15_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram947_run0.bind (run row17503Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box17503_15_gram947_run8 : Option (Grid 11) := box17503_15_gram947_run8Rows.map Grid.ofRows
private theorem box17503_15_gram947_run8_eq : (box17503_15_gram947_run0.bind (run row17503Orientation.signs 2 0x90414031)) = box17503_15_gram947_run8 := by decide +kernel

private theorem box17503_15_gram947_run : box17503_15_gram946_left.bind (run row17503Orientation.signs 10 0x90414031431091a4a983a3414031438170818731) = box17503_15_gram947_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90414031431091a4a983a3414031438170818731 box17503_15_gram947_run0_eq (box17503_15_gram947_run8_eq)

private def box17503_15_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram947_run8 0 0 1 10 (176538294099918) false).map Grid.toRows)
private def box17503_15_gram947_left : Option (Grid 11) := box17503_15_gram947_leftRows.map Grid.ofRows
private theorem box17503_15_gram947_left_eq : splitChild? row17503Orientation.signs box17503_15_gram947_run8 0 0 1 10 (176538294099918) false = box17503_15_gram947_left := by decide +kernel

private def box17503_15_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram947_run8 0 0 1 10 (176538294099918) true).map Grid.toRows)
private def box17503_15_gram947_right : Option (Grid 11) := box17503_15_gram947_rightRows.map Grid.ofRows
private theorem box17503_15_gram947_right_eq : splitChild? row17503Orientation.signs box17503_15_gram947_run8 0 0 1 10 (176538294099918) true = box17503_15_gram947_right := by decide +kernel

private def box17503_15_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram947_left.bind (run row17503Orientation.signs 2 0xa0718431))).map Grid.toRows)
private def box17503_15_gram948_run0 : Option (Grid 11) := box17503_15_gram948_run0Rows.map Grid.ofRows
private theorem box17503_15_gram948_run0_eq : (box17503_15_gram947_left.bind (run row17503Orientation.signs 2 0xa0718431)) = box17503_15_gram948_run0 := by decide +kernel

private theorem box17503_15_gram948_run : box17503_15_gram947_left.bind (run row17503Orientation.signs 2 0xa0718431) = box17503_15_gram948_run0 :=
  box17503_15_gram948_run0_eq

private def box17503_15_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram948_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram948_left : Option (Grid 11) := box17503_15_gram948_leftRows.map Grid.ofRows
private theorem box17503_15_gram948_left_eq : splitChild? row17503Orientation.signs box17503_15_gram948_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram948_left := by decide +kernel

private def box17503_15_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram948_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram948_right : Option (Grid 11) := box17503_15_gram948_rightRows.map Grid.ofRows
private theorem box17503_15_gram948_right_eq : splitChild? row17503Orientation.signs box17503_15_gram948_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram948_right := by decide +kernel

private def box17503_15_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram948_left.bind (run row17503Orientation.signs 5 0x619491a4a98082a5a285))).map Grid.toRows)
private def box17503_15_gram949_run0 : Option (Grid 11) := box17503_15_gram949_run0Rows.map Grid.ofRows
private theorem box17503_15_gram949_run0_eq : (box17503_15_gram948_left.bind (run row17503Orientation.signs 5 0x619491a4a98082a5a285)) = box17503_15_gram949_run0 := by decide +kernel

private theorem box17503_15_gram949_run : box17503_15_gram948_left.bind (run row17503Orientation.signs 5 0x619491a4a98082a5a285) = box17503_15_gram949_run0 :=
  box17503_15_gram949_run0_eq

private def box17503_15_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram949_run0 0 0 1 8 (34012996873812) false).map Grid.toRows)
private def box17503_15_gram949_left : Option (Grid 11) := box17503_15_gram949_leftRows.map Grid.ofRows
private theorem box17503_15_gram949_left_eq : splitChild? row17503Orientation.signs box17503_15_gram949_run0 0 0 1 8 (34012996873812) false = box17503_15_gram949_left := by decide +kernel

private def box17503_15_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram949_run0 0 0 1 8 (34012996873812) true).map Grid.toRows)
private def box17503_15_gram949_right : Option (Grid 11) := box17503_15_gram949_rightRows.map Grid.ofRows
private theorem box17503_15_gram949_right_eq : splitChild? row17503Orientation.signs box17503_15_gram949_run0 0 0 1 8 (34012996873812) true = box17503_15_gram949_right := by decide +kernel

private def box17503_15_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram949_left.bind (run row17503Orientation.signs 7 0x10838041403184a04381a0818041))).map Grid.toRows)
private def box17503_15_gram950_run0 : Option (Grid 11) := box17503_15_gram950_run0Rows.map Grid.ofRows
private theorem box17503_15_gram950_run0_eq : (box17503_15_gram949_left.bind (run row17503Orientation.signs 7 0x10838041403184a04381a0818041)) = box17503_15_gram950_run0 := by decide +kernel

private theorem box17503_15_gram950_run : box17503_15_gram949_left.bind (run row17503Orientation.signs 7 0x10838041403184a04381a0818041) = box17503_15_gram950_run0 :=
  box17503_15_gram950_run0_eq

def box17503_15_gram950 : Tree 11 := .close 7 0x10838041403184a04381a0818041
private theorem box17503_15_gram950_checked : box17503_15_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram949_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram950_run (by decide +kernel)

private def box17503_15_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram949_right.bind (run row17503Orientation.signs 8 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a021a06480a28591a460846052408184a082a0a98050a8a0819081408186718031))).map Grid.toRows)
private def box17503_15_gram951_run0 : Option (Grid 11) := box17503_15_gram951_run0Rows.map Grid.ofRows
private theorem box17503_15_gram951_run0_eq : (box17503_15_gram949_right.bind (run row17503Orientation.signs 8 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a021a06480a28591a460846052408184a082a0a98050a8a0819081408186718031)) = box17503_15_gram951_run0 := by decide +kernel

private def box17503_15_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram951_run0.bind (run row17503Orientation.signs 8 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a021a06480a28591a460846052408184a0))).map Grid.toRows)
private def box17503_15_gram951_run8 : Option (Grid 11) := box17503_15_gram951_run8Rows.map Grid.ofRows
private theorem box17503_15_gram951_run8_eq : (box17503_15_gram951_run0.bind (run row17503Orientation.signs 8 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a021a06480a28591a460846052408184a0)) = box17503_15_gram951_run8 := by decide +kernel

private def box17503_15_gram951_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram951_run8.bind (run row17503Orientation.signs 8 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a0))).map Grid.toRows)
private def box17503_15_gram951_run16 : Option (Grid 11) := box17503_15_gram951_run16Rows.map Grid.ofRows
private theorem box17503_15_gram951_run16_eq : (box17503_15_gram951_run8.bind (run row17503Orientation.signs 8 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a0)) = box17503_15_gram951_run16 := by decide +kernel

private def box17503_15_gram951_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram951_run16.bind (run row17503Orientation.signs 7 0xa4204296a2856482408184a092a0))).map Grid.toRows)
private def box17503_15_gram951_run24 : Option (Grid 11) := box17503_15_gram951_run24Rows.map Grid.ofRows
private theorem box17503_15_gram951_run24_eq : (box17503_15_gram951_run16.bind (run row17503Orientation.signs 7 0xa4204296a2856482408184a092a0)) = box17503_15_gram951_run24 := by decide +kernel

private theorem box17503_15_gram951_run : box17503_15_gram949_right.bind (run row17503Orientation.signs 31 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a021a06480a28591a460846052408184a082a0a98050a8a0819081408186718031) = box17503_15_gram951_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a021a06480a28591a460846052408184a082a0a98050a8a0819081408186718031 box17503_15_gram951_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a021a06480a28591a460846052408184a0 box17503_15_gram951_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a0 box17503_15_gram951_run16_eq (box17503_15_gram951_run24_eq)))

def box17503_15_gram951 : Tree 11 := .close 31 0xa4204296a2856482408184a092a082a042a064204296a28592a182a042a021a06480a28591a460846052408184a082a0a98050a8a0819081408186718031
private theorem box17503_15_gram951_checked : box17503_15_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram949_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram951_run (by decide +kernel)

def box17503_15_gram949 : Tree 11 := .split 5 0x619491a4a98082a5a285 1 8 (34012996873812) box17503_15_gram950 box17503_15_gram951
private theorem box17503_15_gram949_checked : box17503_15_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram948_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram949_run box17503_15_gram949_left_eq box17503_15_gram949_right_eq box17503_15_gram950_checked box17503_15_gram951_checked

private def box17503_15_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram948_right.bind (run row17503Orientation.signs 8 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781438186718041403184a0431050a8619491844381a0814081804184a040a1a081))).map Grid.toRows)
private def box17503_15_gram952_run0 : Option (Grid 11) := box17503_15_gram952_run0Rows.map Grid.ofRows
private theorem box17503_15_gram952_run0_eq : (box17503_15_gram948_right.bind (run row17503Orientation.signs 8 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781438186718041403184a0431050a8619491844381a0814081804184a040a1a081)) = box17503_15_gram952_run0 := by decide +kernel

private def box17503_15_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram952_run0.bind (run row17503Orientation.signs 8 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781438186718041403184a0431050a86194))).map Grid.toRows)
private def box17503_15_gram952_run8 : Option (Grid 11) := box17503_15_gram952_run8Rows.map Grid.ofRows
private theorem box17503_15_gram952_run8_eq : (box17503_15_gram952_run0.bind (run row17503Orientation.signs 8 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781438186718041403184a0431050a86194)) = box17503_15_gram952_run8 := by decide +kernel

private def box17503_15_gram952_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram952_run8.bind (run row17503Orientation.signs 8 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781))).map Grid.toRows)
private def box17503_15_gram952_run16 : Option (Grid 11) := box17503_15_gram952_run16Rows.map Grid.ofRows
private theorem box17503_15_gram952_run16_eq : (box17503_15_gram952_run8.bind (run row17503Orientation.signs 8 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781)) = box17503_15_gram952_run16 := by decide +kernel

private def box17503_15_gram952_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram952_run16.bind (run row17503Orientation.signs 8 0x9062605292719761618050a8619886949184908460848143605243818041))).map Grid.toRows)
private def box17503_15_gram952_run24 : Option (Grid 11) := box17503_15_gram952_run24Rows.map Grid.ofRows
private theorem box17503_15_gram952_run24_eq : (box17503_15_gram952_run16.bind (run row17503Orientation.signs 8 0x9062605292719761618050a8619886949184908460848143605243818041)) = box17503_15_gram952_run24 := by decide +kernel

private def box17503_15_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram952_run24.bind (run row17503Orientation.signs 7 0x9062605292719761618050a86198))).map Grid.toRows)
private def box17503_15_gram952_run32 : Option (Grid 11) := box17503_15_gram952_run32Rows.map Grid.ofRows
private theorem box17503_15_gram952_run32_eq : (box17503_15_gram952_run24.bind (run row17503Orientation.signs 7 0x9062605292719761618050a86198)) = box17503_15_gram952_run32 := by decide +kernel

private theorem box17503_15_gram952_run : box17503_15_gram948_right.bind (run row17503Orientation.signs 39 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781438186718041403184a0431050a8619491844381a0814081804184a040a1a081) = box17503_15_gram952_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781438186718041403184a0431050a8619491844381a0814081804184a040a1a081 box17503_15_gram952_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781438186718041403184a0431050a86194 box17503_15_gram952_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781 box17503_15_gram952_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9062605292719761618050a8619886949184908460848143605243818041 box17503_15_gram952_run24_eq (box17503_15_gram952_run32_eq))))

def box17503_15_gram952 : Tree 11 := .close 39 0x9062605292719761618050a86198869491849084608481436052438180418431403184a06480431050a860529781438186718041403184a0431050a8619491844381a0814081804184a040a1a081
private theorem box17503_15_gram952_checked : box17503_15_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram948_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram952_run (by decide +kernel)

def box17503_15_gram948 : Tree 11 := .split 2 0xa0718431 8 10 (-127423732327198) box17503_15_gram949 box17503_15_gram952
private theorem box17503_15_gram948_checked : box17503_15_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram947_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram948_run box17503_15_gram948_left_eq box17503_15_gram948_right_eq box17503_15_gram949_checked box17503_15_gram952_checked

private def box17503_15_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram947_right.bind (run row17503Orientation.signs 8 0x91a48073a071431070a484314031431090a44031a9804310a041a03140314310))).map Grid.toRows)
private def box17503_15_gram953_run0 : Option (Grid 11) := box17503_15_gram953_run0Rows.map Grid.ofRows
private theorem box17503_15_gram953_run0_eq : (box17503_15_gram947_right.bind (run row17503Orientation.signs 8 0x91a48073a071431070a484314031431090a44031a9804310a041a03140314310)) = box17503_15_gram953_run0 := by decide +kernel

private def box17503_15_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram953_run0.bind (run row17503Orientation.signs 8 0x91a48073a071431070a4843140314310))).map Grid.toRows)
private def box17503_15_gram953_run8 : Option (Grid 11) := box17503_15_gram953_run8Rows.map Grid.ofRows
private theorem box17503_15_gram953_run8_eq : (box17503_15_gram953_run0.bind (run row17503Orientation.signs 8 0x91a48073a071431070a4843140314310)) = box17503_15_gram953_run8 := by decide +kernel

private theorem box17503_15_gram953_run : box17503_15_gram947_right.bind (run row17503Orientation.signs 16 0x91a48073a071431070a484314031431090a44031a9804310a041a03140314310) = box17503_15_gram953_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x91a48073a071431070a484314031431090a44031a9804310a041a03140314310 box17503_15_gram953_run0_eq (box17503_15_gram953_run8_eq)

private def box17503_15_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram953_run8 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram953_left : Option (Grid 11) := box17503_15_gram953_leftRows.map Grid.ofRows
private theorem box17503_15_gram953_left_eq : splitChild? row17503Orientation.signs box17503_15_gram953_run8 0 0 8 10 (-127423732327198) false = box17503_15_gram953_left := by decide +kernel

private def box17503_15_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram953_run8 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram953_right : Option (Grid 11) := box17503_15_gram953_rightRows.map Grid.ofRows
private theorem box17503_15_gram953_right_eq : splitChild? row17503Orientation.signs box17503_15_gram953_run8 0 0 8 10 (-127423732327198) true = box17503_15_gram953_right := by decide +kernel

private def box17503_15_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram953_left.bind (run row17503Orientation.signs 3 0x619482a5a285))).map Grid.toRows)
private def box17503_15_gram954_run0 : Option (Grid 11) := box17503_15_gram954_run0Rows.map Grid.ofRows
private theorem box17503_15_gram954_run0_eq : (box17503_15_gram953_left.bind (run row17503Orientation.signs 3 0x619482a5a285)) = box17503_15_gram954_run0 := by decide +kernel

private theorem box17503_15_gram954_run : box17503_15_gram953_left.bind (run row17503Orientation.signs 3 0x619482a5a285) = box17503_15_gram954_run0 :=
  box17503_15_gram954_run0_eq

private def box17503_15_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram954_run0 0 0 1 8 (34012996873812) false).map Grid.toRows)
private def box17503_15_gram954_left : Option (Grid 11) := box17503_15_gram954_leftRows.map Grid.ofRows
private theorem box17503_15_gram954_left_eq : splitChild? row17503Orientation.signs box17503_15_gram954_run0 0 0 1 8 (34012996873812) false = box17503_15_gram954_left := by decide +kernel

private def box17503_15_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram954_run0 0 0 1 8 (34012996873812) true).map Grid.toRows)
private def box17503_15_gram954_right : Option (Grid 11) := box17503_15_gram954_rightRows.map Grid.ofRows
private theorem box17503_15_gram954_right_eq : splitChild? row17503Orientation.signs box17503_15_gram954_run0 0 0 1 8 (34012996873812) true = box17503_15_gram954_right := by decide +kernel

private def box17503_15_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram954_left.bind (run row17503Orientation.signs 8 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a341843161802180431053a891a4608461839781a381438140818671804187318431a980))).map Grid.toRows)
private def box17503_15_gram955_run0 : Option (Grid 11) := box17503_15_gram955_run0Rows.map Grid.ofRows
private theorem box17503_15_gram955_run0_eq : (box17503_15_gram954_left.bind (run row17503Orientation.signs 8 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a341843161802180431053a891a4608461839781a381438140818671804187318431a980)) = box17503_15_gram955_run0 := by decide +kernel

private def box17503_15_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram955_run0.bind (run row17503Orientation.signs 8 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a341843161802180431053a891a4608461839781))).map Grid.toRows)
private def box17503_15_gram955_run8 : Option (Grid 11) := box17503_15_gram955_run8Rows.map Grid.ofRows
private theorem box17503_15_gram955_run8_eq : (box17503_15_gram955_run0.bind (run row17503Orientation.signs 8 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a341843161802180431053a891a4608461839781)) = box17503_15_gram955_run8 := by decide +kernel

private def box17503_15_gram955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram955_run8.bind (run row17503Orientation.signs 8 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a3418431))).map Grid.toRows)
private def box17503_15_gram955_run16 : Option (Grid 11) := box17503_15_gram955_run16Rows.map Grid.ofRows
private theorem box17503_15_gram955_run16_eq : (box17503_15_gram955_run8.bind (run row17503Orientation.signs 8 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a3418431)) = box17503_15_gram955_run16 := by decide +kernel

private def box17503_15_gram955_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram955_run16.bind (run row17503Orientation.signs 8 0x6052504260814081862142a0213082103210429621866584))).map Grid.toRows)
private def box17503_15_gram955_run24 : Option (Grid 11) := box17503_15_gram955_run24Rows.map Grid.ofRows
private theorem box17503_15_gram955_run24_eq : (box17503_15_gram955_run16.bind (run row17503Orientation.signs 8 0x6052504260814081862142a0213082103210429621866584)) = box17503_15_gram955_run24 := by decide +kernel

private def box17503_15_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram955_run24.bind (run row17503Orientation.signs 4 0x6052504260814081))).map Grid.toRows)
private def box17503_15_gram955_run32 : Option (Grid 11) := box17503_15_gram955_run32Rows.map Grid.ofRows
private theorem box17503_15_gram955_run32_eq : (box17503_15_gram955_run24.bind (run row17503Orientation.signs 4 0x6052504260814081)) = box17503_15_gram955_run32 := by decide +kernel

private theorem box17503_15_gram955_run : box17503_15_gram954_left.bind (run row17503Orientation.signs 36 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a341843161802180431053a891a4608461839781a381438140818671804187318431a980) = box17503_15_gram955_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a341843161802180431053a891a4608461839781a381438140818671804187318431a980 box17503_15_gram955_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a341843161802180431053a891a4608461839781 box17503_15_gram955_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a3418431 box17503_15_gram955_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x6052504260814081862142a0213082103210429621866584 box17503_15_gram955_run24_eq (box17503_15_gram955_run32_eq))))

def box17503_15_gram955 : Tree 11 := .close 36 0x6052504260814081862142a02130821032104296218665846184508454a3648186719271a341843161802180431053a891a4608461839781a381438140818671804187318431a980
private theorem box17503_15_gram955_checked : box17503_15_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram954_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram955_run (by decide +kernel)

private def box17503_15_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram954_right.bind (run row17503Orientation.signs 8 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073708140818431431091a470a4807340818431a9807430431070a4438190814081))).map Grid.toRows)
private def box17503_15_gram956_run0 : Option (Grid 11) := box17503_15_gram956_run0Rows.map Grid.ofRows
private theorem box17503_15_gram956_run0_eq : (box17503_15_gram954_right.bind (run row17503Orientation.signs 8 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073708140818431431091a470a4807340818431a9807430431070a4438190814081)) = box17503_15_gram956_run0 := by decide +kernel

private def box17503_15_gram956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram956_run0.bind (run row17503Orientation.signs 8 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073708140818431431091a470a480734081))).map Grid.toRows)
private def box17503_15_gram956_run8 : Option (Grid 11) := box17503_15_gram956_run8Rows.map Grid.ofRows
private theorem box17503_15_gram956_run8_eq : (box17503_15_gram956_run0.bind (run row17503Orientation.signs 8 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073708140818431431091a470a480734081)) = box17503_15_gram956_run8 := by decide +kernel

private def box17503_15_gram956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram956_run8.bind (run row17503Orientation.signs 8 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073))).map Grid.toRows)
private def box17503_15_gram956_run16 : Option (Grid 11) := box17503_15_gram956_run16Rows.map Grid.ofRows
private theorem box17503_15_gram956_run16_eq : (box17503_15_gram956_run8.bind (run row17503Orientation.signs 8 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073)) = box17503_15_gram956_run16 := by decide +kernel

private def box17503_15_gram956_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram956_run16.bind (run row17503Orientation.signs 8 0x91a470a4619487a343814081a34184318490a98074304310))).map Grid.toRows)
private def box17503_15_gram956_run24 : Option (Grid 11) := box17503_15_gram956_run24Rows.map Grid.ofRows
private theorem box17503_15_gram956_run24_eq : (box17503_15_gram956_run16.bind (run row17503Orientation.signs 8 0x91a470a4619487a343814081a34184318490a98074304310)) = box17503_15_gram956_run24 := by decide +kernel

private def box17503_15_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram956_run24.bind (run row17503Orientation.signs 4 0x91a470a4619487a3))).map Grid.toRows)
private def box17503_15_gram956_run32 : Option (Grid 11) := box17503_15_gram956_run32Rows.map Grid.ofRows
private theorem box17503_15_gram956_run32_eq : (box17503_15_gram956_run24.bind (run row17503Orientation.signs 4 0x91a470a4619487a3)) = box17503_15_gram956_run32 := by decide +kernel

private theorem box17503_15_gram956_run : box17503_15_gram954_right.bind (run row17503Orientation.signs 36 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073708140818431431091a470a4807340818431a9807430431070a4438190814081) = box17503_15_gram956_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073708140818431431091a470a4807340818431a9807430431070a4438190814081 box17503_15_gram956_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073708140818431431091a470a480734081 box17503_15_gram956_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073 box17503_15_gram956_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x91a470a4619487a343814081a34184318490a98074304310 box17503_15_gram956_run24_eq (box17503_15_gram956_run32_eq))))

private def box17503_15_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram956_run32 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram956_left : Option (Grid 11) := box17503_15_gram956_leftRows.map Grid.ofRows
private theorem box17503_15_gram956_left_eq : splitChild? row17503Orientation.signs box17503_15_gram956_run32 0 0 1 10 (188816934543098) false = box17503_15_gram956_left := by decide +kernel

private def box17503_15_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram956_run32 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram956_right : Option (Grid 11) := box17503_15_gram956_rightRows.map Grid.ofRows
private theorem box17503_15_gram956_right_eq : splitChild? row17503Orientation.signs box17503_15_gram956_run32 0 0 1 10 (188816934543098) true = box17503_15_gram956_right := by decide +kernel

private def box17503_15_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram956_left.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a870a46194608487a3807374a19781a0819081708140818671a341843174304310))).map Grid.toRows)
private def box17503_15_gram957_run0 : Option (Grid 11) := box17503_15_gram957_run0Rows.map Grid.ofRows
private theorem box17503_15_gram957_run0_eq : (box17503_15_gram956_left.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a870a46194608487a3807374a19781a0819081708140818671a341843174304310)) = box17503_15_gram957_run0 := by decide +kernel

private def box17503_15_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram957_run0.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a870a46194608487a3807374a19781a081))).map Grid.toRows)
private def box17503_15_gram957_run8 : Option (Grid 11) := box17503_15_gram957_run8Rows.map Grid.ofRows
private theorem box17503_15_gram957_run8_eq : (box17503_15_gram957_run0.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a870a46194608487a3807374a19781a081)) = box17503_15_gram957_run8 := by decide +kernel

private def box17503_15_gram957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram957_run8.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a8))).map Grid.toRows)
private def box17503_15_gram957_run16 : Option (Grid 11) := box17503_15_gram957_run16Rows.map Grid.ofRows
private theorem box17503_15_gram957_run16_eq : (box17503_15_gram957_run8.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a8)) = box17503_15_gram957_run16 := by decide +kernel

private def box17503_15_gram957_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram957_run16.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a460848073605290817081408186718431))).map Grid.toRows)
private def box17503_15_gram957_run24 : Option (Grid 11) := box17503_15_gram957_run24Rows.map Grid.ofRows
private theorem box17503_15_gram957_run24_eq : (box17503_15_gram957_run16.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a460848073605290817081408186718431)) = box17503_15_gram957_run24 := by decide +kernel

private def box17503_15_gram957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram957_run24.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a4))).map Grid.toRows)
private def box17503_15_gram957_run32 : Option (Grid 11) := box17503_15_gram957_run32Rows.map Grid.ofRows
private theorem box17503_15_gram957_run32_eq : (box17503_15_gram957_run24.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a4)) = box17503_15_gram957_run32 := by decide +kernel

private def box17503_15_gram957_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram957_run32.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a0))).map Grid.toRows)
private def box17503_15_gram957_run40 : Option (Grid 11) := box17503_15_gram957_run40Rows.map Grid.ofRows
private theorem box17503_15_gram957_run40_eq : (box17503_15_gram957_run32.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a0)) = box17503_15_gram957_run40 := by decide +kernel

private def box17503_15_gram957_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram957_run40.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a28580739062))).map Grid.toRows)
private def box17503_15_gram957_run48 : Option (Grid 11) := box17503_15_gram957_run48Rows.map Grid.ofRows
private theorem box17503_15_gram957_run48_eq : (box17503_15_gram957_run40.bind (run row17503Orientation.signs 8 0xa052a04240818490a24050a84296a28580739062)) = box17503_15_gram957_run48 := by decide +kernel

private def box17503_15_gram957_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram957_run48.bind (run row17503Orientation.signs 2 0xa052a042))).map Grid.toRows)
private def box17503_15_gram957_run56 : Option (Grid 11) := box17503_15_gram957_run56Rows.map Grid.ofRows
private theorem box17503_15_gram957_run56_eq : (box17503_15_gram957_run48.bind (run row17503Orientation.signs 2 0xa052a042)) = box17503_15_gram957_run56 := by decide +kernel

private theorem box17503_15_gram957_run : box17503_15_gram956_left.bind (run row17503Orientation.signs 58 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a870a46194608487a3807374a19781a0819081708140818671a341843174304310) = box17503_15_gram957_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a870a46194608487a3807374a19781a0819081708140818671a341843174304310 box17503_15_gram957_run0_eq (run_from_eq row17503Orientation.signs 8 42 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a870a46194608487a3807374a19781a081 box17503_15_gram957_run8_eq (run_from_eq row17503Orientation.signs 8 34 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a8 box17503_15_gram957_run16_eq (run_from_eq row17503Orientation.signs 8 26 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a460848073605290817081408186718431 box17503_15_gram957_run24_eq (run_from_eq row17503Orientation.signs 8 18 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a4 box17503_15_gram957_run32_eq (run_from_eq row17503Orientation.signs 8 10 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a0 box17503_15_gram957_run40_eq (run_from_eq row17503Orientation.signs 8 2 0xa052a04240818490a24050a84296a28580739062 box17503_15_gram957_run48_eq (box17503_15_gram957_run56_eq)))))))

def box17503_15_gram957 : Tree 11 := .close 58 0xa052a04240818490a24050a84296a2858073906260529281908140819271843182a042a021a084906480431050a8a28591a470a46084807360529081708140818671843182a08490a980648074306120431050a870a46194608487a3807374a19781a0819081708140818671a341843174304310
private theorem box17503_15_gram957_checked : box17503_15_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram956_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram957_run (by decide +kernel)

private def box17503_15_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram956_right.bind (run row17503Orientation.signs 8 0xa0858073504250a8429670a454a392a3a253938132a0a980648053a891a886a791a4807387a1a071a341a04142a0))).map Grid.toRows)
private def box17503_15_gram958_run0 : Option (Grid 11) := box17503_15_gram958_run0Rows.map Grid.ofRows
private theorem box17503_15_gram958_run0_eq : (box17503_15_gram956_right.bind (run row17503Orientation.signs 8 0xa0858073504250a8429670a454a392a3a253938132a0a980648053a891a886a791a4807387a1a071a341a04142a0)) = box17503_15_gram958_run0 := by decide +kernel

private def box17503_15_gram958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram958_run0.bind (run row17503Orientation.signs 8 0xa0858073504250a8429670a454a392a3a253938132a0a980648053a891a8))).map Grid.toRows)
private def box17503_15_gram958_run8 : Option (Grid 11) := box17503_15_gram958_run8Rows.map Grid.ofRows
private theorem box17503_15_gram958_run8_eq : (box17503_15_gram958_run0.bind (run row17503Orientation.signs 8 0xa0858073504250a8429670a454a392a3a253938132a0a980648053a891a8)) = box17503_15_gram958_run8 := by decide +kernel

private def box17503_15_gram958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram958_run8.bind (run row17503Orientation.signs 7 0xa0858073504250a8429670a454a3))).map Grid.toRows)
private def box17503_15_gram958_run16 : Option (Grid 11) := box17503_15_gram958_run16Rows.map Grid.ofRows
private theorem box17503_15_gram958_run16_eq : (box17503_15_gram958_run8.bind (run row17503Orientation.signs 7 0xa0858073504250a8429670a454a3)) = box17503_15_gram958_run16 := by decide +kernel

private theorem box17503_15_gram958_run : box17503_15_gram956_right.bind (run row17503Orientation.signs 23 0xa0858073504250a8429670a454a392a3a253938132a0a980648053a891a886a791a4807387a1a071a341a04142a0) = box17503_15_gram958_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa0858073504250a8429670a454a392a3a253938132a0a980648053a891a886a791a4807387a1a071a341a04142a0 box17503_15_gram958_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa0858073504250a8429670a454a392a3a253938132a0a980648053a891a8 box17503_15_gram958_run8_eq (box17503_15_gram958_run16_eq))

def box17503_15_gram958 : Tree 11 := .close 23 0xa0858073504250a8429670a454a392a3a253938132a0a980648053a891a886a791a4807387a1a071a341a04142a0
private theorem box17503_15_gram958_checked : box17503_15_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram956_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram958_run (by decide +kernel)

def box17503_15_gram956 : Tree 11 := .split 36 0x91a470a4619487a343814081a34184318490a9807430431070a48073908140818431431070a48073708140818431431091a470a4807340818431a9807430431070a4438190814081 1 10 (188816934543098) box17503_15_gram957 box17503_15_gram958
private theorem box17503_15_gram956_checked : box17503_15_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram954_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram956_run box17503_15_gram956_left_eq box17503_15_gram956_right_eq box17503_15_gram957_checked box17503_15_gram958_checked

def box17503_15_gram954 : Tree 11 := .split 3 0x619482a5a285 1 8 (34012996873812) box17503_15_gram955 box17503_15_gram956
private theorem box17503_15_gram954_checked : box17503_15_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram953_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram954_run box17503_15_gram954_left_eq box17503_15_gram954_right_eq box17503_15_gram955_checked box17503_15_gram956_checked

private def box17503_15_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram953_right.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041403182a0a980a28591a470a474834381908184a082a0a98091a4a0819081a980))).map Grid.toRows)
private def box17503_15_gram959_run0 : Option (Grid 11) := box17503_15_gram959_run0Rows.map Grid.ofRows
private theorem box17503_15_gram959_run0_eq : (box17503_15_gram953_right.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041403182a0a980a28591a470a474834381908184a082a0a98091a4a0819081a980)) = box17503_15_gram959_run0 := by decide +kernel

private def box17503_15_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041403182a0a980a28591a470a474834381))).map Grid.toRows)
private def box17503_15_gram959_run8 : Option (Grid 11) := box17503_15_gram959_run8Rows.map Grid.ofRows
private theorem box17503_15_gram959_run8_eq : (box17503_15_gram959_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041403182a0a980a28591a470a474834381)) = box17503_15_gram959_run8 := by decide +kernel

private def box17503_15_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041))).map Grid.toRows)
private def box17503_15_gram959_run16 : Option (Grid 11) := box17503_15_gram959_run16Rows.map Grid.ofRows
private theorem box17503_15_gram959_run16_eq : (box17503_15_gram959_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041)) = box17503_15_gram959_run16 := by decide +kernel

private def box17503_15_gram959_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a0))).map Grid.toRows)
private def box17503_15_gram959_run24 : Option (Grid 11) := box17503_15_gram959_run24Rows.map Grid.ofRows
private theorem box17503_15_gram959_run24_eq : (box17503_15_gram959_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a0)) = box17503_15_gram959_run24 := by decide +kernel

private def box17503_15_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a4))).map Grid.toRows)
private def box17503_15_gram959_run32 : Option (Grid 11) := box17503_15_gram959_run32Rows.map Grid.ofRows
private theorem box17503_15_gram959_run32_eq : (box17503_15_gram959_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a4)) = box17503_15_gram959_run32 := by decide +kernel

private def box17503_15_gram959_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a081904184314031))).map Grid.toRows)
private def box17503_15_gram959_run40 : Option (Grid 11) := box17503_15_gram959_run40Rows.map Grid.ofRows
private theorem box17503_15_gram959_run40_eq : (box17503_15_gram959_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a081904184314031)) = box17503_15_gram959_run40 := by decide +kernel

private def box17503_15_gram959_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run40.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a46194))).map Grid.toRows)
private def box17503_15_gram959_run48 : Option (Grid 11) := box17503_15_gram959_run48Rows.map Grid.ofRows
private theorem box17503_15_gram959_run48_eq : (box17503_15_gram959_run40.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a46194)) = box17503_15_gram959_run48 := by decide +kernel

private def box17503_15_gram959_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run48.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0))).map Grid.toRows)
private def box17503_15_gram959_run56 : Option (Grid 11) := box17503_15_gram959_run56Rows.map Grid.ofRows
private theorem box17503_15_gram959_run56_eq : (box17503_15_gram959_run48.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0)) = box17503_15_gram959_run56 := by decide +kernel

private def box17503_15_gram959_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run56.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671))).map Grid.toRows)
private def box17503_15_gram959_run64 : Option (Grid 11) := box17503_15_gram959_run64Rows.map Grid.ofRows
private theorem box17503_15_gram959_run64_eq : (box17503_15_gram959_run56.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671)) = box17503_15_gram959_run64 := by decide +kernel

private def box17503_15_gram959_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run64.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a46194))).map Grid.toRows)
private def box17503_15_gram959_run72 : Option (Grid 11) := box17503_15_gram959_run72Rows.map Grid.ofRows
private theorem box17503_15_gram959_run72_eq : (box17503_15_gram959_run64.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a46194)) = box17503_15_gram959_run72 := by decide +kernel

private def box17503_15_gram959_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run72.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a9806480))).map Grid.toRows)
private def box17503_15_gram959_run80 : Option (Grid 11) := box17503_15_gram959_run80Rows.map Grid.ofRows
private theorem box17503_15_gram959_run80_eq : (box17503_15_gram959_run72.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a9806480)) = box17503_15_gram959_run80 := by decide +kernel

private def box17503_15_gram959_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run80.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a341))).map Grid.toRows)
private def box17503_15_gram959_run88 : Option (Grid 11) := box17503_15_gram959_run88Rows.map Grid.ofRows
private theorem box17503_15_gram959_run88_eq : (box17503_15_gram959_run80.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a341)) = box17503_15_gram959_run88 := by decide +kernel

private def box17503_15_gram959_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run88.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a461946084))).map Grid.toRows)
private def box17503_15_gram959_run96 : Option (Grid 11) := box17503_15_gram959_run96Rows.map Grid.ofRows
private theorem box17503_15_gram959_run96_eq : (box17503_15_gram959_run88.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a461946084)) = box17503_15_gram959_run96 := by decide +kernel

private def box17503_15_gram959_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run96.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a032402140642061204310))).map Grid.toRows)
private def box17503_15_gram959_run104 : Option (Grid 11) := box17503_15_gram959_run104Rows.map Grid.ofRows
private theorem box17503_15_gram959_run104_eq : (box17503_15_gram959_run96.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a032402140642061204310)) = box17503_15_gram959_run104 := by decide +kernel

private def box17503_15_gram959_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run104.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431))).map Grid.toRows)
private def box17503_15_gram959_run112 : Option (Grid 11) := box17503_15_gram959_run112Rows.map Grid.ofRows
private theorem box17503_15_gram959_run112_eq : (box17503_15_gram959_run104.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431)) = box17503_15_gram959_run112 := by decide +kernel

private def box17503_15_gram959_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run112.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a38073))).map Grid.toRows)
private def box17503_15_gram959_run120 : Option (Grid 11) := box17503_15_gram959_run120Rows.map Grid.ofRows
private theorem box17503_15_gram959_run120_eq : (box17503_15_gram959_run112.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a38073)) = box17503_15_gram959_run120 := by decide +kernel

private def box17503_15_gram959_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run120.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a940))).map Grid.toRows)
private def box17503_15_gram959_run128 : Option (Grid 11) := box17503_15_gram959_run128Rows.map Grid.ofRows
private theorem box17503_15_gram959_run128_eq : (box17503_15_gram959_run120.bind (run row17503Orientation.signs 8 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a940)) = box17503_15_gram959_run128 := by decide +kernel

private def box17503_15_gram959_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram959_run128.bind (run row17503Orientation.signs 6 0x321032a882a521a442a021a0))).map Grid.toRows)
private def box17503_15_gram959_run136 : Option (Grid 11) := box17503_15_gram959_run136Rows.map Grid.ofRows
private theorem box17503_15_gram959_run136_eq : (box17503_15_gram959_run128.bind (run row17503Orientation.signs 6 0x321032a882a521a442a021a0)) = box17503_15_gram959_run136 := by decide +kernel

private theorem box17503_15_gram959_run : box17503_15_gram953_right.bind (run row17503Orientation.signs 142 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041403182a0a980a28591a470a474834381908184a082a0a98091a4a0819081a980) = box17503_15_gram959_run136 :=
  run_from_eq row17503Orientation.signs 8 134 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041403182a0a980a28591a470a474834381908184a082a0a98091a4a0819081a980 box17503_15_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 126 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041403182a0a980a28591a470a474834381 box17503_15_gram959_run8_eq (run_from_eq row17503Orientation.signs 8 118 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041 box17503_15_gram959_run16_eq (run_from_eq row17503Orientation.signs 8 110 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a0 box17503_15_gram959_run24_eq (run_from_eq row17503Orientation.signs 8 102 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a4 box17503_15_gram959_run32_eq (run_from_eq row17503Orientation.signs 8 94 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a081904184314031 box17503_15_gram959_run40_eq (run_from_eq row17503Orientation.signs 8 86 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a46194 box17503_15_gram959_run48_eq (run_from_eq row17503Orientation.signs 8 78 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0 box17503_15_gram959_run56_eq (run_from_eq row17503Orientation.signs 8 70 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671 box17503_15_gram959_run64_eq (run_from_eq row17503Orientation.signs 8 62 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a46194 box17503_15_gram959_run72_eq (run_from_eq row17503Orientation.signs 8 54 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a9806480 box17503_15_gram959_run80_eq (run_from_eq row17503Orientation.signs 8 46 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a341 box17503_15_gram959_run88_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a461946084 box17503_15_gram959_run96_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a032402140642061204310 box17503_15_gram959_run104_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431 box17503_15_gram959_run112_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a38073 box17503_15_gram959_run120_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a940 box17503_15_gram959_run128_eq (box17503_15_gram959_run136_eq)))))))))))))))))

def box17503_15_gram959 : Tree 11 := .close 142 0x321032a882a521a442a021a0a2404296a28582a3a341403192a0a9403240642043104296a285608482a3807390626052438186719271a34190418431403184a042a03240214064206120431050a84296a28592a491a470a46194608472a3748380736052978143818671a3418431403184a082a042a032a0a980648021406120431050a8a28591a470a4619460847483807360524381a08170818671a34190418431403184a082a042a021a0a9806120431050a8a28591a470a461947483807360524381a08190418431403184a082a021a0a980431050a8a28591a470a474838073438190418431403184a082a0a9804310a28591a470a480739041403182a0a980a28591a470a474834381908184a082a0a98091a4a0819081a980
private theorem box17503_15_gram959_checked : box17503_15_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram953_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram959_run (by decide +kernel)

def box17503_15_gram953 : Tree 11 := .split 16 0x91a48073a071431070a484314031431090a44031a9804310a041a03140314310 8 10 (-127423732327198) box17503_15_gram954 box17503_15_gram959
private theorem box17503_15_gram953_checked : box17503_15_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram947_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram953_run box17503_15_gram953_left_eq box17503_15_gram953_right_eq box17503_15_gram954_checked box17503_15_gram959_checked

def box17503_15_gram947 : Tree 11 := .split 10 0x90414031431091a4a983a3414031438170818731 1 10 (176538294099918) box17503_15_gram948 box17503_15_gram953
theorem box17503_15_gram947_checked : box17503_15_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram946_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram947_run box17503_15_gram947_left_eq box17503_15_gram947_right_eq box17503_15_gram948_checked box17503_15_gram953_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
