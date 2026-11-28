module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.Bounds

/-! # Gram checks for row 27785 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram0_left.bind (run row27785Orientation.signs 3 0x428784304381))).map Grid.toRows)
private def box27785_6_gram1_run0 : Option (Grid 12) := box27785_6_gram1_run0Rows.map Grid.ofRows
private theorem box27785_6_gram1_run0_eq : (box27785_6_gram0_left.bind (run row27785Orientation.signs 3 0x428784304381)) = box27785_6_gram1_run0 := by decide +kernel

private theorem box27785_6_gram1_run : box27785_6_gram0_left.bind (run row27785Orientation.signs 3 0x428784304381) = box27785_6_gram1_run0 :=
  box27785_6_gram1_run0_eq

private def box27785_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram1_run0 0 0 3 4 (93209472447703) false).map Grid.toRows)
private def box27785_6_gram1_left : Option (Grid 12) := box27785_6_gram1_leftRows.map Grid.ofRows
private theorem box27785_6_gram1_left_eq : splitChild? row27785Orientation.signs box27785_6_gram1_run0 0 0 3 4 (93209472447703) false = box27785_6_gram1_left := by decide +kernel

private def box27785_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram1_run0 0 0 3 4 (93209472447703) true).map Grid.toRows)
private def box27785_6_gram1_right : Option (Grid 12) := box27785_6_gram1_rightRows.map Grid.ofRows
private theorem box27785_6_gram1_right_eq : splitChild? row27785Orientation.signs box27785_6_gram1_run0 0 0 3 4 (93209472447703) true = box27785_6_gram1_right := by decide +kernel

private def box27785_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram1_left.bind (run row27785Orientation.signs 11 0xb1935031b384a193a053914350434351534154a35431))).map Grid.toRows)
private def box27785_6_gram2_run0 : Option (Grid 12) := box27785_6_gram2_run0Rows.map Grid.ofRows
private theorem box27785_6_gram2_run0_eq : (box27785_6_gram1_left.bind (run row27785Orientation.signs 11 0xb1935031b384a193a053914350434351534154a35431)) = box27785_6_gram2_run0 := by decide +kernel

private theorem box27785_6_gram2_run : box27785_6_gram1_left.bind (run row27785Orientation.signs 11 0xb1935031b384a193a053914350434351534154a35431) = box27785_6_gram2_run0 :=
  box27785_6_gram2_run0_eq

private def box27785_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram2_run0 0 0 4 8 (-139376518522396) false).map Grid.toRows)
private def box27785_6_gram2_left : Option (Grid 12) := box27785_6_gram2_leftRows.map Grid.ofRows
private theorem box27785_6_gram2_left_eq : splitChild? row27785Orientation.signs box27785_6_gram2_run0 0 0 4 8 (-139376518522396) false = box27785_6_gram2_left := by decide +kernel

private def box27785_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram2_run0 0 0 4 8 (-139376518522396) true).map Grid.toRows)
private def box27785_6_gram2_right : Option (Grid 12) := box27785_6_gram2_rightRows.map Grid.ofRows
private theorem box27785_6_gram2_right_eq : splitChild? row27785Orientation.signs box27785_6_gram2_run0 0 0 4 8 (-139376518522396) true = box27785_6_gram2_right := by decide +kernel

private def box27785_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram2_left.bind (run row27785Orientation.signs 4 0x93b1b384b1849184))).map Grid.toRows)
private def box27785_6_gram3_run0 : Option (Grid 12) := box27785_6_gram3_run0Rows.map Grid.ofRows
private theorem box27785_6_gram3_run0_eq : (box27785_6_gram2_left.bind (run row27785Orientation.signs 4 0x93b1b384b1849184)) = box27785_6_gram3_run0 := by decide +kernel

private theorem box27785_6_gram3_run : box27785_6_gram2_left.bind (run row27785Orientation.signs 4 0x93b1b384b1849184) = box27785_6_gram3_run0 :=
  box27785_6_gram3_run0_eq

def box27785_6_gram3 : Tree 12 := .close 4 0x93b1b384b1849184
private theorem box27785_6_gram3_checked : box27785_6_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram3_run (by decide +kernel)

private def box27785_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram2_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_6_gram4_run0 : Option (Grid 12) := box27785_6_gram4_run0Rows.map Grid.ofRows
private theorem box27785_6_gram4_run0_eq : (box27785_6_gram2_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_6_gram4_run0 := by decide +kernel

private theorem box27785_6_gram4_run : box27785_6_gram2_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_6_gram4_run0 :=
  box27785_6_gram4_run0_eq

private def box27785_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram4_run0 0 0 3 4 (71533663633809) false).map Grid.toRows)
private def box27785_6_gram4_left : Option (Grid 12) := box27785_6_gram4_leftRows.map Grid.ofRows
private theorem box27785_6_gram4_left_eq : splitChild? row27785Orientation.signs box27785_6_gram4_run0 0 0 3 4 (71533663633809) false = box27785_6_gram4_left := by decide +kernel

private def box27785_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram4_run0 0 0 3 4 (71533663633809) true).map Grid.toRows)
private def box27785_6_gram4_right : Option (Grid 12) := box27785_6_gram4_rightRows.map Grid.ofRows
private theorem box27785_6_gram4_right_eq : splitChild? row27785Orientation.signs box27785_6_gram4_run0 0 0 3 4 (71533663633809) true = box27785_6_gram4_right := by decide +kernel

private def box27785_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram4_left.bind (run row27785Orientation.signs 29 0xb064b493b043607276b164514351b7a8b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b59340939543a0434051954153415431))).map Grid.toRows)
private def box27785_6_gram5_run0 : Option (Grid 12) := box27785_6_gram5_run0Rows.map Grid.ofRows
private theorem box27785_6_gram5_run0_eq : (box27785_6_gram4_left.bind (run row27785Orientation.signs 29 0xb064b493b043607276b164514351b7a8b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b59340939543a0434051954153415431)) = box27785_6_gram5_run0 := by decide +kernel

private theorem box27785_6_gram5_run : box27785_6_gram4_left.bind (run row27785Orientation.signs 29 0xb064b493b043607276b164514351b7a8b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b59340939543a0434051954153415431) = box27785_6_gram5_run0 :=
  box27785_6_gram5_run0_eq

def box27785_6_gram5 : Tree 12 := .close 29 0xb064b493b043607276b164514351b7a8b3a861a5ba85a685b485648585a471a470a4a354a154a05454a3b59340939543a0434051954153415431
private theorem box27785_6_gram5_checked : box27785_6_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram5_run (by decide +kernel)

private def box27785_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram4_right.bind (run row27785Orientation.signs 19 0xa095b490a940a095b193b083b0439541b490a940b384b084b083a1439143a043904380434031))).map Grid.toRows)
private def box27785_6_gram6_run0 : Option (Grid 12) := box27785_6_gram6_run0Rows.map Grid.ofRows
private theorem box27785_6_gram6_run0_eq : (box27785_6_gram4_right.bind (run row27785Orientation.signs 19 0xa095b490a940a095b193b083b0439541b490a940b384b084b083a1439143a043904380434031)) = box27785_6_gram6_run0 := by decide +kernel

private theorem box27785_6_gram6_run : box27785_6_gram4_right.bind (run row27785Orientation.signs 19 0xa095b490a940a095b193b083b0439541b490a940b384b084b083a1439143a043904380434031) = box27785_6_gram6_run0 :=
  box27785_6_gram6_run0_eq

private def box27785_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram6_run0 0 0 4 8 (-123385977702073) false).map Grid.toRows)
private def box27785_6_gram6_left : Option (Grid 12) := box27785_6_gram6_leftRows.map Grid.ofRows
private theorem box27785_6_gram6_left_eq : splitChild? row27785Orientation.signs box27785_6_gram6_run0 0 0 4 8 (-123385977702073) false = box27785_6_gram6_left := by decide +kernel

private def box27785_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram6_run0 0 0 4 8 (-123385977702073) true).map Grid.toRows)
private def box27785_6_gram6_right : Option (Grid 12) := box27785_6_gram6_rightRows.map Grid.ofRows
private theorem box27785_6_gram6_right_eq : splitChild? row27785Orientation.signs box27785_6_gram6_run0 0 0 4 8 (-123385977702073) true = box27785_6_gram6_right := by decide +kernel

private def box27785_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram6_left.bind (run row27785Orientation.signs 10 0x52b65273b543b2403240428775a473a4a784b384))).map Grid.toRows)
private def box27785_6_gram7_run0 : Option (Grid 12) := box27785_6_gram7_run0Rows.map Grid.ofRows
private theorem box27785_6_gram7_run0_eq : (box27785_6_gram6_left.bind (run row27785Orientation.signs 10 0x52b65273b543b2403240428775a473a4a784b384)) = box27785_6_gram7_run0 := by decide +kernel

private theorem box27785_6_gram7_run : box27785_6_gram6_left.bind (run row27785Orientation.signs 10 0x52b65273b543b2403240428775a473a4a784b384) = box27785_6_gram7_run0 :=
  box27785_6_gram7_run0_eq

def box27785_6_gram7 : Tree 12 := .close 10 0x52b65273b543b2403240428775a473a4a784b384
private theorem box27785_6_gram7_checked : box27785_6_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram7_run (by decide +kernel)

private def box27785_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram6_right.bind (run row27785Orientation.signs 32 0x21b62185b275827561755273b54376527352753276b1b57182717351762121b0b490215052b6b276617575a471a454a35273b543a14376b2b07273515341b490b2403240a3b8b7a861a5a68573b485a475a470a454a3a143a043b07242b0b490ba40a3b8b7a870a4ba74b072a051b4903270ba40b7a8a09570a4a7847384b184a184b084ba40a940))).map Grid.toRows)
private def box27785_6_gram8_run0 : Option (Grid 12) := box27785_6_gram8_run0Rows.map Grid.ofRows
private theorem box27785_6_gram8_run0_eq : (box27785_6_gram6_right.bind (run row27785Orientation.signs 32 0x21b62185b275827561755273b54376527352753276b1b57182717351762121b0b490215052b6b276617575a471a454a35273b543a14376b2b07273515341b490b2403240a3b8b7a861a5a68573b485a475a470a454a3a143a043b07242b0b490ba40a3b8b7a870a4ba74b072a051b4903270ba40b7a8a09570a4a7847384b184a184b084ba40a940)) = box27785_6_gram8_run0 := by decide +kernel

private def box27785_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram8_run0.bind (run row27785Orientation.signs 32 0x21b62185b275827561755273b54376527352753276b1b57182717351762121b0b490215052b6b276617575a471a454a35273b543a14376b2b07273515341b490b2403240a3b8b7a8))).map Grid.toRows)
private def box27785_6_gram8_run32 : Option (Grid 12) := box27785_6_gram8_run32Rows.map Grid.ofRows
private theorem box27785_6_gram8_run32_eq : (box27785_6_gram8_run0.bind (run row27785Orientation.signs 32 0x21b62185b275827561755273b54376527352753276b1b57182717351762121b0b490215052b6b276617575a471a454a35273b543a14376b2b07273515341b490b2403240a3b8b7a8)) = box27785_6_gram8_run32 := by decide +kernel

private def box27785_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram8_run32.bind (run row27785Orientation.signs 4 0x21b62185b2758275))).map Grid.toRows)
private def box27785_6_gram8_run64 : Option (Grid 12) := box27785_6_gram8_run64Rows.map Grid.ofRows
private theorem box27785_6_gram8_run64_eq : (box27785_6_gram8_run32.bind (run row27785Orientation.signs 4 0x21b62185b2758275)) = box27785_6_gram8_run64 := by decide +kernel

private theorem box27785_6_gram8_run : box27785_6_gram6_right.bind (run row27785Orientation.signs 68 0x21b62185b275827561755273b54376527352753276b1b57182717351762121b0b490215052b6b276617575a471a454a35273b543a14376b2b07273515341b490b2403240a3b8b7a861a5a68573b485a475a470a454a3a143a043b07242b0b490ba40a3b8b7a870a4ba74b072a051b4903270ba40b7a8a09570a4a7847384b184a184b084ba40a940) = box27785_6_gram8_run64 :=
  run_from_eq row27785Orientation.signs 32 36 0x21b62185b275827561755273b54376527352753276b1b57182717351762121b0b490215052b6b276617575a471a454a35273b543a14376b2b07273515341b490b2403240a3b8b7a861a5a68573b485a475a470a454a3a143a043b07242b0b490ba40a3b8b7a870a4ba74b072a051b4903270ba40b7a8a09570a4a7847384b184a184b084ba40a940 box27785_6_gram8_run0_eq (run_from_eq row27785Orientation.signs 32 4 0x21b62185b275827561755273b54376527352753276b1b57182717351762121b0b490215052b6b276617575a471a454a35273b543a14376b2b07273515341b490b2403240a3b8b7a8 box27785_6_gram8_run32_eq (box27785_6_gram8_run64_eq))

def box27785_6_gram8 : Tree 12 := .close 68 0x21b62185b275827561755273b54376527352753276b1b57182717351762121b0b490215052b6b276617575a471a454a35273b543a14376b2b07273515341b490b2403240a3b8b7a861a5a68573b485a475a470a454a3a143a043b07242b0b490ba40a3b8b7a870a4ba74b072a051b4903270ba40b7a8a09570a4a7847384b184a184b084ba40a940
private theorem box27785_6_gram8_checked : box27785_6_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram8_run (by decide +kernel)

def box27785_6_gram6 : Tree 12 := .split 19 0xa095b490a940a095b193b083b0439541b490a940b384b084b083a1439143a043904380434031 4 8 (-123385977702073) box27785_6_gram7 box27785_6_gram8
private theorem box27785_6_gram6_checked : box27785_6_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram6_run box27785_6_gram6_left_eq box27785_6_gram6_right_eq box27785_6_gram7_checked box27785_6_gram8_checked

def box27785_6_gram4 : Tree 12 := .split 1 0xa784 3 4 (71533663633809) box27785_6_gram5 box27785_6_gram6
private theorem box27785_6_gram4_checked : box27785_6_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram4_run box27785_6_gram4_left_eq box27785_6_gram4_right_eq box27785_6_gram5_checked box27785_6_gram6_checked

def box27785_6_gram2 : Tree 12 := .split 11 0xb1935031b384a193a053914350434351534154a35431 4 8 (-139376518522396) box27785_6_gram3 box27785_6_gram4
private theorem box27785_6_gram2_checked : box27785_6_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram2_run box27785_6_gram2_left_eq box27785_6_gram2_right_eq box27785_6_gram3_checked box27785_6_gram4_checked

private def box27785_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram1_right.bind (run row27785Orientation.signs 32 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481b54154314031b4903270ba40b240843043b9a3b864b742b773b481b471b480b470b4ba84a7847384a084ba7454a3b193b0839143b04390438043b7814031b490843043b9a09881b471b480b4a784b184b1939143b043a0414031b490843043b9a1b875a4a784ba93b493b193b08398439143804354314031843043b9b384b483))).map Grid.toRows)
private def box27785_6_gram9_run0 : Option (Grid 12) := box27785_6_gram9_run0Rows.map Grid.ofRows
private theorem box27785_6_gram9_run0_eq : (box27785_6_gram1_right.bind (run row27785Orientation.signs 32 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481b54154314031b4903270ba40b240843043b9a3b864b742b773b481b471b480b470b4ba84a7847384a084ba7454a3b193b0839143b04390438043b7814031b490843043b9a09881b471b480b4a784b184b1939143b043a0414031b490843043b9a1b875a4a784ba93b493b193b08398439143804354314031843043b9b384b483)) = box27785_6_gram9_run0 := by decide +kernel

private def box27785_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram9_run0.bind (run row27785Orientation.signs 32 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481b54154314031b4903270ba40b240843043b9a3b864b742b773b481b471b480b470b4ba84a7847384a084ba7454a3b193b0839143b04390438043b7814031b490))).map Grid.toRows)
private def box27785_6_gram9_run32 : Option (Grid 12) := box27785_6_gram9_run32Rows.map Grid.ofRows
private theorem box27785_6_gram9_run32_eq : (box27785_6_gram9_run0.bind (run row27785Orientation.signs 32 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481b54154314031b4903270ba40b240843043b9a3b864b742b773b481b471b480b470b4ba84a7847384a084ba7454a3b193b0839143b04390438043b7814031b490)) = box27785_6_gram9_run32 := by decide +kernel

private def box27785_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram9_run32.bind (run row27785Orientation.signs 27 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481))).map Grid.toRows)
private def box27785_6_gram9_run64 : Option (Grid 12) := box27785_6_gram9_run64Rows.map Grid.ofRows
private theorem box27785_6_gram9_run64_eq : (box27785_6_gram9_run32.bind (run row27785Orientation.signs 27 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481)) = box27785_6_gram9_run64 := by decide +kernel

private theorem box27785_6_gram9_run : box27785_6_gram1_right.bind (run row27785Orientation.signs 91 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481b54154314031b4903270ba40b240843043b9a3b864b742b773b481b471b480b470b4ba84a7847384a084ba7454a3b193b0839143b04390438043b7814031b490843043b9a09881b471b480b4a784b184b1939143b043a0414031b490843043b9a1b875a4a784ba93b493b193b08398439143804354314031843043b9b384b483) = box27785_6_gram9_run64 :=
  run_from_eq row27785Orientation.signs 32 59 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481b54154314031b4903270ba40b240843043b9a3b864b742b773b481b471b480b470b4ba84a7847384a084ba7454a3b193b0839143b04390438043b7814031b490843043b9a09881b471b480b4a784b184b1939143b043a0414031b490843043b9a1b875a4a784ba93b493b193b08398439143804354314031843043b9b384b483 box27785_6_gram9_run0_eq (run_from_eq row27785Orientation.signs 32 27 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481b54154314031b4903270ba40b240843043b9a3b864b742b773b481b471b480b470b4ba84a7847384a084ba7454a3b193b0839143b04390438043b7814031b490 box27785_6_gram9_run32_eq (box27785_6_gram9_run64_eq))

def box27785_6_gram9 : Tree 12 := .close 91 0x706276b1617575a375323240762043b9a3b873a842b761b752b671b470b460b473a470a4a784b184ba74b083a0436072b78175816481b54154314031b4903270ba40b240843043b9a3b864b742b773b481b471b480b470b4ba84a7847384a084ba7454a3b193b0839143b04390438043b7814031b490843043b9a09881b471b480b4a784b184b1939143b043a0414031b490843043b9a1b875a4a784ba93b493b193b08398439143804354314031843043b9b384b483
private theorem box27785_6_gram9_checked : box27785_6_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram9_run (by decide +kernel)

def box27785_6_gram1 : Tree 12 := .split 3 0x428784304381 3 4 (93209472447703) box27785_6_gram2 box27785_6_gram9
theorem box27785_6_gram1_checked : box27785_6_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram1_run box27785_6_gram1_left_eq box27785_6_gram1_right_eq box27785_6_gram2_checked box27785_6_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
