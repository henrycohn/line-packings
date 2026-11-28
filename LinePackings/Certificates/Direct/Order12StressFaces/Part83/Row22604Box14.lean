module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box22604_14_start : Option (Grid 12) := box22604_14_startRows.map Grid.ofRows
private theorem box22604_14_start_eq : (some (angleStart row22604Pattern row22604Cuts (208959985835573, 209329421742506))) = box22604_14_start := by decide +kernel

private def box22604_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_start.bind (run row22604Orientation.signs 10 0x215332102153a8b2738273518531328021303210))).map Grid.toRows)
private def box22604_14_gram0_run0 : Option (Grid 12) := box22604_14_gram0_run0Rows.map Grid.ofRows
private theorem box22604_14_gram0_run0_eq : (box22604_14_start.bind (run row22604Orientation.signs 10 0x215332102153a8b2738273518531328021303210)) = box22604_14_gram0_run0 := by decide +kernel

private theorem box22604_14_gram0_run : box22604_14_start.bind (run row22604Orientation.signs 10 0x215332102153a8b2738273518531328021303210) = box22604_14_gram0_run0 :=
  box22604_14_gram0_run0_eq

private def box22604_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram0_run0 0 0 2 3 (54544591172548) false).map Grid.toRows)
private def box22604_14_gram0_left : Option (Grid 12) := box22604_14_gram0_leftRows.map Grid.ofRows
private theorem box22604_14_gram0_left_eq : splitChild? row22604Orientation.signs box22604_14_gram0_run0 0 0 2 3 (54544591172548) false = box22604_14_gram0_left := by decide +kernel

private def box22604_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram0_run0 0 0 2 3 (54544591172548) true).map Grid.toRows)
private def box22604_14_gram0_right : Option (Grid 12) := box22604_14_gram0_rightRows.map Grid.ofRows
private theorem box22604_14_gram0_right_eq : splitChild? row22604Orientation.signs box22604_14_gram0_run0 0 0 2 3 (54544591172548) true = box22604_14_gram0_right := by decide +kernel

private def box22604_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram0_left.bind (run row22604Orientation.signs 1 0xa475))).map Grid.toRows)
private def box22604_14_gram1_run0 : Option (Grid 12) := box22604_14_gram1_run0Rows.map Grid.ofRows
private theorem box22604_14_gram1_run0_eq : (box22604_14_gram0_left.bind (run row22604Orientation.signs 1 0xa475)) = box22604_14_gram1_run0 := by decide +kernel

private theorem box22604_14_gram1_run : box22604_14_gram0_left.bind (run row22604Orientation.signs 1 0xa475) = box22604_14_gram1_run0 :=
  box22604_14_gram1_run0_eq

private def box22604_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram1_run0 0 0 0 9 (52210837497069) false).map Grid.toRows)
private def box22604_14_gram1_left : Option (Grid 12) := box22604_14_gram1_leftRows.map Grid.ofRows
private theorem box22604_14_gram1_left_eq : splitChild? row22604Orientation.signs box22604_14_gram1_run0 0 0 0 9 (52210837497069) false = box22604_14_gram1_left := by decide +kernel

private def box22604_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram1_run0 0 0 0 9 (52210837497069) true).map Grid.toRows)
private def box22604_14_gram1_right : Option (Grid 12) := box22604_14_gram1_rightRows.map Grid.ofRows
private theorem box22604_14_gram1_right_eq : splitChild? row22604Orientation.signs box22604_14_gram1_run0 0 0 0 9 (52210837497069) true = box22604_14_gram1_right := by decide +kernel

private theorem box22604_14_gram2_run : box22604_14_gram1_left.bind (run row22604Orientation.signs 0 0x0) = box22604_14_gram1_left :=
  run_from_zero row22604Orientation.signs 0 box22604_14_gram1_left

private def box22604_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram1_left 0 0 2 3 (41661476715629) false).map Grid.toRows)
private def box22604_14_gram2_left : Option (Grid 12) := box22604_14_gram2_leftRows.map Grid.ofRows
private theorem box22604_14_gram2_left_eq : splitChild? row22604Orientation.signs box22604_14_gram1_left 0 0 2 3 (41661476715629) false = box22604_14_gram2_left := by decide +kernel

private def box22604_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram1_left 0 0 2 3 (41661476715629) true).map Grid.toRows)
private def box22604_14_gram2_right : Option (Grid 12) := box22604_14_gram2_rightRows.map Grid.ofRows
private theorem box22604_14_gram2_right_eq : splitChild? row22604Orientation.signs box22604_14_gram1_left 0 0 2 3 (41661476715629) true = box22604_14_gram2_right := by decide +kernel

private def box22604_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram2_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_14_gram3_run0 : Option (Grid 12) := box22604_14_gram3_run0Rows.map Grid.ofRows
private theorem box22604_14_gram3_run0_eq : (box22604_14_gram2_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_14_gram3_run0 := by decide +kernel

private theorem box22604_14_gram3_run : box22604_14_gram2_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_14_gram3_run0 :=
  box22604_14_gram3_run0_eq

private def box22604_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram3_run0 0 0 0 9 (40494599877889) false).map Grid.toRows)
private def box22604_14_gram3_left : Option (Grid 12) := box22604_14_gram3_leftRows.map Grid.ofRows
private theorem box22604_14_gram3_left_eq : splitChild? row22604Orientation.signs box22604_14_gram3_run0 0 0 0 9 (40494599877889) false = box22604_14_gram3_left := by decide +kernel

private def box22604_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram3_run0 0 0 0 9 (40494599877889) true).map Grid.toRows)
private def box22604_14_gram3_right : Option (Grid 12) := box22604_14_gram3_rightRows.map Grid.ofRows
private theorem box22604_14_gram3_right_eq : splitChild? row22604Orientation.signs box22604_14_gram3_run0 0 0 0 9 (40494599877889) true = box22604_14_gram3_right := by decide +kernel

private def box22604_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram3_left.bind (run row22604Orientation.signs 8 0x65828532829698308032639092309130))).map Grid.toRows)
private def box22604_14_gram4_run0 : Option (Grid 12) := box22604_14_gram4_run0Rows.map Grid.ofRows
private theorem box22604_14_gram4_run0_eq : (box22604_14_gram3_left.bind (run row22604Orientation.signs 8 0x65828532829698308032639092309130)) = box22604_14_gram4_run0 := by decide +kernel

private theorem box22604_14_gram4_run : box22604_14_gram3_left.bind (run row22604Orientation.signs 8 0x65828532829698308032639092309130) = box22604_14_gram4_run0 :=
  box22604_14_gram4_run0_eq

private def box22604_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram4_run0 0 0 2 3 (35219919487169) false).map Grid.toRows)
private def box22604_14_gram4_left : Option (Grid 12) := box22604_14_gram4_leftRows.map Grid.ofRows
private theorem box22604_14_gram4_left_eq : splitChild? row22604Orientation.signs box22604_14_gram4_run0 0 0 2 3 (35219919487169) false = box22604_14_gram4_left := by decide +kernel

private def box22604_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram4_run0 0 0 2 3 (35219919487169) true).map Grid.toRows)
private def box22604_14_gram4_right : Option (Grid 12) := box22604_14_gram4_rightRows.map Grid.ofRows
private theorem box22604_14_gram4_right_eq : splitChild? row22604Orientation.signs box22604_14_gram4_run0 0 0 2 3 (35219919487169) true = box22604_14_gram4_right := by decide +kernel

private def box22604_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram4_left.bind (run row22604Orientation.signs 14 0x85a66193658285328032918082969863635261528032502192302130))).map Grid.toRows)
private def box22604_14_gram5_run0 : Option (Grid 12) := box22604_14_gram5_run0Rows.map Grid.ofRows
private theorem box22604_14_gram5_run0_eq : (box22604_14_gram4_left.bind (run row22604Orientation.signs 14 0x85a66193658285328032918082969863635261528032502192302130)) = box22604_14_gram5_run0 := by decide +kernel

private theorem box22604_14_gram5_run : box22604_14_gram4_left.bind (run row22604Orientation.signs 14 0x85a66193658285328032918082969863635261528032502192302130) = box22604_14_gram5_run0 :=
  box22604_14_gram5_run0_eq

private def box22604_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram5_run0 0 0 0 9 (34636481068299) false).map Grid.toRows)
private def box22604_14_gram5_left : Option (Grid 12) := box22604_14_gram5_leftRows.map Grid.ofRows
private theorem box22604_14_gram5_left_eq : splitChild? row22604Orientation.signs box22604_14_gram5_run0 0 0 0 9 (34636481068299) false = box22604_14_gram5_left := by decide +kernel

private def box22604_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram5_run0 0 0 0 9 (34636481068299) true).map Grid.toRows)
private def box22604_14_gram5_right : Option (Grid 12) := box22604_14_gram5_rightRows.map Grid.ofRows
private theorem box22604_14_gram5_right_eq : splitChild? row22604Orientation.signs box22604_14_gram5_run0 0 0 0 9 (34636481068299) true = box22604_14_gram5_right := by decide +kernel

private def box22604_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram5_left.bind (run row22604Orientation.signs 22 0x8253538285a6a895a893a36285329830951085a6829680969586a386a2659863956265326390983092309130))).map Grid.toRows)
private def box22604_14_gram6_run0 : Option (Grid 12) := box22604_14_gram6_run0Rows.map Grid.ofRows
private theorem box22604_14_gram6_run0_eq : (box22604_14_gram5_left.bind (run row22604Orientation.signs 22 0x8253538285a6a895a893a36285329830951085a6829680969586a386a2659863956265326390983092309130)) = box22604_14_gram6_run0 := by decide +kernel

private theorem box22604_14_gram6_run : box22604_14_gram5_left.bind (run row22604Orientation.signs 22 0x8253538285a6a895a893a36285329830951085a6829680969586a386a2659863956265326390983092309130) = box22604_14_gram6_run0 :=
  box22604_14_gram6_run0_eq

def box22604_14_gram6 : Tree 12 := .close 22 0x8253538285a6a895a893a36285329830951085a6829680969586a386a2659863956265326390983092309130
private theorem box22604_14_gram6_checked : box22604_14_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_14_gram6_run (by decide +kernel)

private def box22604_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram5_right.bind (run row22604Orientation.signs 24 0x40314390a0514031a1757194753243919830913080329160951082969764986395626490639043906190918098309230))).map Grid.toRows)
private def box22604_14_gram7_run0 : Option (Grid 12) := box22604_14_gram7_run0Rows.map Grid.ofRows
private theorem box22604_14_gram7_run0_eq : (box22604_14_gram5_right.bind (run row22604Orientation.signs 24 0x40314390a0514031a1757194753243919830913080329160951082969764986395626490639043906190918098309230)) = box22604_14_gram7_run0 := by decide +kernel

private theorem box22604_14_gram7_run : box22604_14_gram5_right.bind (run row22604Orientation.signs 24 0x40314390a0514031a1757194753243919830913080329160951082969764986395626490639043906190918098309230) = box22604_14_gram7_run0 :=
  box22604_14_gram7_run0_eq

private def box22604_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram7_run0 0 0 2 3 (31999140872939) false).map Grid.toRows)
private def box22604_14_gram7_left : Option (Grid 12) := box22604_14_gram7_leftRows.map Grid.ofRows
private theorem box22604_14_gram7_left_eq : splitChild? row22604Orientation.signs box22604_14_gram7_run0 0 0 2 3 (31999140872939) false = box22604_14_gram7_left := by decide +kernel

private def box22604_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram7_run0 0 0 2 3 (31999140872939) true).map Grid.toRows)
private def box22604_14_gram7_right : Option (Grid 12) := box22604_14_gram7_rightRows.map Grid.ofRows
private theorem box22604_14_gram7_right_eq : splitChild? row22604Orientation.signs box22604_14_gram7_run0 0 0 2 3 (31999140872939) true = box22604_14_gram7_right := by decide +kernel

private def box22604_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram7_left.bind (run row22604Orientation.signs 32 0xa285a263a8538253a3825382a352a832853285a6a2968296a986a386a395a285a2536582a382a3528532a890a3609830a2968296a386a095a275986395626352753280327321502192302130))).map Grid.toRows)
private def box22604_14_gram8_run0 : Option (Grid 12) := box22604_14_gram8_run0Rows.map Grid.ofRows
private theorem box22604_14_gram8_run0_eq : (box22604_14_gram7_left.bind (run row22604Orientation.signs 32 0xa285a263a8538253a3825382a352a832853285a6a2968296a986a386a395a285a2536582a382a3528532a890a3609830a2968296a386a095a275986395626352753280327321502192302130)) = box22604_14_gram8_run0 := by decide +kernel

private def box22604_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram8_run0.bind (run row22604Orientation.signs 6 0xa285a263a8538253a3825382))).map Grid.toRows)
private def box22604_14_gram8_run32 : Option (Grid 12) := box22604_14_gram8_run32Rows.map Grid.ofRows
private theorem box22604_14_gram8_run32_eq : (box22604_14_gram8_run0.bind (run row22604Orientation.signs 6 0xa285a263a8538253a3825382)) = box22604_14_gram8_run32 := by decide +kernel

private theorem box22604_14_gram8_run : box22604_14_gram7_left.bind (run row22604Orientation.signs 38 0xa285a263a8538253a3825382a352a832853285a6a2968296a986a386a395a285a2536582a382a3528532a890a3609830a2968296a386a095a275986395626352753280327321502192302130) = box22604_14_gram8_run32 :=
  run_from_eq row22604Orientation.signs 32 6 0xa285a263a8538253a3825382a352a832853285a6a2968296a986a386a395a285a2536582a382a3528532a890a3609830a2968296a386a095a275986395626352753280327321502192302130 box22604_14_gram8_run0_eq (box22604_14_gram8_run32_eq)

def box22604_14_gram8 : Tree 12 := .close 38 0xa285a263a8538253a3825382a352a832853285a6a2968296a986a386a395a285a2536582a382a3528532a890a3609830a2968296a386a095a275986395626352753280327321502192302130
private theorem box22604_14_gram8_checked : box22604_14_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box22604_14_gram8_run (by decide +kernel)

private def box22604_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram7_right.bind (run row22604Orientation.signs 32 0x928682a5a263a3828532a890639098609830a2968296a395a295a095a275608484939863956263526342843280329531923142314031532150216490439092302130))).map Grid.toRows)
private def box22604_14_gram9_run0 : Option (Grid 12) := box22604_14_gram9_run0Rows.map Grid.ofRows
private theorem box22604_14_gram9_run0_eq : (box22604_14_gram7_right.bind (run row22604Orientation.signs 32 0x928682a5a263a3828532a890639098609830a2968296a395a295a095a275608484939863956263526342843280329531923142314031532150216490439092302130)) = box22604_14_gram9_run0 := by decide +kernel

private def box22604_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram9_run0.bind (run row22604Orientation.signs 1 0x9286))).map Grid.toRows)
private def box22604_14_gram9_run32 : Option (Grid 12) := box22604_14_gram9_run32Rows.map Grid.ofRows
private theorem box22604_14_gram9_run32_eq : (box22604_14_gram9_run0.bind (run row22604Orientation.signs 1 0x9286)) = box22604_14_gram9_run32 := by decide +kernel

private theorem box22604_14_gram9_run : box22604_14_gram7_right.bind (run row22604Orientation.signs 33 0x928682a5a263a3828532a890639098609830a2968296a395a295a095a275608484939863956263526342843280329531923142314031532150216490439092302130) = box22604_14_gram9_run32 :=
  run_from_eq row22604Orientation.signs 32 1 0x928682a5a263a3828532a890639098609830a2968296a395a295a095a275608484939863956263526342843280329531923142314031532150216490439092302130 box22604_14_gram9_run0_eq (box22604_14_gram9_run32_eq)

def box22604_14_gram9 : Tree 12 := .close 33 0x928682a5a263a3828532a890639098609830a2968296a395a295a095a275608484939863956263526342843280329531923142314031532150216490439092302130
private theorem box22604_14_gram9_checked : box22604_14_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box22604_14_gram9_run (by decide +kernel)

def box22604_14_gram7 : Tree 12 := .split 24 0x40314390a0514031a1757194753243919830913080329160951082969764986395626490639043906190918098309230 2 3 (31999140872939) box22604_14_gram8 box22604_14_gram9
private theorem box22604_14_gram7_checked : box22604_14_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box22604_14_gram7_run box22604_14_gram7_left_eq box22604_14_gram7_right_eq box22604_14_gram8_checked box22604_14_gram9_checked

def box22604_14_gram5 : Tree 12 := .split 14 0x85a66193658285328032918082969863635261528032502192302130 0 9 (34636481068299) box22604_14_gram6 box22604_14_gram7
private theorem box22604_14_gram5_checked : box22604_14_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box22604_14_gram5_run box22604_14_gram5_left_eq box22604_14_gram5_right_eq box22604_14_gram6_checked box22604_14_gram7_checked

private def box22604_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram4_right.bind (run row22604Orientation.signs 3 0x325121305320))).map Grid.toRows)
private def box22604_14_gram10_run0 : Option (Grid 12) := box22604_14_gram10_run0Rows.map Grid.ofRows
private theorem box22604_14_gram10_run0_eq : (box22604_14_gram4_right.bind (run row22604Orientation.signs 3 0x325121305320)) = box22604_14_gram10_run0 := by decide +kernel

private theorem box22604_14_gram10_run : box22604_14_gram4_right.bind (run row22604Orientation.signs 3 0x325121305320) = box22604_14_gram10_run0 :=
  box22604_14_gram10_run0_eq

def box22604_14_gram10 : Tree 12 := .close 3 0x325121305320
private theorem box22604_14_gram10_checked : box22604_14_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_14_gram10_run (by decide +kernel)

def box22604_14_gram4 : Tree 12 := .split 8 0x65828532829698308032639092309130 2 3 (35219919487169) box22604_14_gram5 box22604_14_gram10
private theorem box22604_14_gram4_checked : box22604_14_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_14_gram4_run box22604_14_gram4_left_eq box22604_14_gram4_right_eq box22604_14_gram5_checked box22604_14_gram10_checked

private def box22604_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram3_right.bind (run row22604Orientation.signs 2 0x97646490))).map Grid.toRows)
private def box22604_14_gram11_run0 : Option (Grid 12) := box22604_14_gram11_run0Rows.map Grid.ofRows
private theorem box22604_14_gram11_run0_eq : (box22604_14_gram3_right.bind (run row22604Orientation.signs 2 0x97646490)) = box22604_14_gram11_run0 := by decide +kernel

private theorem box22604_14_gram11_run : box22604_14_gram3_right.bind (run row22604Orientation.signs 2 0x97646490) = box22604_14_gram11_run0 :=
  box22604_14_gram11_run0_eq

private def box22604_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram11_run0 0 0 2 3 (35219919487169) false).map Grid.toRows)
private def box22604_14_gram11_left : Option (Grid 12) := box22604_14_gram11_leftRows.map Grid.ofRows
private theorem box22604_14_gram11_left_eq : splitChild? row22604Orientation.signs box22604_14_gram11_run0 0 0 2 3 (35219919487169) false = box22604_14_gram11_left := by decide +kernel

private def box22604_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram11_run0 0 0 2 3 (35219919487169) true).map Grid.toRows)
private def box22604_14_gram11_right : Option (Grid 12) := box22604_14_gram11_rightRows.map Grid.ofRows
private theorem box22604_14_gram11_right_eq : splitChild? row22604Orientation.signs box22604_14_gram11_run0 0 0 2 3 (35219919487169) true = box22604_14_gram11_right := by decide +kernel

private def box22604_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram11_left.bind (run row22604Orientation.signs 17 0x4031a275753273414390635240314390654071945471974171944391913091808032))).map Grid.toRows)
private def box22604_14_gram12_run0 : Option (Grid 12) := box22604_14_gram12_run0Rows.map Grid.ofRows
private theorem box22604_14_gram12_run0_eq : (box22604_14_gram11_left.bind (run row22604Orientation.signs 17 0x4031a275753273414390635240314390654071945471974171944391913091808032)) = box22604_14_gram12_run0 := by decide +kernel

private theorem box22604_14_gram12_run : box22604_14_gram11_left.bind (run row22604Orientation.signs 17 0x4031a275753273414390635240314390654071945471974171944391913091808032) = box22604_14_gram12_run0 :=
  box22604_14_gram12_run0_eq

private def box22604_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram12_run0 0 0 0 9 (46352718687479) false).map Grid.toRows)
private def box22604_14_gram12_left : Option (Grid 12) := box22604_14_gram12_leftRows.map Grid.ofRows
private theorem box22604_14_gram12_left_eq : splitChild? row22604Orientation.signs box22604_14_gram12_run0 0 0 0 9 (46352718687479) false = box22604_14_gram12_left := by decide +kernel

private def box22604_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram12_run0 0 0 0 9 (46352718687479) true).map Grid.toRows)
private def box22604_14_gram12_right : Option (Grid 12) := box22604_14_gram12_rightRows.map Grid.ofRows
private theorem box22604_14_gram12_right_eq : splitChild? row22604Orientation.signs box22604_14_gram12_run0 0 0 0 9 (46352718687479) true = box22604_14_gram12_right := by decide +kernel

private def box22604_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram12_left.bind (run row22604Orientation.signs 32 0x8253538285a6825365a285a6a296a986a895a285a253a832983085a6a386a893a352853280325341439095406540a2968296a386a27598639562a36275327341403164906390439098309230))).map Grid.toRows)
private def box22604_14_gram13_run0 : Option (Grid 12) := box22604_14_gram13_run0Rows.map Grid.ofRows
private theorem box22604_14_gram13_run0_eq : (box22604_14_gram12_left.bind (run row22604Orientation.signs 32 0x8253538285a6825365a285a6a296a986a895a285a253a832983085a6a386a893a352853280325341439095406540a2968296a386a27598639562a36275327341403164906390439098309230)) = box22604_14_gram13_run0 := by decide +kernel

private def box22604_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram13_run0.bind (run row22604Orientation.signs 6 0x8253538285a6825365a285a6))).map Grid.toRows)
private def box22604_14_gram13_run32 : Option (Grid 12) := box22604_14_gram13_run32Rows.map Grid.ofRows
private theorem box22604_14_gram13_run32_eq : (box22604_14_gram13_run0.bind (run row22604Orientation.signs 6 0x8253538285a6825365a285a6)) = box22604_14_gram13_run32 := by decide +kernel

private theorem box22604_14_gram13_run : box22604_14_gram12_left.bind (run row22604Orientation.signs 38 0x8253538285a6825365a285a6a296a986a895a285a253a832983085a6a386a893a352853280325341439095406540a2968296a386a27598639562a36275327341403164906390439098309230) = box22604_14_gram13_run32 :=
  run_from_eq row22604Orientation.signs 32 6 0x8253538285a6825365a285a6a296a986a895a285a253a832983085a6a386a893a352853280325341439095406540a2968296a386a27598639562a36275327341403164906390439098309230 box22604_14_gram13_run0_eq (box22604_14_gram13_run32_eq)

def box22604_14_gram13 : Tree 12 := .close 38 0x8253538285a6825365a285a6a296a986a895a285a253a832983085a6a386a893a352853280325341439095406540a2968296a386a27598639562a36275327341403164906390439098309230
private theorem box22604_14_gram13_checked : box22604_14_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box22604_14_gram13_run (by decide +kernel)

private def box22604_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram12_right.bind (run row22604Orientation.signs 22 0x82535382853285a665a2a253a832a386a395a893a352954153415431a296a386a36243916390983092309130))).map Grid.toRows)
private def box22604_14_gram14_run0 : Option (Grid 12) := box22604_14_gram14_run0Rows.map Grid.ofRows
private theorem box22604_14_gram14_run0_eq : (box22604_14_gram12_right.bind (run row22604Orientation.signs 22 0x82535382853285a665a2a253a832a386a395a893a352954153415431a296a386a36243916390983092309130)) = box22604_14_gram14_run0 := by decide +kernel

private theorem box22604_14_gram14_run : box22604_14_gram12_right.bind (run row22604Orientation.signs 22 0x82535382853285a665a2a253a832a386a395a893a352954153415431a296a386a36243916390983092309130) = box22604_14_gram14_run0 :=
  box22604_14_gram14_run0_eq

def box22604_14_gram14 : Tree 12 := .close 22 0x82535382853285a665a2a253a832a386a395a893a352954153415431a296a386a36243916390983092309130
private theorem box22604_14_gram14_checked : box22604_14_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box22604_14_gram14_run (by decide +kernel)

def box22604_14_gram12 : Tree 12 := .split 17 0x4031a275753273414390635240314390654071945471974171944391913091808032 0 9 (46352718687479) box22604_14_gram13 box22604_14_gram14
private theorem box22604_14_gram12_checked : box22604_14_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box22604_14_gram12_run box22604_14_gram12_left_eq box22604_14_gram12_right_eq box22604_14_gram13_checked box22604_14_gram14_checked

private def box22604_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram11_right.bind (run row22604Orientation.signs 3 0x325121305320))).map Grid.toRows)
private def box22604_14_gram15_run0 : Option (Grid 12) := box22604_14_gram15_run0Rows.map Grid.ofRows
private theorem box22604_14_gram15_run0_eq : (box22604_14_gram11_right.bind (run row22604Orientation.signs 3 0x325121305320)) = box22604_14_gram15_run0 := by decide +kernel

private theorem box22604_14_gram15_run : box22604_14_gram11_right.bind (run row22604Orientation.signs 3 0x325121305320) = box22604_14_gram15_run0 :=
  box22604_14_gram15_run0_eq

def box22604_14_gram15 : Tree 12 := .close 3 0x325121305320
private theorem box22604_14_gram15_checked : box22604_14_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_14_gram15_run (by decide +kernel)

def box22604_14_gram11 : Tree 12 := .split 2 0x97646490 2 3 (35219919487169) box22604_14_gram12 box22604_14_gram15
private theorem box22604_14_gram11_checked : box22604_14_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_14_gram11_run box22604_14_gram11_left_eq box22604_14_gram11_right_eq box22604_14_gram12_checked box22604_14_gram15_checked

def box22604_14_gram3 : Tree 12 := .split 2 0x50212130 0 9 (40494599877889) box22604_14_gram4 box22604_14_gram11
private theorem box22604_14_gram3_checked : box22604_14_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_14_gram3_run box22604_14_gram3_left_eq box22604_14_gram3_right_eq box22604_14_gram4_checked box22604_14_gram11_checked

private def box22604_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_14_gram16_run0 : Option (Grid 12) := box22604_14_gram16_run0Rows.map Grid.ofRows
private theorem box22604_14_gram16_run0_eq : (box22604_14_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_14_gram16_run0 := by decide +kernel

private theorem box22604_14_gram16_run : box22604_14_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_14_gram16_run0 :=
  box22604_14_gram16_run0_eq

def box22604_14_gram16 : Tree 12 := .close 2 0x50212130
private theorem box22604_14_gram16_checked : box22604_14_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_14_gram16_run (by decide +kernel)

def box22604_14_gram2 : Tree 12 := .split 0 0x0 2 3 (41661476715629) box22604_14_gram3 box22604_14_gram16
private theorem box22604_14_gram2_checked : box22604_14_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_14_gram2_run box22604_14_gram2_left_eq box22604_14_gram2_right_eq box22604_14_gram3_checked box22604_14_gram16_checked

private def box22604_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram1_right.bind (run row22604Orientation.signs 6 0x9541543143919130a0969140))).map Grid.toRows)
private def box22604_14_gram17_run0 : Option (Grid 12) := box22604_14_gram17_run0Rows.map Grid.ofRows
private theorem box22604_14_gram17_run0_eq : (box22604_14_gram1_right.bind (run row22604Orientation.signs 6 0x9541543143919130a0969140)) = box22604_14_gram17_run0 := by decide +kernel

private theorem box22604_14_gram17_run : box22604_14_gram1_right.bind (run row22604Orientation.signs 6 0x9541543143919130a0969140) = box22604_14_gram17_run0 :=
  box22604_14_gram17_run0_eq

private def box22604_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram17_run0 0 0 2 3 (41661476715629) false).map Grid.toRows)
private def box22604_14_gram17_left : Option (Grid 12) := box22604_14_gram17_leftRows.map Grid.ofRows
private theorem box22604_14_gram17_left_eq : splitChild? row22604Orientation.signs box22604_14_gram17_run0 0 0 2 3 (41661476715629) false = box22604_14_gram17_left := by decide +kernel

private def box22604_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram17_run0 0 0 2 3 (41661476715629) true).map Grid.toRows)
private def box22604_14_gram17_right : Option (Grid 12) := box22604_14_gram17_rightRows.map Grid.ofRows
private theorem box22604_14_gram17_right_eq : splitChild? row22604Orientation.signs box22604_14_gram17_run0 0 0 2 3 (41661476715629) true = box22604_14_gram17_right := by decide +kernel

private def box22604_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram17_left.bind (run row22604Orientation.signs 32 0x71949753635254715341953140314390954071949753403195404351534195315471719497539540547154314031502143907194975353419531403143905341403143515471a275719497532153658285327532803295312130))).map Grid.toRows)
private def box22604_14_gram18_run0 : Option (Grid 12) := box22604_14_gram18_run0Rows.map Grid.ofRows
private theorem box22604_14_gram18_run0_eq : (box22604_14_gram17_left.bind (run row22604Orientation.signs 32 0x71949753635254715341953140314390954071949753403195404351534195315471719497539540547154314031502143907194975353419531403143905341403143515471a275719497532153658285327532803295312130)) = box22604_14_gram18_run0 := by decide +kernel

private def box22604_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram18_run0.bind (run row22604Orientation.signs 13 0x7194975363525471534195314031439095407194975340319540))).map Grid.toRows)
private def box22604_14_gram18_run32 : Option (Grid 12) := box22604_14_gram18_run32Rows.map Grid.ofRows
private theorem box22604_14_gram18_run32_eq : (box22604_14_gram18_run0.bind (run row22604Orientation.signs 13 0x7194975363525471534195314031439095407194975340319540)) = box22604_14_gram18_run32 := by decide +kernel

private theorem box22604_14_gram18_run : box22604_14_gram17_left.bind (run row22604Orientation.signs 45 0x71949753635254715341953140314390954071949753403195404351534195315471719497539540547154314031502143907194975353419531403143905341403143515471a275719497532153658285327532803295312130) = box22604_14_gram18_run32 :=
  run_from_eq row22604Orientation.signs 32 13 0x71949753635254715341953140314390954071949753403195404351534195315471719497539540547154314031502143907194975353419531403143905341403143515471a275719497532153658285327532803295312130 box22604_14_gram18_run0_eq (box22604_14_gram18_run32_eq)

private def box22604_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram18_run32 0 0 0 9 (63927075116249) false).map Grid.toRows)
private def box22604_14_gram18_left : Option (Grid 12) := box22604_14_gram18_leftRows.map Grid.ofRows
private theorem box22604_14_gram18_left_eq : splitChild? row22604Orientation.signs box22604_14_gram18_run32 0 0 0 9 (63927075116249) false = box22604_14_gram18_left := by decide +kernel

private def box22604_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram18_run32 0 0 0 9 (63927075116249) true).map Grid.toRows)
private def box22604_14_gram18_right : Option (Grid 12) := box22604_14_gram18_rightRows.map Grid.ofRows
private theorem box22604_14_gram18_right_eq : splitChild? row22604Orientation.signs box22604_14_gram18_run32 0 0 0 9 (63927075116249) true = box22604_14_gram18_right := by decide +kernel

private def box22604_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram18_left.bind (run row22604Orientation.signs 32 0x7194975354719741734153419531403164904390954071949753a8b2753254719741734153419531403143909540a296719497535471403163904390954092309130))).map Grid.toRows)
private def box22604_14_gram19_run0 : Option (Grid 12) := box22604_14_gram19_run0Rows.map Grid.ofRows
private theorem box22604_14_gram19_run0_eq : (box22604_14_gram18_left.bind (run row22604Orientation.signs 32 0x7194975354719741734153419531403164904390954071949753a8b2753254719741734153419531403143909540a296719497535471403163904390954092309130)) = box22604_14_gram19_run0 := by decide +kernel

private def box22604_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram19_run0.bind (run row22604Orientation.signs 1 0x7194))).map Grid.toRows)
private def box22604_14_gram19_run32 : Option (Grid 12) := box22604_14_gram19_run32Rows.map Grid.ofRows
private theorem box22604_14_gram19_run32_eq : (box22604_14_gram19_run0.bind (run row22604Orientation.signs 1 0x7194)) = box22604_14_gram19_run32 := by decide +kernel

private theorem box22604_14_gram19_run : box22604_14_gram18_left.bind (run row22604Orientation.signs 33 0x7194975354719741734153419531403164904390954071949753a8b2753254719741734153419531403143909540a296719497535471403163904390954092309130) = box22604_14_gram19_run32 :=
  run_from_eq row22604Orientation.signs 32 1 0x7194975354719741734153419531403164904390954071949753a8b2753254719741734153419531403143909540a296719497535471403163904390954092309130 box22604_14_gram19_run0_eq (box22604_14_gram19_run32_eq)

private def box22604_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram19_run32 0 0 2 3 (35219919487169) false).map Grid.toRows)
private def box22604_14_gram19_left : Option (Grid 12) := box22604_14_gram19_leftRows.map Grid.ofRows
private theorem box22604_14_gram19_left_eq : splitChild? row22604Orientation.signs box22604_14_gram19_run32 0 0 2 3 (35219919487169) false = box22604_14_gram19_left := by decide +kernel

private def box22604_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_14_gram19_run32 0 0 2 3 (35219919487169) true).map Grid.toRows)
private def box22604_14_gram19_right : Option (Grid 12) := box22604_14_gram19_rightRows.map Grid.ofRows
private theorem box22604_14_gram19_right_eq : splitChild? row22604Orientation.signs box22604_14_gram19_run32 0 0 2 3 (35219919487169) true = box22604_14_gram19_right := by decide +kernel

private def box22604_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram19_left.bind (run row22604Orientation.signs 32 0xa283a263a253825363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8329531a46085a6a386a395a095a285a253a8325341953143909540654085a6a386a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130))).map Grid.toRows)
private def box22604_14_gram20_run0 : Option (Grid 12) := box22604_14_gram20_run0Rows.map Grid.ofRows
private theorem box22604_14_gram20_run0_eq : (box22604_14_gram19_left.bind (run row22604Orientation.signs 32 0xa283a263a253825363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8329531a46085a6a386a395a095a285a253a8325341953143909540654085a6a386a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130)) = box22604_14_gram20_run0 := by decide +kernel

private def box22604_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram20_run0.bind (run row22604Orientation.signs 32 0xa283a263a253825363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8329531a46085a6a386a395a095a285a253a8325341953143909540654085a6))).map Grid.toRows)
private def box22604_14_gram20_run32 : Option (Grid 12) := box22604_14_gram20_run32Rows.map Grid.ofRows
private theorem box22604_14_gram20_run32_eq : (box22604_14_gram20_run0.bind (run row22604Orientation.signs 32 0xa283a263a253825363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8329531a46085a6a386a395a095a285a253a8325341953143909540654085a6)) = box22604_14_gram20_run32 := by decide +kernel

private def box22604_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram20_run32.bind (run row22604Orientation.signs 3 0xa283a263a253))).map Grid.toRows)
private def box22604_14_gram20_run64 : Option (Grid 12) := box22604_14_gram20_run64Rows.map Grid.ofRows
private theorem box22604_14_gram20_run64_eq : (box22604_14_gram20_run32.bind (run row22604Orientation.signs 3 0xa283a263a253)) = box22604_14_gram20_run64 := by decide +kernel

private theorem box22604_14_gram20_run : box22604_14_gram19_left.bind (run row22604Orientation.signs 67 0xa283a263a253825363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8329531a46085a6a386a395a095a285a253a8325341953143909540654085a6a386a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130) = box22604_14_gram20_run64 :=
  run_from_eq row22604Orientation.signs 32 35 0xa283a263a253825363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8329531a46085a6a386a395a095a285a253a8325341953143909540654085a6a386a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130 box22604_14_gram20_run0_eq (run_from_eq row22604Orientation.signs 32 3 0xa283a263a253825363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8329531a46085a6a386a395a095a285a253a8325341953143909540654085a6 box22604_14_gram20_run32_eq (box22604_14_gram20_run64_eq))

def box22604_14_gram20 : Tree 12 := .close 67 0xa283a263a253825363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8329531a46085a6a386a395a095a285a253a8325341953143909540654085a6a386a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130
private theorem box22604_14_gram20_checked : box22604_14_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box22604_14_gram20_run (by decide +kernel)

private def box22604_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram19_right.bind (run row22604Orientation.signs 3 0x325121305320))).map Grid.toRows)
private def box22604_14_gram21_run0 : Option (Grid 12) := box22604_14_gram21_run0Rows.map Grid.ofRows
private theorem box22604_14_gram21_run0_eq : (box22604_14_gram19_right.bind (run row22604Orientation.signs 3 0x325121305320)) = box22604_14_gram21_run0 := by decide +kernel

private theorem box22604_14_gram21_run : box22604_14_gram19_right.bind (run row22604Orientation.signs 3 0x325121305320) = box22604_14_gram21_run0 :=
  box22604_14_gram21_run0_eq

def box22604_14_gram21 : Tree 12 := .close 3 0x325121305320
private theorem box22604_14_gram21_checked : box22604_14_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box22604_14_gram21_run (by decide +kernel)

def box22604_14_gram19 : Tree 12 := .split 33 0x7194975354719741734153419531403164904390954071949753a8b2753254719741734153419531403143909540a296719497535471403163904390954092309130 2 3 (35219919487169) box22604_14_gram20 box22604_14_gram21
private theorem box22604_14_gram19_checked : box22604_14_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box22604_14_gram19_run box22604_14_gram19_left_eq box22604_14_gram19_right_eq box22604_14_gram20_checked box22604_14_gram21_checked

private def box22604_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram18_right.bind (run row22604Orientation.signs 32 0x928698a582a595a392a3a893a283a953a2538253a8325341439085a6a38698a5a3956352a8325471954154314031a89043909540654085a6a386a395a095a2757194a8b2a352a05275325471974173415031403143909540a29671949753a3627532435197419541734153415431403164906390439092309130))).map Grid.toRows)
private def box22604_14_gram22_run0 : Option (Grid 12) := box22604_14_gram22_run0Rows.map Grid.ofRows
private theorem box22604_14_gram22_run0_eq : (box22604_14_gram18_right.bind (run row22604Orientation.signs 32 0x928698a582a595a392a3a893a283a953a2538253a8325341439085a6a38698a5a3956352a8325471954154314031a89043909540654085a6a386a395a095a2757194a8b2a352a05275325471974173415031403143909540a29671949753a3627532435197419541734153415431403164906390439092309130)) = box22604_14_gram22_run0 := by decide +kernel

private def box22604_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram22_run0.bind (run row22604Orientation.signs 29 0x928698a582a595a392a3a893a283a953a2538253a8325341439085a6a38698a5a3956352a8325471954154314031a89043909540654085a6a386))).map Grid.toRows)
private def box22604_14_gram22_run32 : Option (Grid 12) := box22604_14_gram22_run32Rows.map Grid.ofRows
private theorem box22604_14_gram22_run32_eq : (box22604_14_gram22_run0.bind (run row22604Orientation.signs 29 0x928698a582a595a392a3a893a283a953a2538253a8325341439085a6a38698a5a3956352a8325471954154314031a89043909540654085a6a386)) = box22604_14_gram22_run32 := by decide +kernel

private theorem box22604_14_gram22_run : box22604_14_gram18_right.bind (run row22604Orientation.signs 61 0x928698a582a595a392a3a893a283a953a2538253a8325341439085a6a38698a5a3956352a8325471954154314031a89043909540654085a6a386a395a095a2757194a8b2a352a05275325471974173415031403143909540a29671949753a3627532435197419541734153415431403164906390439092309130) = box22604_14_gram22_run32 :=
  run_from_eq row22604Orientation.signs 32 29 0x928698a582a595a392a3a893a283a953a2538253a8325341439085a6a38698a5a3956352a8325471954154314031a89043909540654085a6a386a395a095a2757194a8b2a352a05275325471974173415031403143909540a29671949753a3627532435197419541734153415431403164906390439092309130 box22604_14_gram22_run0_eq (box22604_14_gram22_run32_eq)

def box22604_14_gram22 : Tree 12 := .close 61 0x928698a582a595a392a3a893a283a953a2538253a8325341439085a6a38698a5a3956352a8325471954154314031a89043909540654085a6a386a395a095a2757194a8b2a352a05275325471974173415031403143909540a29671949753a3627532435197419541734153415431403164906390439092309130
private theorem box22604_14_gram22_checked : box22604_14_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box22604_14_gram22_run (by decide +kernel)

def box22604_14_gram18 : Tree 12 := .split 45 0x71949753635254715341953140314390954071949753403195404351534195315471719497539540547154314031502143907194975353419531403143905341403143515471a275719497532153658285327532803295312130 0 9 (63927075116249) box22604_14_gram19 box22604_14_gram22
private theorem box22604_14_gram18_checked : box22604_14_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box22604_14_gram18_run box22604_14_gram18_left_eq box22604_14_gram18_right_eq box22604_14_gram19_checked box22604_14_gram22_checked

private def box22604_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram17_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_14_gram23_run0 : Option (Grid 12) := box22604_14_gram23_run0Rows.map Grid.ofRows
private theorem box22604_14_gram23_run0_eq : (box22604_14_gram17_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_14_gram23_run0 := by decide +kernel

private theorem box22604_14_gram23_run : box22604_14_gram17_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_14_gram23_run0 :=
  box22604_14_gram23_run0_eq

def box22604_14_gram23 : Tree 12 := .close 2 0x50212130
private theorem box22604_14_gram23_checked : box22604_14_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box22604_14_gram23_run (by decide +kernel)

def box22604_14_gram17 : Tree 12 := .split 6 0x9541543143919130a0969140 2 3 (41661476715629) box22604_14_gram18 box22604_14_gram23
private theorem box22604_14_gram17_checked : box22604_14_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_14_gram17_run box22604_14_gram17_left_eq box22604_14_gram17_right_eq box22604_14_gram18_checked box22604_14_gram23_checked

def box22604_14_gram1 : Tree 12 := .split 1 0xa475 0 9 (52210837497069) box22604_14_gram2 box22604_14_gram17
private theorem box22604_14_gram1_checked : box22604_14_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_14_gram1_run box22604_14_gram1_left_eq box22604_14_gram1_right_eq box22604_14_gram2_checked box22604_14_gram17_checked

private def box22604_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_14_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_14_gram24_run0 : Option (Grid 12) := box22604_14_gram24_run0Rows.map Grid.ofRows
private theorem box22604_14_gram24_run0_eq : (box22604_14_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_14_gram24_run0 := by decide +kernel

private theorem box22604_14_gram24_run : box22604_14_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_14_gram24_run0 :=
  box22604_14_gram24_run0_eq

def box22604_14_gram24 : Tree 12 := .close 1 0x3120
private theorem box22604_14_gram24_checked : box22604_14_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_14_gram24_run (by decide +kernel)

def box22604_14_gram0 : Tree 12 := .split 10 0x215332102153a8b2738273518531328021303210 2 3 (54544591172548) box22604_14_gram1 box22604_14_gram24
private theorem box22604_14_gram0_checked : box22604_14_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_14_start = true :=
  Tree.checkToFrom_split_eq box22604_14_gram0_run box22604_14_gram0_left_eq box22604_14_gram0_right_eq box22604_14_gram1_checked box22604_14_gram24_checked

def box22604_14 : CoherenceTree 12 := .box box22604_14_gram0

theorem box22604_14_checked : box22604_14.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22604_14_gram0)
    box22604_14_start_eq box22604_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
