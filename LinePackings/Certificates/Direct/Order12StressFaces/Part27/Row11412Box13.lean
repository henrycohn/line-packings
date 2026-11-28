module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11412_13_start : Option (Grid 12) := box11412_13_startRows.map Grid.ofRows
private theorem box11412_13_start_eq : (some (angleStart row11412Pattern row11412Cuts (208590549928640, 208959985835573))) = box11412_13_start := by decide +kernel

private def box11412_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_start.bind (run row11412Orientation.signs 32 0xa3755376a675b2638753b37264526532537676326532603221303276b173b263b372a3b7b3765376763265326130b4a953763276a2756573b263726376534253b372))).map Grid.toRows)
private def box11412_13_gram0_run0 : Option (Grid 12) := box11412_13_gram0_run0Rows.map Grid.ofRows
private theorem box11412_13_gram0_run0_eq : (box11412_13_start.bind (run row11412Orientation.signs 32 0xa3755376a675b2638753b37264526532537676326532603221303276b173b263b372a3b7b3765376763265326130b4a953763276a2756573b263726376534253b372)) = box11412_13_gram0_run0 := by decide +kernel

private def box11412_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram0_run0.bind (run row11412Orientation.signs 1 0xa375))).map Grid.toRows)
private def box11412_13_gram0_run32 : Option (Grid 12) := box11412_13_gram0_run32Rows.map Grid.ofRows
private theorem box11412_13_gram0_run32_eq : (box11412_13_gram0_run0.bind (run row11412Orientation.signs 1 0xa375)) = box11412_13_gram0_run32 := by decide +kernel

private theorem box11412_13_gram0_run : box11412_13_start.bind (run row11412Orientation.signs 33 0xa3755376a675b2638753b37264526532537676326532603221303276b173b263b372a3b7b3765376763265326130b4a953763276a2756573b263726376534253b372) = box11412_13_gram0_run32 :=
  run_from_eq row11412Orientation.signs 32 1 0xa3755376a675b2638753b37264526532537676326532603221303276b173b263b372a3b7b3765376763265326130b4a953763276a2756573b263726376534253b372 box11412_13_gram0_run0_eq (box11412_13_gram0_run32_eq)

private def box11412_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram0_run32 0 0 6 10 (150375840694095) false).map Grid.toRows)
private def box11412_13_gram0_left : Option (Grid 12) := box11412_13_gram0_leftRows.map Grid.ofRows
private theorem box11412_13_gram0_left_eq : splitChild? row11412Orientation.signs box11412_13_gram0_run32 0 0 6 10 (150375840694095) false = box11412_13_gram0_left := by decide +kernel

private def box11412_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram0_run32 0 0 6 10 (150375840694095) true).map Grid.toRows)
private def box11412_13_gram0_right : Option (Grid 12) := box11412_13_gram0_rightRows.map Grid.ofRows
private theorem box11412_13_gram0_right_eq : splitChild? row11412Orientation.signs box11412_13_gram0_run32 0 0 6 10 (150375840694095) true = box11412_13_gram0_right := by decide +kernel

private def box11412_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram0_left.bind (run row11412Orientation.signs 6 0x617263a87083a65385a787a3))).map Grid.toRows)
private def box11412_13_gram1_run0 : Option (Grid 12) := box11412_13_gram1_run0Rows.map Grid.ofRows
private theorem box11412_13_gram1_run0_eq : (box11412_13_gram0_left.bind (run row11412Orientation.signs 6 0x617263a87083a65385a787a3)) = box11412_13_gram1_run0 := by decide +kernel

private theorem box11412_13_gram1_run : box11412_13_gram0_left.bind (run row11412Orientation.signs 6 0x617263a87083a65385a787a3) = box11412_13_gram1_run0 :=
  box11412_13_gram1_run0_eq

private def box11412_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram1_run0 0 0 6 10 (123628459012578) false).map Grid.toRows)
private def box11412_13_gram1_left : Option (Grid 12) := box11412_13_gram1_leftRows.map Grid.ofRows
private theorem box11412_13_gram1_left_eq : splitChild? row11412Orientation.signs box11412_13_gram1_run0 0 0 6 10 (123628459012578) false = box11412_13_gram1_left := by decide +kernel

private def box11412_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram1_run0 0 0 6 10 (123628459012578) true).map Grid.toRows)
private def box11412_13_gram1_right : Option (Grid 12) := box11412_13_gram1_rightRows.map Grid.ofRows
private theorem box11412_13_gram1_right_eq : splitChild? row11412Orientation.signs box11412_13_gram1_run0 0 0 6 10 (123628459012578) true = box11412_13_gram1_right := by decide +kernel

private def box11412_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram1_left.bind (run row11412Orientation.signs 3 0x537676a565a3))).map Grid.toRows)
private def box11412_13_gram2_run0 : Option (Grid 12) := box11412_13_gram2_run0Rows.map Grid.ofRows
private theorem box11412_13_gram2_run0_eq : (box11412_13_gram1_left.bind (run row11412Orientation.signs 3 0x537676a565a3)) = box11412_13_gram2_run0 := by decide +kernel

private theorem box11412_13_gram2_run : box11412_13_gram1_left.bind (run row11412Orientation.signs 3 0x537676a565a3) = box11412_13_gram2_run0 :=
  box11412_13_gram2_run0_eq

def box11412_13_gram2 : Tree 12 := .close 3 0x537676a565a3
private theorem box11412_13_gram2_checked : box11412_13_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_13_gram2_run (by decide +kernel)

private def box11412_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram1_right.bind (run row11412Orientation.signs 10 0x64b9a183518365737263a1638163613296ba63a8))).map Grid.toRows)
private def box11412_13_gram3_run0 : Option (Grid 12) := box11412_13_gram3_run0Rows.map Grid.ofRows
private theorem box11412_13_gram3_run0_eq : (box11412_13_gram1_right.bind (run row11412Orientation.signs 10 0x64b9a183518365737263a1638163613296ba63a8)) = box11412_13_gram3_run0 := by decide +kernel

private theorem box11412_13_gram3_run : box11412_13_gram1_right.bind (run row11412Orientation.signs 10 0x64b9a183518365737263a1638163613296ba63a8) = box11412_13_gram3_run0 :=
  box11412_13_gram3_run0_eq

private def box11412_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram3_run0 0 0 6 7 (46514590136756) false).map Grid.toRows)
private def box11412_13_gram3_left : Option (Grid 12) := box11412_13_gram3_leftRows.map Grid.ofRows
private theorem box11412_13_gram3_left_eq : splitChild? row11412Orientation.signs box11412_13_gram3_run0 0 0 6 7 (46514590136756) false = box11412_13_gram3_left := by decide +kernel

private def box11412_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram3_run0 0 0 6 7 (46514590136756) true).map Grid.toRows)
private def box11412_13_gram3_right : Option (Grid 12) := box11412_13_gram3_rightRows.map Grid.ofRows
private theorem box11412_13_gram3_right_eq : splitChild? row11412Orientation.signs box11412_13_gram3_run0 0 0 6 7 (46514590136756) true = box11412_13_gram3_right := by decide +kernel

private def box11412_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram3_left.bind (run row11412Orientation.signs 32 0x50a4a0645064605440635062603232414231403164a0431064b9427640767465436521b3b4a140a1a0714251b32164a064b95176a1b4b1a451836532b4a1403160a85376b154a083b573a0738073a16343526532b13261327032603242512130b576b376b276327651767463))).map Grid.toRows)
private def box11412_13_gram4_run0 : Option (Grid 12) := box11412_13_gram4_run0Rows.map Grid.ofRows
private theorem box11412_13_gram4_run0_eq : (box11412_13_gram3_left.bind (run row11412Orientation.signs 32 0x50a4a0645064605440635062603232414231403164a0431064b9427640767465436521b3b4a140a1a0714251b32164a064b95176a1b4b1a451836532b4a1403160a85376b154a083b573a0738073a16343526532b13261327032603242512130b576b376b276327651767463)) = box11412_13_gram4_run0 := by decide +kernel

private def box11412_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram4_run0.bind (run row11412Orientation.signs 22 0x50a4a0645064605440635062603232414231403164a0431064b9427640767465436521b3b4a140a1a0714251))).map Grid.toRows)
private def box11412_13_gram4_run32 : Option (Grid 12) := box11412_13_gram4_run32Rows.map Grid.ofRows
private theorem box11412_13_gram4_run32_eq : (box11412_13_gram4_run0.bind (run row11412Orientation.signs 22 0x50a4a0645064605440635062603232414231403164a0431064b9427640767465436521b3b4a140a1a0714251)) = box11412_13_gram4_run32 := by decide +kernel

private theorem box11412_13_gram4_run : box11412_13_gram3_left.bind (run row11412Orientation.signs 54 0x50a4a0645064605440635062603232414231403164a0431064b9427640767465436521b3b4a140a1a0714251b32164a064b95176a1b4b1a451836532b4a1403160a85376b154a083b573a0738073a16343526532b13261327032603242512130b576b376b276327651767463) = box11412_13_gram4_run32 :=
  run_from_eq row11412Orientation.signs 32 22 0x50a4a0645064605440635062603232414231403164a0431064b9427640767465436521b3b4a140a1a0714251b32164a064b95176a1b4b1a451836532b4a1403160a85376b154a083b573a0738073a16343526532b13261327032603242512130b576b376b276327651767463 box11412_13_gram4_run0_eq (box11412_13_gram4_run32_eq)

def box11412_13_gram4 : Tree 12 := .close 54 0x50a4a0645064605440635062603232414231403164a0431064b9427640767465436521b3b4a140a1a0714251b32164a064b95176a1b4b1a451836532b4a1403160a85376b154a083b573a0738073a16343526532b13261327032603242512130b576b376b276327651767463
private theorem box11412_13_gram4_checked : box11412_13_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11412_13_gram4_run (by decide +kernel)

private def box11412_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram3_right.bind (run row11412Orientation.signs 30 0x605464b350836573645380535062635260325032403143214021213043ba42ba21a785a6b3765376b276327672a5a2753275a3654365a26565737263))).map Grid.toRows)
private def box11412_13_gram5_run0 : Option (Grid 12) := box11412_13_gram5_run0Rows.map Grid.ofRows
private theorem box11412_13_gram5_run0_eq : (box11412_13_gram3_right.bind (run row11412Orientation.signs 30 0x605464b350836573645380535062635260325032403143214021213043ba42ba21a785a6b3765376b276327672a5a2753275a3654365a26565737263)) = box11412_13_gram5_run0 := by decide +kernel

private theorem box11412_13_gram5_run : box11412_13_gram3_right.bind (run row11412Orientation.signs 30 0x605464b350836573645380535062635260325032403143214021213043ba42ba21a785a6b3765376b276327672a5a2753275a3654365a26565737263) = box11412_13_gram5_run0 :=
  box11412_13_gram5_run0_eq

def box11412_13_gram5 : Tree 12 := .close 30 0x605464b350836573645380535062635260325032403143214021213043ba42ba21a785a6b3765376b276327672a5a2753275a3654365a26565737263
private theorem box11412_13_gram5_checked : box11412_13_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box11412_13_gram5_run (by decide +kernel)

def box11412_13_gram3 : Tree 12 := .split 10 0x64b9a183518365737263a1638163613296ba63a8 6 7 (46514590136756) box11412_13_gram4 box11412_13_gram5
private theorem box11412_13_gram3_checked : box11412_13_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11412_13_gram3_run box11412_13_gram3_left_eq box11412_13_gram3_right_eq box11412_13_gram4_checked box11412_13_gram5_checked

def box11412_13_gram1 : Tree 12 := .split 6 0x617263a87083a65385a787a3 6 10 (123628459012578) box11412_13_gram2 box11412_13_gram3
private theorem box11412_13_gram1_checked : box11412_13_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_13_gram1_run box11412_13_gram1_left_eq box11412_13_gram1_right_eq box11412_13_gram2_checked box11412_13_gram3_checked

private def box11412_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram0_right.bind (run row11412Orientation.signs 5 0xa27196ba85a787a3a183))).map Grid.toRows)
private def box11412_13_gram6_run0 : Option (Grid 12) := box11412_13_gram6_run0Rows.map Grid.ofRows
private theorem box11412_13_gram6_run0_eq : (box11412_13_gram0_right.bind (run row11412Orientation.signs 5 0xa27196ba85a787a3a183)) = box11412_13_gram6_run0 := by decide +kernel

private theorem box11412_13_gram6_run : box11412_13_gram0_right.bind (run row11412Orientation.signs 5 0xa27196ba85a787a3a183) = box11412_13_gram6_run0 :=
  box11412_13_gram6_run0_eq

private def box11412_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram6_run0 0 0 6 10 (178397538066995) false).map Grid.toRows)
private def box11412_13_gram6_left : Option (Grid 12) := box11412_13_gram6_leftRows.map Grid.ofRows
private theorem box11412_13_gram6_left_eq : splitChild? row11412Orientation.signs box11412_13_gram6_run0 0 0 6 10 (178397538066995) false = box11412_13_gram6_left := by decide +kernel

private def box11412_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram6_run0 0 0 6 10 (178397538066995) true).map Grid.toRows)
private def box11412_13_gram6_right : Option (Grid 12) := box11412_13_gram6_rightRows.map Grid.ofRows
private theorem box11412_13_gram6_right_eq : splitChild? row11412Orientation.signs box11412_13_gram6_run0 0 0 6 10 (178397538066995) true = box11412_13_gram6_right := by decide +kernel

private def box11412_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram6_left.bind (run row11412Orientation.signs 26 0x60a8a06260a8a0737063a06260a8a073706360a8a073807370637032a27160a8a275a18351836573a07372637063817263a882a6))).map Grid.toRows)
private def box11412_13_gram7_run0 : Option (Grid 12) := box11412_13_gram7_run0Rows.map Grid.ofRows
private theorem box11412_13_gram7_run0_eq : (box11412_13_gram6_left.bind (run row11412Orientation.signs 26 0x60a8a06260a8a0737063a06260a8a073706360a8a073807370637032a27160a8a275a18351836573a07372637063817263a882a6)) = box11412_13_gram7_run0 := by decide +kernel

private theorem box11412_13_gram7_run : box11412_13_gram6_left.bind (run row11412Orientation.signs 26 0x60a8a06260a8a0737063a06260a8a073706360a8a073807370637032a27160a8a275a18351836573a07372637063817263a882a6) = box11412_13_gram7_run0 :=
  box11412_13_gram7_run0_eq

private def box11412_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram7_run0 0 0 6 7 (46514590136756) false).map Grid.toRows)
private def box11412_13_gram7_left : Option (Grid 12) := box11412_13_gram7_leftRows.map Grid.ofRows
private theorem box11412_13_gram7_left_eq : splitChild? row11412Orientation.signs box11412_13_gram7_run0 0 0 6 7 (46514590136756) false = box11412_13_gram7_left := by decide +kernel

private def box11412_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_13_gram7_run0 0 0 6 7 (46514590136756) true).map Grid.toRows)
private def box11412_13_gram7_right : Option (Grid 12) := box11412_13_gram7_rightRows.map Grid.ofRows
private theorem box11412_13_gram7_right_eq : splitChild? row11412Orientation.signs box11412_13_gram7_run0 0 0 6 7 (46514590136756) true = box11412_13_gram7_right := by decide +kernel

private def box11412_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram7_left.bind (run row11412Orientation.signs 32 0x20414231403121404320407674654365426364b1b4a140316130431064b960a8407674654365a1b4b1a4a1837463a0626532b13264b1b4a140a14031b321613064b960a85376a375a1b4b1a4a0737063a06243526532b4a160a85376b154b573a0738073a1637063a0626532b13261327032603261302130b4a960a8ba76b576b376b2763276a0737063a062))).map Grid.toRows)
private def box11412_13_gram8_run0 : Option (Grid 12) := box11412_13_gram8_run0Rows.map Grid.ofRows
private theorem box11412_13_gram8_run0_eq : (box11412_13_gram7_left.bind (run row11412Orientation.signs 32 0x20414231403121404320407674654365426364b1b4a140316130431064b960a8407674654365a1b4b1a4a1837463a0626532b13264b1b4a140a14031b321613064b960a85376a375a1b4b1a4a0737063a06243526532b4a160a85376b154b573a0738073a1637063a0626532b13261327032603261302130b4a960a8ba76b576b376b2763276a0737063a062)) = box11412_13_gram8_run0 := by decide +kernel

private def box11412_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram8_run0.bind (run row11412Orientation.signs 32 0x20414231403121404320407674654365426364b1b4a140316130431064b960a8407674654365a1b4b1a4a1837463a0626532b13264b1b4a140a14031b321613064b960a85376a375a1b4b1a4))).map Grid.toRows)
private def box11412_13_gram8_run32 : Option (Grid 12) := box11412_13_gram8_run32Rows.map Grid.ofRows
private theorem box11412_13_gram8_run32_eq : (box11412_13_gram8_run0.bind (run row11412Orientation.signs 32 0x20414231403121404320407674654365426364b1b4a140316130431064b960a8407674654365a1b4b1a4a1837463a0626532b13264b1b4a140a14031b321613064b960a85376a375a1b4b1a4)) = box11412_13_gram8_run32 := by decide +kernel

private def box11412_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram8_run32.bind (run row11412Orientation.signs 6 0x204142314031214043204076))).map Grid.toRows)
private def box11412_13_gram8_run64 : Option (Grid 12) := box11412_13_gram8_run64Rows.map Grid.ofRows
private theorem box11412_13_gram8_run64_eq : (box11412_13_gram8_run32.bind (run row11412Orientation.signs 6 0x204142314031214043204076)) = box11412_13_gram8_run64 := by decide +kernel

private theorem box11412_13_gram8_run : box11412_13_gram7_left.bind (run row11412Orientation.signs 70 0x20414231403121404320407674654365426364b1b4a140316130431064b960a8407674654365a1b4b1a4a1837463a0626532b13264b1b4a140a14031b321613064b960a85376a375a1b4b1a4a0737063a06243526532b4a160a85376b154b573a0738073a1637063a0626532b13261327032603261302130b4a960a8ba76b576b376b2763276a0737063a062) = box11412_13_gram8_run64 :=
  run_from_eq row11412Orientation.signs 32 38 0x20414231403121404320407674654365426364b1b4a140316130431064b960a8407674654365a1b4b1a4a1837463a0626532b13264b1b4a140a14031b321613064b960a85376a375a1b4b1a4a0737063a06243526532b4a160a85376b154b573a0738073a1637063a0626532b13261327032603261302130b4a960a8ba76b576b376b2763276a0737063a062 box11412_13_gram8_run0_eq (run_from_eq row11412Orientation.signs 32 6 0x20414231403121404320407674654365426364b1b4a140316130431064b960a8407674654365a1b4b1a4a1837463a0626532b13264b1b4a140a14031b321613064b960a85376a375a1b4b1a4 box11412_13_gram8_run32_eq (box11412_13_gram8_run64_eq))

def box11412_13_gram8 : Tree 12 := .close 70 0x20414231403121404320407674654365426364b1b4a140316130431064b960a8407674654365a1b4b1a4a1837463a0626532b13264b1b4a140a14031b321613064b960a85376a375a1b4b1a4a0737063a06243526532b4a160a85376b154b573a0738073a1637063a0626532b13261327032603261302130b4a960a8ba76b576b376b2763276a0737063a062
private theorem box11412_13_gram8_checked : box11412_13_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11412_13_gram8_run (by decide +kernel)

private def box11412_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram7_right.bind (run row11412Orientation.signs 21 0x403143214021213043ba42bab4a921a7ba76b376b2763276a17672a5a2754365a2656573726363726130))).map Grid.toRows)
private def box11412_13_gram9_run0 : Option (Grid 12) := box11412_13_gram9_run0Rows.map Grid.ofRows
private theorem box11412_13_gram9_run0_eq : (box11412_13_gram7_right.bind (run row11412Orientation.signs 21 0x403143214021213043ba42bab4a921a7ba76b376b2763276a17672a5a2754365a2656573726363726130)) = box11412_13_gram9_run0 := by decide +kernel

private theorem box11412_13_gram9_run : box11412_13_gram7_right.bind (run row11412Orientation.signs 21 0x403143214021213043ba42bab4a921a7ba76b376b2763276a17672a5a2754365a2656573726363726130) = box11412_13_gram9_run0 :=
  box11412_13_gram9_run0_eq

def box11412_13_gram9 : Tree 12 := .close 21 0x403143214021213043ba42bab4a921a7ba76b376b2763276a17672a5a2754365a2656573726363726130
private theorem box11412_13_gram9_checked : box11412_13_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box11412_13_gram9_run (by decide +kernel)

def box11412_13_gram7 : Tree 12 := .split 26 0x60a8a06260a8a0737063a06260a8a073706360a8a073807370637032a27160a8a275a18351836573a07372637063817263a882a6 6 7 (46514590136756) box11412_13_gram8 box11412_13_gram9
private theorem box11412_13_gram7_checked : box11412_13_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box11412_13_gram7_run box11412_13_gram7_left_eq box11412_13_gram7_right_eq box11412_13_gram8_checked box11412_13_gram9_checked

private def box11412_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_13_gram6_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_13_gram10_run0 : Option (Grid 12) := box11412_13_gram10_run0Rows.map Grid.ofRows
private theorem box11412_13_gram10_run0_eq : (box11412_13_gram6_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_13_gram10_run0 := by decide +kernel

private theorem box11412_13_gram10_run : box11412_13_gram6_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_13_gram10_run0 :=
  box11412_13_gram10_run0_eq

def box11412_13_gram10 : Tree 12 := .close 1 0xa076
private theorem box11412_13_gram10_checked : box11412_13_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box11412_13_gram10_run (by decide +kernel)

def box11412_13_gram6 : Tree 12 := .split 5 0xa27196ba85a787a3a183 6 10 (178397538066995) box11412_13_gram7 box11412_13_gram10
private theorem box11412_13_gram6_checked : box11412_13_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_13_gram6_run box11412_13_gram6_left_eq box11412_13_gram6_right_eq box11412_13_gram7_checked box11412_13_gram10_checked

def box11412_13_gram0 : Tree 12 := .split 33 0xa3755376a675b2638753b37264526532537676326532603221303276b173b263b372a3b7b3765376763265326130b4a953763276a2756573b263726376534253b372 6 10 (150375840694095) box11412_13_gram1 box11412_13_gram6
private theorem box11412_13_gram0_checked : box11412_13_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_13_start = true :=
  Tree.checkToFrom_split_eq box11412_13_gram0_run box11412_13_gram0_left_eq box11412_13_gram0_right_eq box11412_13_gram1_checked box11412_13_gram6_checked

def box11412_13 : CoherenceTree 12 := .box box11412_13_gram0

theorem box11412_13_checked : box11412_13.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11412_13_gram0)
    box11412_13_start_eq box11412_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
