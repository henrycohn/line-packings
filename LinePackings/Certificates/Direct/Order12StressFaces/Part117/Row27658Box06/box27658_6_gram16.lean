module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram8_right.bind (run row27658Orientation.signs 3 0xb3844350a451))).map Grid.toRows)
private def box27658_6_gram16_run0 : Option (Grid 12) := box27658_6_gram16_run0Rows.map Grid.ofRows
private theorem box27658_6_gram16_run0_eq : (box27658_6_gram8_right.bind (run row27658Orientation.signs 3 0xb3844350a451)) = box27658_6_gram16_run0 := by decide +kernel

private theorem box27658_6_gram16_run : box27658_6_gram8_right.bind (run row27658Orientation.signs 3 0xb3844350a451) = box27658_6_gram16_run0 :=
  box27658_6_gram16_run0_eq

private def box27658_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram16_run0 0 0 0 7 (66178721184628) false).map Grid.toRows)
private def box27658_6_gram16_left : Option (Grid 12) := box27658_6_gram16_leftRows.map Grid.ofRows
private theorem box27658_6_gram16_left_eq : splitChild? row27658Orientation.signs box27658_6_gram16_run0 0 0 0 7 (66178721184628) false = box27658_6_gram16_left := by decide +kernel

private def box27658_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram16_run0 0 0 0 7 (66178721184628) true).map Grid.toRows)
private def box27658_6_gram16_right : Option (Grid 12) := box27658_6_gram16_rightRows.map Grid.ofRows
private theorem box27658_6_gram16_right_eq : splitChild? row27658Orientation.signs box27658_6_gram16_run0 0 0 0 7 (66178721184628) true = box27658_6_gram16_right := by decide +kernel

private def box27658_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram16_left.bind (run row27658Orientation.signs 9 0x50735321213032102130b083807332707310))).map Grid.toRows)
private def box27658_6_gram17_run0 : Option (Grid 12) := box27658_6_gram17_run0Rows.map Grid.ofRows
private theorem box27658_6_gram17_run0_eq : (box27658_6_gram16_left.bind (run row27658Orientation.signs 9 0x50735321213032102130b083807332707310)) = box27658_6_gram17_run0 := by decide +kernel

private theorem box27658_6_gram17_run : box27658_6_gram16_left.bind (run row27658Orientation.signs 9 0x50735321213032102130b083807332707310) = box27658_6_gram17_run0 :=
  box27658_6_gram17_run0_eq

private def box27658_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram17_run0 0 0 1 7 (-121163355258975) false).map Grid.toRows)
private def box27658_6_gram17_left : Option (Grid 12) := box27658_6_gram17_leftRows.map Grid.ofRows
private theorem box27658_6_gram17_left_eq : splitChild? row27658Orientation.signs box27658_6_gram17_run0 0 0 1 7 (-121163355258975) false = box27658_6_gram17_left := by decide +kernel

private def box27658_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram17_run0 0 0 1 7 (-121163355258975) true).map Grid.toRows)
private def box27658_6_gram17_right : Option (Grid 12) := box27658_6_gram17_rightRows.map Grid.ofRows
private theorem box27658_6_gram17_right_eq : splitChild? row27658Orientation.signs box27658_6_gram17_run0 0 0 1 7 (-121163355258975) true = box27658_6_gram17_right := by decide +kernel

private def box27658_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram17_left.bind (run row27658Orientation.signs 10 0x9073974042514051854154718271807150717310))).map Grid.toRows)
private def box27658_6_gram18_run0 : Option (Grid 12) := box27658_6_gram18_run0Rows.map Grid.ofRows
private theorem box27658_6_gram18_run0_eq : (box27658_6_gram17_left.bind (run row27658Orientation.signs 10 0x9073974042514051854154718271807150717310)) = box27658_6_gram18_run0 := by decide +kernel

private theorem box27658_6_gram18_run : box27658_6_gram17_left.bind (run row27658Orientation.signs 10 0x9073974042514051854154718271807150717310) = box27658_6_gram18_run0 :=
  box27658_6_gram18_run0_eq

private def box27658_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram18_run0 0 0 0 7 (58492952334853) false).map Grid.toRows)
private def box27658_6_gram18_left : Option (Grid 12) := box27658_6_gram18_leftRows.map Grid.ofRows
private theorem box27658_6_gram18_left_eq : splitChild? row27658Orientation.signs box27658_6_gram18_run0 0 0 0 7 (58492952334853) false = box27658_6_gram18_left := by decide +kernel

private def box27658_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram18_run0 0 0 0 7 (58492952334853) true).map Grid.toRows)
private def box27658_6_gram18_right : Option (Grid 12) := box27658_6_gram18_rightRows.map Grid.ofRows
private theorem box27658_6_gram18_right_eq : splitChild? row27658Orientation.signs box27658_6_gram18_run0 0 0 0 7 (58492952334853) true = box27658_6_gram18_right := by decide +kernel

private def box27658_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram18_left.bind (run row27658Orientation.signs 32 0xa321321021a8a387a287a796a296a785a875a175a8b48193a763a952a352763298708570847092708270a450a350974095408540a8b9a3976397a296a0b4b08490738073763240519870847092709170a950a4509740954073205310321090738073a052527150714071405150213270217097407310))).map Grid.toRows)
private def box27658_6_gram19_run0 : Option (Grid 12) := box27658_6_gram19_run0Rows.map Grid.ofRows
private theorem box27658_6_gram19_run0_eq : (box27658_6_gram18_left.bind (run row27658Orientation.signs 32 0xa321321021a8a387a287a796a296a785a875a175a8b48193a763a952a352763298708570847092708270a450a350974095408540a8b9a3976397a296a0b4b08490738073763240519870847092709170a950a4509740954073205310321090738073a052527150714071405150213270217097407310)) = box27658_6_gram19_run0 := by decide +kernel

private def box27658_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram19_run0.bind (run row27658Orientation.signs 27 0xa321321021a8a387a287a796a296a785a875a175a8b48193a763a952a352763298708570847092708270a450a350974095408540a8b9))).map Grid.toRows)
private def box27658_6_gram19_run32 : Option (Grid 12) := box27658_6_gram19_run32Rows.map Grid.ofRows
private theorem box27658_6_gram19_run32_eq : (box27658_6_gram19_run0.bind (run row27658Orientation.signs 27 0xa321321021a8a387a287a796a296a785a875a175a8b48193a763a952a352763298708570847092708270a450a350974095408540a8b9)) = box27658_6_gram19_run32 := by decide +kernel

private theorem box27658_6_gram19_run : box27658_6_gram18_left.bind (run row27658Orientation.signs 59 0xa321321021a8a387a287a796a296a785a875a175a8b48193a763a952a352763298708570847092708270a450a350974095408540a8b9a3976397a296a0b4b08490738073763240519870847092709170a950a4509740954073205310321090738073a052527150714071405150213270217097407310) = box27658_6_gram19_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0xa321321021a8a387a287a796a296a785a875a175a8b48193a763a952a352763298708570847092708270a450a350974095408540a8b9a3976397a296a0b4b08490738073763240519870847092709170a950a4509740954073205310321090738073a052527150714071405150213270217097407310 box27658_6_gram19_run0_eq (box27658_6_gram19_run32_eq)

def box27658_6_gram19 : Tree 12 := .close 59 0xa321321021a8a387a287a796a296a785a875a175a8b48193a763a952a352763298708570847092708270a450a350974095408540a8b9a3976397a296a0b4b08490738073763240519870847092709170a950a4509740954073205310321090738073a052527150714071405150213270217097407310
private theorem box27658_6_gram19_checked : box27658_6_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram19_run (by decide +kernel)

private def box27658_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram18_right.bind (run row27658Orientation.signs 32 0xa8b4a453a492a952a352a821b490a8b9a3b9a296b3a5b0a59265a0b465a3b593a952a452a352a152a0526532a3b9a296a952a950a4509540a397a296a0529270a950a296b384907353419870437092704270a95097409540b0849073a0525271405150213270217097407310))).map Grid.toRows)
private def box27658_6_gram20_run0 : Option (Grid 12) := box27658_6_gram20_run0Rows.map Grid.ofRows
private theorem box27658_6_gram20_run0_eq : (box27658_6_gram18_right.bind (run row27658Orientation.signs 32 0xa8b4a453a492a952a352a821b490a8b9a3b9a296b3a5b0a59265a0b465a3b593a952a452a352a152a0526532a3b9a296a952a950a4509540a397a296a0529270a950a296b384907353419870437092704270a95097409540b0849073a0525271405150213270217097407310)) = box27658_6_gram20_run0 := by decide +kernel

private def box27658_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram20_run0.bind (run row27658Orientation.signs 22 0xa8b4a453a492a952a352a821b490a8b9a3b9a296b3a5b0a59265a0b465a3b593a952a452a352a152a0526532))).map Grid.toRows)
private def box27658_6_gram20_run32 : Option (Grid 12) := box27658_6_gram20_run32Rows.map Grid.ofRows
private theorem box27658_6_gram20_run32_eq : (box27658_6_gram20_run0.bind (run row27658Orientation.signs 22 0xa8b4a453a492a952a352a821b490a8b9a3b9a296b3a5b0a59265a0b465a3b593a952a452a352a152a0526532)) = box27658_6_gram20_run32 := by decide +kernel

private theorem box27658_6_gram20_run : box27658_6_gram18_right.bind (run row27658Orientation.signs 54 0xa8b4a453a492a952a352a821b490a8b9a3b9a296b3a5b0a59265a0b465a3b593a952a452a352a152a0526532a3b9a296a952a950a4509540a397a296a0529270a950a296b384907353419870437092704270a95097409540b0849073a0525271405150213270217097407310) = box27658_6_gram20_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0xa8b4a453a492a952a352a821b490a8b9a3b9a296b3a5b0a59265a0b465a3b593a952a452a352a152a0526532a3b9a296a952a950a4509540a397a296a0529270a950a296b384907353419870437092704270a95097409540b0849073a0525271405150213270217097407310 box27658_6_gram20_run0_eq (box27658_6_gram20_run32_eq)

def box27658_6_gram20 : Tree 12 := .close 54 0xa8b4a453a492a952a352a821b490a8b9a3b9a296b3a5b0a59265a0b465a3b593a952a452a352a152a0526532a3b9a296a952a950a4509540a397a296a0529270a950a296b384907353419870437092704270a95097409540b0849073a0525271405150213270217097407310
private theorem box27658_6_gram20_checked : box27658_6_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram20_run (by decide +kernel)

def box27658_6_gram18 : Tree 12 := .split 10 0x9073974042514051854154718271807150717310 0 7 (58492952334853) box27658_6_gram19 box27658_6_gram20
private theorem box27658_6_gram18_checked : box27658_6_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram18_run box27658_6_gram18_left_eq box27658_6_gram18_right_eq box27658_6_gram19_checked box27658_6_gram20_checked

private def box27658_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram17_right.bind (run row27658Orientation.signs 31 0xb0a5a0b4a950a4509540b184b593b193905391529540b384b0848073925390534051917043509740954053103210a0525471527150714071502121707310))).map Grid.toRows)
private def box27658_6_gram21_run0 : Option (Grid 12) := box27658_6_gram21_run0Rows.map Grid.ofRows
private theorem box27658_6_gram21_run0_eq : (box27658_6_gram17_right.bind (run row27658Orientation.signs 31 0xb0a5a0b4a950a4509540b184b593b193905391529540b384b0848073925390534051917043509740954053103210a0525471527150714071502121707310)) = box27658_6_gram21_run0 := by decide +kernel

private theorem box27658_6_gram21_run : box27658_6_gram17_right.bind (run row27658Orientation.signs 31 0xb0a5a0b4a950a4509540b184b593b193905391529540b384b0848073925390534051917043509740954053103210a0525471527150714071502121707310) = box27658_6_gram21_run0 :=
  box27658_6_gram21_run0_eq

private def box27658_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram21_run0 0 0 0 7 (58492952334853) false).map Grid.toRows)
private def box27658_6_gram21_left : Option (Grid 12) := box27658_6_gram21_leftRows.map Grid.ofRows
private theorem box27658_6_gram21_left_eq : splitChild? row27658Orientation.signs box27658_6_gram21_run0 0 0 0 7 (58492952334853) false = box27658_6_gram21_left := by decide +kernel

private def box27658_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram21_run0 0 0 0 7 (58492952334853) true).map Grid.toRows)
private def box27658_6_gram21_right : Option (Grid 12) := box27658_6_gram21_rightRows.map Grid.ofRows
private theorem box27658_6_gram21_right_eq : splitChild? row27658Orientation.signs box27658_6_gram21_run0 0 0 0 7 (58492952334853) true = box27658_6_gram21_right := by decide +kernel

private def box27658_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram21_left.bind (run row27658Orientation.signs 27 0xa263a253a362a352a321a350a250a150531052103210a3976397a296a0b4b0849273807376325071502132702170a450735097407310))).map Grid.toRows)
private def box27658_6_gram22_run0 : Option (Grid 12) := box27658_6_gram22_run0Rows.map Grid.ofRows
private theorem box27658_6_gram22_run0_eq : (box27658_6_gram21_left.bind (run row27658Orientation.signs 27 0xa263a253a362a352a321a350a250a150531052103210a3976397a296a0b4b0849273807376325071502132702170a450735097407310)) = box27658_6_gram22_run0 := by decide +kernel

private theorem box27658_6_gram22_run : box27658_6_gram21_left.bind (run row27658Orientation.signs 27 0xa263a253a362a352a321a350a250a150531052103210a3976397a296a0b4b0849273807376325071502132702170a450735097407310) = box27658_6_gram22_run0 :=
  box27658_6_gram22_run0_eq

def box27658_6_gram22 : Tree 12 := .close 27 0xa263a253a362a352a321a350a250a150531052103210a3976397a296a0b4b0849273807376325071502132702170a450735097407310
private theorem box27658_6_gram22_checked : box27658_6_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram22_run (by decide +kernel)

private def box27658_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram21_right.bind (run row27658Orientation.signs 32 0x926565a392539562a3526352653292709540a32065baa3976397a296a0b4b0a4b08490737632b621b29084709270a950a4509740b540954053103210b296b0a5a0b4b0849073807361325271807140515021927032702170a4509740b5407310))).map Grid.toRows)
private def box27658_6_gram23_run0 : Option (Grid 12) := box27658_6_gram23_run0Rows.map Grid.ofRows
private theorem box27658_6_gram23_run0_eq : (box27658_6_gram21_right.bind (run row27658Orientation.signs 32 0x926565a392539562a3526352653292709540a32065baa3976397a296a0b4b0a4b08490737632b621b29084709270a950a4509740b540954053103210b296b0a5a0b4b0849073807361325271807140515021927032702170a4509740b5407310)) = box27658_6_gram23_run0 := by decide +kernel

private def box27658_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram23_run0.bind (run row27658Orientation.signs 16 0x926565a392539562a3526352653292709540a32065baa3976397a296a0b4b0a4))).map Grid.toRows)
private def box27658_6_gram23_run32 : Option (Grid 12) := box27658_6_gram23_run32Rows.map Grid.ofRows
private theorem box27658_6_gram23_run32_eq : (box27658_6_gram23_run0.bind (run row27658Orientation.signs 16 0x926565a392539562a3526352653292709540a32065baa3976397a296a0b4b0a4)) = box27658_6_gram23_run32 := by decide +kernel

private theorem box27658_6_gram23_run : box27658_6_gram21_right.bind (run row27658Orientation.signs 48 0x926565a392539562a3526352653292709540a32065baa3976397a296a0b4b0a4b08490737632b621b29084709270a950a4509740b540954053103210b296b0a5a0b4b0849073807361325271807140515021927032702170a4509740b5407310) = box27658_6_gram23_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x926565a392539562a3526352653292709540a32065baa3976397a296a0b4b0a4b08490737632b621b29084709270a950a4509740b540954053103210b296b0a5a0b4b0849073807361325271807140515021927032702170a4509740b5407310 box27658_6_gram23_run0_eq (box27658_6_gram23_run32_eq)

def box27658_6_gram23 : Tree 12 := .close 48 0x926565a392539562a3526352653292709540a32065baa3976397a296a0b4b0a4b08490737632b621b29084709270a950a4509740b540954053103210b296b0a5a0b4b0849073807361325271807140515021927032702170a4509740b5407310
private theorem box27658_6_gram23_checked : box27658_6_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram23_run (by decide +kernel)

def box27658_6_gram21 : Tree 12 := .split 31 0xb0a5a0b4a950a4509540b184b593b193905391529540b384b0848073925390534051917043509740954053103210a0525471527150714071502121707310 0 7 (58492952334853) box27658_6_gram22 box27658_6_gram23
private theorem box27658_6_gram21_checked : box27658_6_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram21_run box27658_6_gram21_left_eq box27658_6_gram21_right_eq box27658_6_gram22_checked box27658_6_gram23_checked

def box27658_6_gram17 : Tree 12 := .split 9 0x50735321213032102130b083807332707310 1 7 (-121163355258975) box27658_6_gram18 box27658_6_gram21
private theorem box27658_6_gram17_checked : box27658_6_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram17_run box27658_6_gram17_left_eq box27658_6_gram17_right_eq box27658_6_gram18_checked box27658_6_gram21_checked

private def box27658_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram16_right.bind (run row27658Orientation.signs 2 0xb0838071))).map Grid.toRows)
private def box27658_6_gram24_run0 : Option (Grid 12) := box27658_6_gram24_run0Rows.map Grid.ofRows
private theorem box27658_6_gram24_run0_eq : (box27658_6_gram16_right.bind (run row27658Orientation.signs 2 0xb0838071)) = box27658_6_gram24_run0 := by decide +kernel

private theorem box27658_6_gram24_run : box27658_6_gram16_right.bind (run row27658Orientation.signs 2 0xb0838071) = box27658_6_gram24_run0 :=
  box27658_6_gram24_run0_eq

private def box27658_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram24_run0 0 0 1 7 (-121163355258975) false).map Grid.toRows)
private def box27658_6_gram24_left : Option (Grid 12) := box27658_6_gram24_leftRows.map Grid.ofRows
private theorem box27658_6_gram24_left_eq : splitChild? row27658Orientation.signs box27658_6_gram24_run0 0 0 1 7 (-121163355258975) false = box27658_6_gram24_left := by decide +kernel

private def box27658_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram24_run0 0 0 1 7 (-121163355258975) true).map Grid.toRows)
private def box27658_6_gram24_right : Option (Grid 12) := box27658_6_gram24_rightRows.map Grid.ofRows
private theorem box27658_6_gram24_right_eq : splitChild? row27658Orientation.signs box27658_6_gram24_run0 0 0 1 7 (-121163355258975) true = box27658_6_gram24_right := by decide +kernel

private def box27658_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram24_left.bind (run row27658Orientation.signs 29 0xb384b084907340319740431040314310b184b193907340514031974021306120a175b38491749173607376325471437182718071507132707310))).map Grid.toRows)
private def box27658_6_gram25_run0 : Option (Grid 12) := box27658_6_gram25_run0Rows.map Grid.ofRows
private theorem box27658_6_gram25_run0_eq : (box27658_6_gram24_left.bind (run row27658Orientation.signs 29 0xb384b084907340319740431040314310b184b193907340514031974021306120a175b38491749173607376325471437182718071507132707310)) = box27658_6_gram25_run0 := by decide +kernel

private theorem box27658_6_gram25_run : box27658_6_gram24_left.bind (run row27658Orientation.signs 29 0xb384b084907340319740431040314310b184b193907340514031974021306120a175b38491749173607376325471437182718071507132707310) = box27658_6_gram25_run0 :=
  box27658_6_gram25_run0_eq

private def box27658_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram25_run0 0 0 0 7 (73864490034403) false).map Grid.toRows)
private def box27658_6_gram25_left : Option (Grid 12) := box27658_6_gram25_leftRows.map Grid.ofRows
private theorem box27658_6_gram25_left_eq : splitChild? row27658Orientation.signs box27658_6_gram25_run0 0 0 0 7 (73864490034403) false = box27658_6_gram25_left := by decide +kernel

private def box27658_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram25_run0 0 0 0 7 (73864490034403) true).map Grid.toRows)
private def box27658_6_gram25_right : Option (Grid 12) := box27658_6_gram25_rightRows.map Grid.ofRows
private theorem box27658_6_gram25_right_eq : splitChild? row27658Orientation.signs box27658_6_gram25_run0 0 0 0 7 (73864490034403) true = box27658_6_gram25_right := by decide +kernel

private def box27658_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram25_left.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b96397a296a175b193a763a952b352a352b1527632a261a32192709170a95097409540a3b96397b2a5a1759174b5939073a052763261326397a796a29676329270a950974095406397527390735073a0527632b281a35153414031b29092702170974021306397b38461739073507376324371534140314370327097407310))).map Grid.toRows)
private def box27658_6_gram26_run0 : Option (Grid 12) := box27658_6_gram26_run0Rows.map Grid.ofRows
private theorem box27658_6_gram26_run0_eq : (box27658_6_gram25_left.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b96397a296a175b193a763a952b352a352b1527632a261a32192709170a95097409540a3b96397b2a5a1759174b5939073a052763261326397a796a29676329270a950974095406397527390735073a0527632b281a35153414031b29092702170974021306397b38461739073507376324371534140314370327097407310)) = box27658_6_gram26_run0 := by decide +kernel

private def box27658_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram26_run0.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b96397a296a175b193a763a952b352a352b1527632a261a32192709170a95097409540a3b96397b2a5a1759174b5939073a052763261326397a796a2967632))).map Grid.toRows)
private def box27658_6_gram26_run32 : Option (Grid 12) := box27658_6_gram26_run32Rows.map Grid.ofRows
private theorem box27658_6_gram26_run32_eq : (box27658_6_gram26_run0.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b96397a296a175b193a763a952b352a352b1527632a261a32192709170a95097409540a3b96397b2a5a1759174b5939073a052763261326397a796a2967632)) = box27658_6_gram26_run32 := by decide +kernel

private def box27658_6_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram26_run32.bind (run row27658Orientation.signs 8 0xb2a3a263b253b5a2b3a2a352b2a1b281))).map Grid.toRows)
private def box27658_6_gram26_run64 : Option (Grid 12) := box27658_6_gram26_run64Rows.map Grid.ofRows
private theorem box27658_6_gram26_run64_eq : (box27658_6_gram26_run32.bind (run row27658Orientation.signs 8 0xb2a3a263b253b5a2b3a2a352b2a1b281)) = box27658_6_gram26_run64 := by decide +kernel

private theorem box27658_6_gram26_run : box27658_6_gram25_left.bind (run row27658Orientation.signs 72 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b96397a296a175b193a763a952b352a352b1527632a261a32192709170a95097409540a3b96397b2a5a1759174b5939073a052763261326397a796a29676329270a950974095406397527390735073a0527632b281a35153414031b29092702170974021306397b38461739073507376324371534140314370327097407310) = box27658_6_gram26_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b96397a296a175b193a763a952b352a352b1527632a261a32192709170a95097409540a3b96397b2a5a1759174b5939073a052763261326397a796a29676329270a950974095406397527390735073a0527632b281a35153414031b29092702170974021306397b38461739073507376324371534140314370327097407310 box27658_6_gram26_run0_eq (run_from_eq row27658Orientation.signs 32 8 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b96397a296a175b193a763a952b352a352b1527632a261a32192709170a95097409540a3b96397b2a5a1759174b5939073a052763261326397a796a2967632 box27658_6_gram26_run32_eq (box27658_6_gram26_run64_eq))

def box27658_6_gram26 : Tree 12 := .close 72 0xb2a3a263b253b5a2b3a2a352b2a1b281a3b96397a296a175b193a763a952b352a352b1527632a261a32192709170a95097409540a3b96397b2a5a1759174b5939073a052763261326397a796a29676329270a950974095406397527390735073a0527632b281a35153414031b29092702170974021306397b38461739073507376324371534140314370327097407310
private theorem box27658_6_gram26_checked : box27658_6_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram26_run (by decide +kernel)

private def box27658_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram25_right.bind (run row27658Orientation.signs 32 0xb287b7a5b2a5b59395735273a763a263b352a3527632b281a2615341b790974095402130a3b96397a9b6b296b6a5a165b384b084b5939573657392738273527361739073807376326532613243715071a351534150414031b29043709270327097407310))).map Grid.toRows)
private def box27658_6_gram27_run0 : Option (Grid 12) := box27658_6_gram27_run0Rows.map Grid.ofRows
private theorem box27658_6_gram27_run0_eq : (box27658_6_gram25_right.bind (run row27658Orientation.signs 32 0xb287b7a5b2a5b59395735273a763a263b352a3527632b281a2615341b790974095402130a3b96397a9b6b296b6a5a165b384b084b5939573657392738273527361739073807376326532613243715071a351534150414031b29043709270327097407310)) = box27658_6_gram27_run0 := by decide +kernel

private def box27658_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram27_run0.bind (run row27658Orientation.signs 18 0xb287b7a5b2a5b59395735273a763a263b352a3527632b281a2615341b790974095402130))).map Grid.toRows)
private def box27658_6_gram27_run32 : Option (Grid 12) := box27658_6_gram27_run32Rows.map Grid.ofRows
private theorem box27658_6_gram27_run32_eq : (box27658_6_gram27_run0.bind (run row27658Orientation.signs 18 0xb287b7a5b2a5b59395735273a763a263b352a3527632b281a2615341b790974095402130)) = box27658_6_gram27_run32 := by decide +kernel

private theorem box27658_6_gram27_run : box27658_6_gram25_right.bind (run row27658Orientation.signs 50 0xb287b7a5b2a5b59395735273a763a263b352a3527632b281a2615341b790974095402130a3b96397a9b6b296b6a5a165b384b084b5939573657392738273527361739073807376326532613243715071a351534150414031b29043709270327097407310) = box27658_6_gram27_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0xb287b7a5b2a5b59395735273a763a263b352a3527632b281a2615341b790974095402130a3b96397a9b6b296b6a5a165b384b084b5939573657392738273527361739073807376326532613243715071a351534150414031b29043709270327097407310 box27658_6_gram27_run0_eq (box27658_6_gram27_run32_eq)

def box27658_6_gram27 : Tree 12 := .close 50 0xb287b7a5b2a5b59395735273a763a263b352a3527632b281a2615341b790974095402130a3b96397a9b6b296b6a5a165b384b084b5939573657392738273527361739073807376326532613243715071a351534150414031b29043709270327097407310
private theorem box27658_6_gram27_checked : box27658_6_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram27_run (by decide +kernel)

def box27658_6_gram25 : Tree 12 := .split 29 0xb384b084907340319740431040314310b184b193907340514031974021306120a175b38491749173607376325471437182718071507132707310 0 7 (73864490034403) box27658_6_gram26 box27658_6_gram27
private theorem box27658_6_gram25_checked : box27658_6_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram25_run box27658_6_gram25_left_eq box27658_6_gram25_right_eq box27658_6_gram26_checked box27658_6_gram27_checked

private def box27658_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram24_right.bind (run row27658Orientation.signs 3 0x504154714071))).map Grid.toRows)
private def box27658_6_gram28_run0 : Option (Grid 12) := box27658_6_gram28_run0Rows.map Grid.ofRows
private theorem box27658_6_gram28_run0_eq : (box27658_6_gram24_right.bind (run row27658Orientation.signs 3 0x504154714071)) = box27658_6_gram28_run0 := by decide +kernel

private theorem box27658_6_gram28_run : box27658_6_gram24_right.bind (run row27658Orientation.signs 3 0x504154714071) = box27658_6_gram28_run0 :=
  box27658_6_gram28_run0_eq

private def box27658_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram28_run0 0 0 0 7 (73864490034403) false).map Grid.toRows)
private def box27658_6_gram28_left : Option (Grid 12) := box27658_6_gram28_leftRows.map Grid.ofRows
private theorem box27658_6_gram28_left_eq : splitChild? row27658Orientation.signs box27658_6_gram28_run0 0 0 0 7 (73864490034403) false = box27658_6_gram28_left := by decide +kernel

private def box27658_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram28_run0 0 0 0 7 (73864490034403) true).map Grid.toRows)
private def box27658_6_gram28_right : Option (Grid 12) := box27658_6_gram28_rightRows.map Grid.ofRows
private theorem box27658_6_gram28_right_eq : splitChild? row27658Orientation.signs box27658_6_gram28_run0 0 0 0 7 (73864490034403) true = box27658_6_gram28_right := by decide +kernel

private def box27658_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram28_left.bind (run row27658Orientation.signs 32 0xa451a296a1529270a950a29690739270a95097409540b3849073b290437092709740b084b19390739152a052527140512170954021308073507140719270327097407310))).map Grid.toRows)
private def box27658_6_gram29_run0 : Option (Grid 12) := box27658_6_gram29_run0Rows.map Grid.ofRows
private theorem box27658_6_gram29_run0_eq : (box27658_6_gram28_left.bind (run row27658Orientation.signs 32 0xa451a296a1529270a950a29690739270a95097409540b3849073b290437092709740b084b19390739152a052527140512170954021308073507140719270327097407310)) = box27658_6_gram29_run0 := by decide +kernel

private def box27658_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram29_run0.bind (run row27658Orientation.signs 2 0xa451a296))).map Grid.toRows)
private def box27658_6_gram29_run32 : Option (Grid 12) := box27658_6_gram29_run32Rows.map Grid.ofRows
private theorem box27658_6_gram29_run32_eq : (box27658_6_gram29_run0.bind (run row27658Orientation.signs 2 0xa451a296)) = box27658_6_gram29_run32 := by decide +kernel

private theorem box27658_6_gram29_run : box27658_6_gram28_left.bind (run row27658Orientation.signs 34 0xa451a296a1529270a950a29690739270a95097409540b3849073b290437092709740b084b19390739152a052527140512170954021308073507140719270327097407310) = box27658_6_gram29_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0xa451a296a1529270a950a29690739270a95097409540b3849073b290437092709740b084b19390739152a052527140512170954021308073507140719270327097407310 box27658_6_gram29_run0_eq (box27658_6_gram29_run32_eq)

private def box27658_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram29_run32 0 0 1 7 (-117191188272743) false).map Grid.toRows)
private def box27658_6_gram29_left : Option (Grid 12) := box27658_6_gram29_leftRows.map Grid.ofRows
private theorem box27658_6_gram29_left_eq : splitChild? row27658Orientation.signs box27658_6_gram29_run32 0 0 1 7 (-117191188272743) false = box27658_6_gram29_left := by decide +kernel

private def box27658_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram29_run32 0 0 1 7 (-117191188272743) true).map Grid.toRows)
private def box27658_6_gram29_right : Option (Grid 12) := box27658_6_gram29_rightRows.map Grid.ofRows
private theorem box27658_6_gram29_right_eq : splitChild? row27658Orientation.signs box27658_6_gram29_run32 0 0 1 7 (-117191188272743) true = box27658_6_gram29_right := by decide +kernel

private def box27658_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram29_left.bind (run row27658Orientation.signs 32 0x926565a3a3526532927097409540a3b96397a296a952b3527632a261405153419270a95097409540b2a5b5939073a1526132b2815471437182715271507153414370327021707310))).map Grid.toRows)
private def box27658_6_gram30_run0 : Option (Grid 12) := box27658_6_gram30_run0Rows.map Grid.ofRows
private theorem box27658_6_gram30_run0_eq : (box27658_6_gram29_left.bind (run row27658Orientation.signs 32 0x926565a3a3526532927097409540a3b96397a296a952b3527632a261405153419270a95097409540b2a5b5939073a1526132b2815471437182715271507153414370327021707310)) = box27658_6_gram30_run0 := by decide +kernel

private def box27658_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram30_run0.bind (run row27658Orientation.signs 4 0x926565a3a3526532))).map Grid.toRows)
private def box27658_6_gram30_run32 : Option (Grid 12) := box27658_6_gram30_run32Rows.map Grid.ofRows
private theorem box27658_6_gram30_run32_eq : (box27658_6_gram30_run0.bind (run row27658Orientation.signs 4 0x926565a3a3526532)) = box27658_6_gram30_run32 := by decide +kernel

private theorem box27658_6_gram30_run : box27658_6_gram29_left.bind (run row27658Orientation.signs 36 0x926565a3a3526532927097409540a3b96397a296a952b3527632a261405153419270a95097409540b2a5b5939073a1526132b2815471437182715271507153414370327021707310) = box27658_6_gram30_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x926565a3a3526532927097409540a3b96397a296a952b3527632a261405153419270a95097409540b2a5b5939073a1526132b2815471437182715271507153414370327021707310 box27658_6_gram30_run0_eq (box27658_6_gram30_run32_eq)

def box27658_6_gram30 : Tree 12 := .close 36 0x926565a3a3526532927097409540a3b96397a296a952b3527632a261405153419270a95097409540b2a5b5939073a1526132b2815471437182715271507153414370327021707310
private theorem box27658_6_gram30_checked : box27658_6_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram30_run (by decide +kernel)

private def box27658_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram29_right.bind (run row27658Orientation.signs 32 0x21b8b1a7a796b7a5b2a5a975a1758193a763a263a753a352b1527632b281a2615341987082709170a350b7409740b54095408130a3106397b2a5a0b4b084b5938073a152a05276326132847154715271507140715341327021707310))).map Grid.toRows)
private def box27658_6_gram31_run0 : Option (Grid 12) := box27658_6_gram31_run0Rows.map Grid.ofRows
private theorem box27658_6_gram31_run0_eq : (box27658_6_gram29_right.bind (run row27658Orientation.signs 32 0x21b8b1a7a796b7a5b2a5a975a1758193a763a263a753a352b1527632b281a2615341987082709170a350b7409740b54095408130a3106397b2a5a0b4b084b5938073a152a05276326132847154715271507140715341327021707310)) = box27658_6_gram31_run0 := by decide +kernel

private def box27658_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram31_run0.bind (run row27658Orientation.signs 14 0x21b8b1a7a796b7a5b2a5a975a1758193a763a263a753a352b1527632))).map Grid.toRows)
private def box27658_6_gram31_run32 : Option (Grid 12) := box27658_6_gram31_run32Rows.map Grid.ofRows
private theorem box27658_6_gram31_run32_eq : (box27658_6_gram31_run0.bind (run row27658Orientation.signs 14 0x21b8b1a7a796b7a5b2a5a975a1758193a763a263a753a352b1527632)) = box27658_6_gram31_run32 := by decide +kernel

private theorem box27658_6_gram31_run : box27658_6_gram29_right.bind (run row27658Orientation.signs 46 0x21b8b1a7a796b7a5b2a5a975a1758193a763a263a753a352b1527632b281a2615341987082709170a350b7409740b54095408130a3106397b2a5a0b4b084b5938073a152a05276326132847154715271507140715341327021707310) = box27658_6_gram31_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x21b8b1a7a796b7a5b2a5a975a1758193a763a263a753a352b1527632b281a2615341987082709170a350b7409740b54095408130a3106397b2a5a0b4b084b5938073a152a05276326132847154715271507140715341327021707310 box27658_6_gram31_run0_eq (box27658_6_gram31_run32_eq)

def box27658_6_gram31 : Tree 12 := .close 46 0x21b8b1a7a796b7a5b2a5a975a1758193a763a263a753a352b1527632b281a2615341987082709170a350b7409740b54095408130a3106397b2a5a0b4b084b5938073a152a05276326132847154715271507140715341327021707310
private theorem box27658_6_gram31_checked : box27658_6_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram31_run (by decide +kernel)

def box27658_6_gram29 : Tree 12 := .split 34 0xa451a296a1529270a950a29690739270a95097409540b3849073b290437092709740b084b19390739152a052527140512170954021308073507140719270327097407310 1 7 (-117191188272743) box27658_6_gram30 box27658_6_gram31
private theorem box27658_6_gram29_checked : box27658_6_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram29_run box27658_6_gram29_left_eq box27658_6_gram29_right_eq box27658_6_gram30_checked box27658_6_gram31_checked

private def box27658_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram28_right.bind (run row27658Orientation.signs 29 0x954065bab5939073b290927097409540b184b084b19350714051534140312130b384917390738073507343718071507153414370327097407310))).map Grid.toRows)
private def box27658_6_gram32_run0 : Option (Grid 12) := box27658_6_gram32_run0Rows.map Grid.ofRows
private theorem box27658_6_gram32_run0_eq : (box27658_6_gram28_right.bind (run row27658Orientation.signs 29 0x954065bab5939073b290927097409540b184b084b19350714051534140312130b384917390738073507343718071507153414370327097407310)) = box27658_6_gram32_run0 := by decide +kernel

private theorem box27658_6_gram32_run : box27658_6_gram28_right.bind (run row27658Orientation.signs 29 0x954065bab5939073b290927097409540b184b084b19350714051534140312130b384917390738073507343718071507153414370327097407310) = box27658_6_gram32_run0 :=
  box27658_6_gram32_run0_eq

private def box27658_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram32_run0 0 0 1 7 (-117191188272743) false).map Grid.toRows)
private def box27658_6_gram32_left : Option (Grid 12) := box27658_6_gram32_leftRows.map Grid.ofRows
private theorem box27658_6_gram32_left_eq : splitChild? row27658Orientation.signs box27658_6_gram32_run0 0 0 1 7 (-117191188272743) false = box27658_6_gram32_left := by decide +kernel

private def box27658_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram32_run0 0 0 1 7 (-117191188272743) true).map Grid.toRows)
private def box27658_6_gram32_right : Option (Grid 12) := box27658_6_gram32_rightRows.map Grid.ofRows
private theorem box27658_6_gram32_right_eq : splitChild? row27658Orientation.signs box27658_6_gram32_run0 0 0 1 7 (-117191188272743) true = box27658_6_gram32_right := by decide +kernel

private def box27658_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram32_left.bind (run row27658Orientation.signs 32 0x716565a3a35276326132a321a3b96397a9b6a296b6a5a165b593657376326132a351534192702170a95097409540213065ba6397b384b593527361739073a05276325471437150715341437032707310))).map Grid.toRows)
private def box27658_6_gram33_run0 : Option (Grid 12) := box27658_6_gram33_run0Rows.map Grid.ofRows
private theorem box27658_6_gram33_run0_eq : (box27658_6_gram32_left.bind (run row27658Orientation.signs 32 0x716565a3a35276326132a321a3b96397a9b6a296b6a5a165b593657376326132a351534192702170a95097409540213065ba6397b384b593527361739073a05276325471437150715341437032707310)) = box27658_6_gram33_run0 := by decide +kernel

private def box27658_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram33_run0.bind (run row27658Orientation.signs 8 0x716565a3a35276326132a321a3b96397))).map Grid.toRows)
private def box27658_6_gram33_run32 : Option (Grid 12) := box27658_6_gram33_run32Rows.map Grid.ofRows
private theorem box27658_6_gram33_run32_eq : (box27658_6_gram33_run0.bind (run row27658Orientation.signs 8 0x716565a3a35276326132a321a3b96397)) = box27658_6_gram33_run32 := by decide +kernel

private theorem box27658_6_gram33_run : box27658_6_gram32_left.bind (run row27658Orientation.signs 40 0x716565a3a35276326132a321a3b96397a9b6a296b6a5a165b593657376326132a351534192702170a95097409540213065ba6397b384b593527361739073a05276325471437150715341437032707310) = box27658_6_gram33_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x716565a3a35276326132a321a3b96397a9b6a296b6a5a165b593657376326132a351534192702170a95097409540213065ba6397b384b593527361739073a05276325471437150715341437032707310 box27658_6_gram33_run0_eq (box27658_6_gram33_run32_eq)

def box27658_6_gram33 : Tree 12 := .close 40 0x716565a3a35276326132a321a3b96397a9b6a296b6a5a165b593657376326132a351534192702170a95097409540213065ba6397b384b593527361739073a05276325471437150715341437032707310
private theorem box27658_6_gram33_checked : box27658_6_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram33_run (by decide +kernel)

private def box27658_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram32_right.bind (run row27658Orientation.signs 32 0x52baa296b2a5b5939253a952b352927097409540b296a296b6a5b59392539053653240515341b6219270a95097409540b296b6a5b384b1846173a05276326532b2818471547143718271527150714071327021707310))).map Grid.toRows)
private def box27658_6_gram34_run0 : Option (Grid 12) := box27658_6_gram34_run0Rows.map Grid.ofRows
private theorem box27658_6_gram34_run0_eq : (box27658_6_gram32_right.bind (run row27658Orientation.signs 32 0x52baa296b2a5b5939253a952b352927097409540b296a296b6a5b59392539053653240515341b6219270a95097409540b296b6a5b384b1846173a05276326532b2818471547143718271527150714071327021707310)) = box27658_6_gram34_run0 := by decide +kernel

private def box27658_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram34_run0.bind (run row27658Orientation.signs 11 0x52baa296b2a5b5939253a952b352927097409540b296))).map Grid.toRows)
private def box27658_6_gram34_run32 : Option (Grid 12) := box27658_6_gram34_run32Rows.map Grid.ofRows
private theorem box27658_6_gram34_run32_eq : (box27658_6_gram34_run0.bind (run row27658Orientation.signs 11 0x52baa296b2a5b5939253a952b352927097409540b296)) = box27658_6_gram34_run32 := by decide +kernel

private theorem box27658_6_gram34_run : box27658_6_gram32_right.bind (run row27658Orientation.signs 43 0x52baa296b2a5b5939253a952b352927097409540b296a296b6a5b59392539053653240515341b6219270a95097409540b296b6a5b384b1846173a05276326532b2818471547143718271527150714071327021707310) = box27658_6_gram34_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x52baa296b2a5b5939253a952b352927097409540b296a296b6a5b59392539053653240515341b6219270a95097409540b296b6a5b384b1846173a05276326532b2818471547143718271527150714071327021707310 box27658_6_gram34_run0_eq (box27658_6_gram34_run32_eq)

def box27658_6_gram34 : Tree 12 := .close 43 0x52baa296b2a5b5939253a952b352927097409540b296a296b6a5b59392539053653240515341b6219270a95097409540b296b6a5b384b1846173a05276326532b2818471547143718271527150714071327021707310
private theorem box27658_6_gram34_checked : box27658_6_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram34_run (by decide +kernel)

def box27658_6_gram32 : Tree 12 := .split 29 0x954065bab5939073b290927097409540b184b084b19350714051534140312130b384917390738073507343718071507153414370327097407310 1 7 (-117191188272743) box27658_6_gram33 box27658_6_gram34
private theorem box27658_6_gram32_checked : box27658_6_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram32_run box27658_6_gram32_left_eq box27658_6_gram32_right_eq box27658_6_gram33_checked box27658_6_gram34_checked

def box27658_6_gram28 : Tree 12 := .split 3 0x504154714071 0 7 (73864490034403) box27658_6_gram29 box27658_6_gram32
private theorem box27658_6_gram28_checked : box27658_6_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram28_run box27658_6_gram28_left_eq box27658_6_gram28_right_eq box27658_6_gram29_checked box27658_6_gram32_checked

def box27658_6_gram24 : Tree 12 := .split 2 0xb0838071 1 7 (-121163355258975) box27658_6_gram25 box27658_6_gram28
private theorem box27658_6_gram24_checked : box27658_6_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram24_run box27658_6_gram24_left_eq box27658_6_gram24_right_eq box27658_6_gram25_checked box27658_6_gram28_checked

def box27658_6_gram16 : Tree 12 := .split 3 0xb3844350a451 0 7 (66178721184628) box27658_6_gram17 box27658_6_gram24
theorem box27658_6_gram16_checked : box27658_6_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram16_run box27658_6_gram16_left_eq box27658_6_gram16_right_eq box27658_6_gram17_checked box27658_6_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
