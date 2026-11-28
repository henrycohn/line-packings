module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
private def box18909_0_gram2_run0 : Option (Grid 12) := box18909_0_gram2_run0Rows.map Grid.ofRows
private theorem box18909_0_gram2_run0_eq : (box18909_0_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_0_gram2_run0 := by decide +kernel

private theorem box18909_0_gram2_run : box18909_0_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_0_gram2_run0 :=
  box18909_0_gram2_run0_eq

private def box18909_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram2_run0 0 0 5 9 (-752975120449) false).map Grid.toRows)
private def box18909_0_gram2_left : Option (Grid 12) := box18909_0_gram2_leftRows.map Grid.ofRows
private theorem box18909_0_gram2_left_eq : splitChild? row18909Orientation.signs box18909_0_gram2_run0 0 0 5 9 (-752975120449) false = box18909_0_gram2_left := by decide +kernel

private def box18909_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram2_run0 0 0 5 9 (-752975120449) true).map Grid.toRows)
private def box18909_0_gram2_right : Option (Grid 12) := box18909_0_gram2_rightRows.map Grid.ofRows
private theorem box18909_0_gram2_right_eq : splitChild? row18909Orientation.signs box18909_0_gram2_run0 0 0 5 9 (-752975120449) true = box18909_0_gram2_right := by decide +kernel

private def box18909_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram2_left.bind (run row18909Orientation.signs 16 0x6092619492532153539190512130321091532153213032102153539191539351))).map Grid.toRows)
private def box18909_0_gram3_run0 : Option (Grid 12) := box18909_0_gram3_run0Rows.map Grid.ofRows
private theorem box18909_0_gram3_run0_eq : (box18909_0_gram2_left.bind (run row18909Orientation.signs 16 0x6092619492532153539190512130321091532153213032102153539191539351)) = box18909_0_gram3_run0 := by decide +kernel

private theorem box18909_0_gram3_run : box18909_0_gram2_left.bind (run row18909Orientation.signs 16 0x6092619492532153539190512130321091532153213032102153539191539351) = box18909_0_gram3_run0 :=
  box18909_0_gram3_run0_eq

private def box18909_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram3_run0 0 0 5 9 (-24524015211799) false).map Grid.toRows)
private def box18909_0_gram3_left : Option (Grid 12) := box18909_0_gram3_leftRows.map Grid.ofRows
private theorem box18909_0_gram3_left_eq : splitChild? row18909Orientation.signs box18909_0_gram3_run0 0 0 5 9 (-24524015211799) false = box18909_0_gram3_left := by decide +kernel

private def box18909_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram3_run0 0 0 5 9 (-24524015211799) true).map Grid.toRows)
private def box18909_0_gram3_right : Option (Grid 12) := box18909_0_gram3_rightRows.map Grid.ofRows
private theorem box18909_0_gram3_right_eq : splitChild? row18909Orientation.signs box18909_0_gram3_run0 0 0 5 9 (-24524015211799) true = box18909_0_gram3_right := by decide +kernel

private def box18909_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram3_left.bind (run row18909Orientation.signs 14 0x52315321213053203210329621959253915321535391935163203210))).map Grid.toRows)
private def box18909_0_gram4_run0 : Option (Grid 12) := box18909_0_gram4_run0Rows.map Grid.ofRows
private theorem box18909_0_gram4_run0_eq : (box18909_0_gram3_left.bind (run row18909Orientation.signs 14 0x52315321213053203210329621959253915321535391935163203210)) = box18909_0_gram4_run0 := by decide +kernel

private theorem box18909_0_gram4_run : box18909_0_gram3_left.bind (run row18909Orientation.signs 14 0x52315321213053203210329621959253915321535391935163203210) = box18909_0_gram4_run0 :=
  box18909_0_gram4_run0_eq

def box18909_0_gram4 : Tree 12 := .close 14 0x52315321213053203210329621959253915321535391935163203210
private theorem box18909_0_gram4_checked : box18909_0_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram4_run (by decide +kernel)

private def box18909_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram3_right.bind (run row18909Orientation.signs 3 0x612072967253))).map Grid.toRows)
private def box18909_0_gram5_run0 : Option (Grid 12) := box18909_0_gram5_run0Rows.map Grid.ofRows
private theorem box18909_0_gram5_run0_eq : (box18909_0_gram3_right.bind (run row18909Orientation.signs 3 0x612072967253)) = box18909_0_gram5_run0 := by decide +kernel

private theorem box18909_0_gram5_run : box18909_0_gram3_right.bind (run row18909Orientation.signs 3 0x612072967253) = box18909_0_gram5_run0 :=
  box18909_0_gram5_run0_eq

private def box18909_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram5_run0 0 0 1 9 (35211859812452) false).map Grid.toRows)
private def box18909_0_gram5_left : Option (Grid 12) := box18909_0_gram5_leftRows.map Grid.ofRows
private theorem box18909_0_gram5_left_eq : splitChild? row18909Orientation.signs box18909_0_gram5_run0 0 0 1 9 (35211859812452) false = box18909_0_gram5_left := by decide +kernel

private def box18909_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram5_run0 0 0 1 9 (35211859812452) true).map Grid.toRows)
private def box18909_0_gram5_right : Option (Grid 12) := box18909_0_gram5_rightRows.map Grid.ofRows
private theorem box18909_0_gram5_right_eq : splitChild? row18909Orientation.signs box18909_0_gram5_run0 0 0 1 9 (35211859812452) true = box18909_0_gram5_right := by decide +kernel

private def box18909_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram5_left.bind (run row18909Orientation.signs 8 0x65326591321021966194637261727691))).map Grid.toRows)
private def box18909_0_gram6_run0 : Option (Grid 12) := box18909_0_gram6_run0Rows.map Grid.ofRows
private theorem box18909_0_gram6_run0_eq : (box18909_0_gram5_left.bind (run row18909Orientation.signs 8 0x65326591321021966194637261727691)) = box18909_0_gram6_run0 := by decide +kernel

private theorem box18909_0_gram6_run : box18909_0_gram5_left.bind (run row18909Orientation.signs 8 0x65326591321021966194637261727691) = box18909_0_gram6_run0 :=
  box18909_0_gram6_run0_eq

def box18909_0_gram6 : Tree 12 := .close 8 0x65326591321021966194637261727691
private theorem box18909_0_gram6_checked : box18909_0_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram6_run (by decide +kernel)

private def box18909_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram5_right.bind (run row18909Orientation.signs 5 0x31203296215353919351))).map Grid.toRows)
private def box18909_0_gram7_run0 : Option (Grid 12) := box18909_0_gram7_run0Rows.map Grid.ofRows
private theorem box18909_0_gram7_run0_eq : (box18909_0_gram5_right.bind (run row18909Orientation.signs 5 0x31203296215353919351)) = box18909_0_gram7_run0 := by decide +kernel

private theorem box18909_0_gram7_run : box18909_0_gram5_right.bind (run row18909Orientation.signs 5 0x31203296215353919351) = box18909_0_gram7_run0 :=
  box18909_0_gram7_run0_eq

def box18909_0_gram7 : Tree 12 := .close 5 0x31203296215353919351
private theorem box18909_0_gram7_checked : box18909_0_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram7_run (by decide +kernel)

def box18909_0_gram5 : Tree 12 := .split 3 0x612072967253 1 9 (35211859812452) box18909_0_gram6 box18909_0_gram7
private theorem box18909_0_gram5_checked : box18909_0_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram5_run box18909_0_gram5_left_eq box18909_0_gram5_right_eq box18909_0_gram6_checked box18909_0_gram7_checked

def box18909_0_gram3 : Tree 12 := .split 16 0x6092619492532153539190512130321091532153213032102153539191539351 5 9 (-24524015211799) box18909_0_gram4 box18909_0_gram5
private theorem box18909_0_gram3_checked : box18909_0_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram3_run box18909_0_gram3_left_eq box18909_0_gram3_right_eq box18909_0_gram4_checked box18909_0_gram5_checked

private def box18909_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram2_right.bind (run row18909Orientation.signs 1 0x9153))).map Grid.toRows)
private def box18909_0_gram8_run0 : Option (Grid 12) := box18909_0_gram8_run0Rows.map Grid.ofRows
private theorem box18909_0_gram8_run0_eq : (box18909_0_gram2_right.bind (run row18909Orientation.signs 1 0x9153)) = box18909_0_gram8_run0 := by decide +kernel

private theorem box18909_0_gram8_run : box18909_0_gram2_right.bind (run row18909Orientation.signs 1 0x9153) = box18909_0_gram8_run0 :=
  box18909_0_gram8_run0_eq

private def box18909_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram8_run0 0 0 1 9 (58234052186298) false).map Grid.toRows)
private def box18909_0_gram8_left : Option (Grid 12) := box18909_0_gram8_leftRows.map Grid.ofRows
private theorem box18909_0_gram8_left_eq : splitChild? row18909Orientation.signs box18909_0_gram8_run0 0 0 1 9 (58234052186298) false = box18909_0_gram8_left := by decide +kernel

private def box18909_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram8_run0 0 0 1 9 (58234052186298) true).map Grid.toRows)
private def box18909_0_gram8_right : Option (Grid 12) := box18909_0_gram8_rightRows.map Grid.ofRows
private theorem box18909_0_gram8_right_eq : splitChild? row18909Orientation.signs box18909_0_gram8_run0 0 0 1 9 (58234052186298) true = box18909_0_gram8_right := by decide +kernel

private def box18909_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram8_left.bind (run row18909Orientation.signs 2 0x61944391))).map Grid.toRows)
private def box18909_0_gram9_run0 : Option (Grid 12) := box18909_0_gram9_run0Rows.map Grid.ofRows
private theorem box18909_0_gram9_run0_eq : (box18909_0_gram8_left.bind (run row18909Orientation.signs 2 0x61944391)) = box18909_0_gram9_run0 := by decide +kernel

private theorem box18909_0_gram9_run : box18909_0_gram8_left.bind (run row18909Orientation.signs 2 0x61944391) = box18909_0_gram9_run0 :=
  box18909_0_gram9_run0_eq

private def box18909_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram9_run0 0 0 3 9 (-136151244942884) false).map Grid.toRows)
private def box18909_0_gram9_left : Option (Grid 12) := box18909_0_gram9_leftRows.map Grid.ofRows
private theorem box18909_0_gram9_left_eq : splitChild? row18909Orientation.signs box18909_0_gram9_run0 0 0 3 9 (-136151244942884) false = box18909_0_gram9_left := by decide +kernel

private def box18909_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram9_run0 0 0 3 9 (-136151244942884) true).map Grid.toRows)
private def box18909_0_gram9_right : Option (Grid 12) := box18909_0_gram9_rightRows.map Grid.ofRows
private theorem box18909_0_gram9_right_eq : splitChild? row18909Orientation.signs box18909_0_gram9_run0 0 0 3 9 (-136151244942884) true = box18909_0_gram9_right := by decide +kernel

private def box18909_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram9_left.bind (run row18909Orientation.signs 32 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895a6958695a395639561959865b265769386536532a6918591a9716395a1959853615265328591a97165206320a1956052a9716520a19560526032a97165203210a397a19521536032a9719351503121303210a19598532153605285915391a971935185415031213032106397a175759381932153759154915391439198319531))).map Grid.toRows)
private def box18909_0_gram10_run0 : Option (Grid 12) := box18909_0_gram10_run0Rows.map Grid.ofRows
private theorem box18909_0_gram10_run0_eq : (box18909_0_gram9_left.bind (run row18909Orientation.signs 32 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895a6958695a395639561959865b265769386536532a6918591a9716395a1959853615265328591a97165206320a1956052a9716520a19560526032a97165203210a397a19521536032a9719351503121303210a19598532153605285915391a971935185415031213032106397a175759381932153759154915391439198319531)) = box18909_0_gram10_run0 := by decide +kernel

private def box18909_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram10_run0.bind (run row18909Orientation.signs 32 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895a6958695a395639561959865b265769386536532a6918591a9716395a1959853615265328591a97165206320a1956052a9716520a19560526032a97165203210))).map Grid.toRows)
private def box18909_0_gram10_run32 : Option (Grid 12) := box18909_0_gram10_run32Rows.map Grid.ofRows
private theorem box18909_0_gram10_run32_eq : (box18909_0_gram10_run0.bind (run row18909Orientation.signs 32 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895a6958695a395639561959865b265769386536532a6918591a9716395a1959853615265328591a97165206320a1956052a9716520a19560526032a97165203210)) = box18909_0_gram10_run32 := by decide +kernel

private def box18909_0_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram10_run32.bind (run row18909Orientation.signs 30 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895))).map Grid.toRows)
private def box18909_0_gram10_run64 : Option (Grid 12) := box18909_0_gram10_run64Rows.map Grid.ofRows
private theorem box18909_0_gram10_run64_eq : (box18909_0_gram10_run32.bind (run row18909Orientation.signs 30 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895)) = box18909_0_gram10_run64 := by decide +kernel

private theorem box18909_0_gram10_run : box18909_0_gram9_left.bind (run row18909Orientation.signs 94 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895a6958695a395639561959865b265769386536532a6918591a9716395a1959853615265328591a97165206320a1956052a9716520a19560526032a97165203210a397a19521536032a9719351503121303210a19598532153605285915391a971935185415031213032106397a175759381932153759154915391439198319531) = box18909_0_gram10_run64 :=
  run_from_eq row18909Orientation.signs 32 62 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895a6958695a395639561959865b265769386536532a6918591a9716395a1959853615265328591a97165206320a1956052a9716520a19560526032a97165203210a397a19521536032a9719351503121303210a19598532153605285915391a971935185415031213032106397a175759381932153759154915391439198319531 box18909_0_gram10_run0_eq (run_from_eq row18909Orientation.signs 32 30 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895a6958695a395639561959865b265769386536532a6918591a9716395a1959853615265328591a97165206320a1956052a9716520a19560526032a97165203210 box18909_0_gram10_run32_eq (box18909_0_gram10_run64_eq))

def box18909_0_gram10 : Tree 12 := .close 94 0xb1a6b1868695b195a1956195a975a675b9659865916561848164b1837563b1636453b562b362653275a17691859186ba85a9a6b8b3a8a8b6b986a895a6958695a395639561959865b265769386536532a6918591a9716395a1959853615265328591a97165206320a1956052a9716520a19560526032a97165203210a397a19521536032a9719351503121303210a19598532153605285915391a971935185415031213032106397a175759381932153759154915391439198319531
private theorem box18909_0_gram10_checked : box18909_0_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram10_run (by decide +kernel)

private def box18909_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram9_right.bind (run row18909Orientation.signs 1 0x8193))).map Grid.toRows)
private def box18909_0_gram11_run0 : Option (Grid 12) := box18909_0_gram11_run0Rows.map Grid.ofRows
private theorem box18909_0_gram11_run0_eq : (box18909_0_gram9_right.bind (run row18909Orientation.signs 1 0x8193)) = box18909_0_gram11_run0 := by decide +kernel

private theorem box18909_0_gram11_run : box18909_0_gram9_right.bind (run row18909Orientation.signs 1 0x8193) = box18909_0_gram11_run0 :=
  box18909_0_gram11_run0_eq

private def box18909_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram11_run0 0 0 5 9 (23018064970901) false).map Grid.toRows)
private def box18909_0_gram11_left : Option (Grid 12) := box18909_0_gram11_leftRows.map Grid.ofRows
private theorem box18909_0_gram11_left_eq : splitChild? row18909Orientation.signs box18909_0_gram11_run0 0 0 5 9 (23018064970901) false = box18909_0_gram11_left := by decide +kernel

private def box18909_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram11_run0 0 0 5 9 (23018064970901) true).map Grid.toRows)
private def box18909_0_gram11_right : Option (Grid 12) := box18909_0_gram11_rightRows.map Grid.ofRows
private theorem box18909_0_gram11_right_eq : splitChild? row18909Orientation.signs box18909_0_gram11_run0 0 0 5 9 (23018064970901) true = box18909_0_gram11_right := by decide +kernel

private def box18909_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram11_left.bind (run row18909Orientation.signs 21 0xa195a971a195a9713210a195a9712130a195a9713210a1956052a9715031a195a9757593215375915391))).map Grid.toRows)
private def box18909_0_gram12_run0 : Option (Grid 12) := box18909_0_gram12_run0Rows.map Grid.ofRows
private theorem box18909_0_gram12_run0_eq : (box18909_0_gram11_left.bind (run row18909Orientation.signs 21 0xa195a971a195a9713210a195a9712130a195a9713210a1956052a9715031a195a9757593215375915391)) = box18909_0_gram12_run0 := by decide +kernel

private theorem box18909_0_gram12_run : box18909_0_gram11_left.bind (run row18909Orientation.signs 21 0xa195a971a195a9713210a195a9712130a195a9713210a1956052a9715031a195a9757593215375915391) = box18909_0_gram12_run0 :=
  box18909_0_gram12_run0_eq

private def box18909_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram12_run0 0 0 1 9 (35921965130104) false).map Grid.toRows)
private def box18909_0_gram12_left : Option (Grid 12) := box18909_0_gram12_leftRows.map Grid.ofRows
private theorem box18909_0_gram12_left_eq : splitChild? row18909Orientation.signs box18909_0_gram12_run0 0 0 1 9 (35921965130104) false = box18909_0_gram12_left := by decide +kernel

private def box18909_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram12_run0 0 0 1 9 (35921965130104) true).map Grid.toRows)
private def box18909_0_gram12_right : Option (Grid 12) := box18909_0_gram12_rightRows.map Grid.ofRows
private theorem box18909_0_gram12_right_eq : splitChild? row18909Orientation.signs box18909_0_gram12_run0 0 0 1 9 (35921965130104) true = box18909_0_gram12_right := by decide +kernel

private def box18909_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram12_left.bind (run row18909Orientation.signs 31 0x615353626352615265326591213032102196639561959263925363726172653276917291639021303210729661949253215376a1a6915391a97190516120))).map Grid.toRows)
private def box18909_0_gram13_run0 : Option (Grid 12) := box18909_0_gram13_run0Rows.map Grid.ofRows
private theorem box18909_0_gram13_run0_eq : (box18909_0_gram12_left.bind (run row18909Orientation.signs 31 0x615353626352615265326591213032102196639561959263925363726172653276917291639021303210729661949253215376a1a6915391a97190516120)) = box18909_0_gram13_run0 := by decide +kernel

private theorem box18909_0_gram13_run : box18909_0_gram12_left.bind (run row18909Orientation.signs 31 0x615353626352615265326591213032102196639561959263925363726172653276917291639021303210729661949253215376a1a6915391a97190516120) = box18909_0_gram13_run0 :=
  box18909_0_gram13_run0_eq

def box18909_0_gram13 : Tree 12 := .close 31 0x615353626352615265326591213032102196639561959263925363726172653276917291639021303210729661949253215376a1a6915391a97190516120
private theorem box18909_0_gram13_checked : box18909_0_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram13_run (by decide +kernel)

private def box18909_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram12_right.bind (run row18909Orientation.signs 6 0x659464536532639054919051))).map Grid.toRows)
private def box18909_0_gram14_run0 : Option (Grid 12) := box18909_0_gram14_run0Rows.map Grid.ofRows
private theorem box18909_0_gram14_run0_eq : (box18909_0_gram12_right.bind (run row18909Orientation.signs 6 0x659464536532639054919051)) = box18909_0_gram14_run0 := by decide +kernel

private theorem box18909_0_gram14_run : box18909_0_gram12_right.bind (run row18909Orientation.signs 6 0x659464536532639054919051) = box18909_0_gram14_run0 :=
  box18909_0_gram14_run0_eq

def box18909_0_gram14 : Tree 12 := .close 6 0x659464536532639054919051
private theorem box18909_0_gram14_checked : box18909_0_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram14_run (by decide +kernel)

def box18909_0_gram12 : Tree 12 := .split 21 0xa195a971a195a9713210a195a9712130a195a9713210a1956052a9715031a195a9757593215375915391 1 9 (35921965130104) box18909_0_gram13 box18909_0_gram14
private theorem box18909_0_gram12_checked : box18909_0_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram12_run box18909_0_gram12_left_eq box18909_0_gram12_right_eq box18909_0_gram13_checked box18909_0_gram14_checked

private def box18909_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram11_right.bind (run row18909Orientation.signs 32 0x82b6b29686959865b265b5839253b562b36285326532854182312130321082b6219686956395b265859461849864865392538143b5626532854143218540213032105496b29642962196649564539253653221303210219663956195615265326390925354919051))).map Grid.toRows)
private def box18909_0_gram15_run0 : Option (Grid 12) := box18909_0_gram15_run0Rows.map Grid.ofRows
private theorem box18909_0_gram15_run0_eq : (box18909_0_gram11_right.bind (run row18909Orientation.signs 32 0x82b6b29686959865b265b5839253b562b36285326532854182312130321082b6219686956395b265859461849864865392538143b5626532854143218540213032105496b29642962196649564539253653221303210219663956195615265326390925354919051)) = box18909_0_gram15_run0 := by decide +kernel

private def box18909_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram15_run0.bind (run row18909Orientation.signs 20 0x82b6b29686959865b265b5839253b562b36285326532854182312130321082b6219686956395b265))).map Grid.toRows)
private def box18909_0_gram15_run32 : Option (Grid 12) := box18909_0_gram15_run32Rows.map Grid.ofRows
private theorem box18909_0_gram15_run32_eq : (box18909_0_gram15_run0.bind (run row18909Orientation.signs 20 0x82b6b29686959865b265b5839253b562b36285326532854182312130321082b6219686956395b265)) = box18909_0_gram15_run32 := by decide +kernel

private theorem box18909_0_gram15_run : box18909_0_gram11_right.bind (run row18909Orientation.signs 52 0x82b6b29686959865b265b5839253b562b36285326532854182312130321082b6219686956395b265859461849864865392538143b5626532854143218540213032105496b29642962196649564539253653221303210219663956195615265326390925354919051) = box18909_0_gram15_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0x82b6b29686959865b265b5839253b562b36285326532854182312130321082b6219686956395b265859461849864865392538143b5626532854143218540213032105496b29642962196649564539253653221303210219663956195615265326390925354919051 box18909_0_gram15_run0_eq (box18909_0_gram15_run32_eq)

def box18909_0_gram15 : Tree 12 := .close 52 0x82b6b29686959865b265b5839253b562b36285326532854182312130321082b6219686956395b265859461849864865392538143b5626532854143218540213032105496b29642962196649564539253653221303210219663956195615265326390925354919051
private theorem box18909_0_gram15_checked : box18909_0_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram15_run (by decide +kernel)

def box18909_0_gram11 : Tree 12 := .split 1 0x8193 5 9 (23018064970901) box18909_0_gram12 box18909_0_gram15
private theorem box18909_0_gram11_checked : box18909_0_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram11_run box18909_0_gram11_left_eq box18909_0_gram11_right_eq box18909_0_gram12_checked box18909_0_gram15_checked

def box18909_0_gram9 : Tree 12 := .split 2 0x61944391 3 9 (-136151244942884) box18909_0_gram10 box18909_0_gram11
private theorem box18909_0_gram9_checked : box18909_0_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram9_run box18909_0_gram9_left_eq box18909_0_gram9_right_eq box18909_0_gram10_checked box18909_0_gram11_checked

private def box18909_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram8_right.bind (run row18909Orientation.signs 28 0x6054546364536543639260526532549153914391935143515431503140316390321043956593925391532153905354915391935190519531))).map Grid.toRows)
private def box18909_0_gram16_run0 : Option (Grid 12) := box18909_0_gram16_run0Rows.map Grid.ofRows
private theorem box18909_0_gram16_run0_eq : (box18909_0_gram8_right.bind (run row18909Orientation.signs 28 0x6054546364536543639260526532549153914391935143515431503140316390321043956593925391532153905354915391935190519531)) = box18909_0_gram16_run0 := by decide +kernel

private theorem box18909_0_gram16_run : box18909_0_gram8_right.bind (run row18909Orientation.signs 28 0x6054546364536543639260526532549153914391935143515431503140316390321043956593925391532153905354915391935190519531) = box18909_0_gram16_run0 :=
  box18909_0_gram16_run0_eq

def box18909_0_gram16 : Tree 12 := .close 28 0x6054546364536543639260526532549153914391935143515431503140316390321043956593925391532153905354915391935190519531
private theorem box18909_0_gram16_checked : box18909_0_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram16_run (by decide +kernel)

def box18909_0_gram8 : Tree 12 := .split 1 0x9153 1 9 (58234052186298) box18909_0_gram9 box18909_0_gram16
private theorem box18909_0_gram8_checked : box18909_0_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram8_run box18909_0_gram8_left_eq box18909_0_gram8_right_eq box18909_0_gram9_checked box18909_0_gram16_checked

def box18909_0_gram2 : Tree 12 := .split 2 0x63979531 5 9 (-752975120449) box18909_0_gram3 box18909_0_gram8
theorem box18909_0_gram2_checked : box18909_0_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram2_run box18909_0_gram2_left_eq box18909_0_gram2_right_eq box18909_0_gram3_checked box18909_0_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
