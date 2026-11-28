module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box10.Bounds

/-! # Gram checks for row 7225 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_10_gram42_run : box7225_10_gram24_right.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram24_right :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram24_right

private def box7225_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram24_right 0 0 3 10 (-67254754449149) false).map Grid.toRows)
private def box7225_10_gram42_left : Option (Grid 12) := box7225_10_gram42_leftRows.map Grid.ofRows
private theorem box7225_10_gram42_left_eq : splitChild? row7225Orientation.signs box7225_10_gram24_right 0 0 3 10 (-67254754449149) false = box7225_10_gram42_left := by decide +kernel

private def box7225_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram24_right 0 0 3 10 (-67254754449149) true).map Grid.toRows)
private def box7225_10_gram42_right : Option (Grid 12) := box7225_10_gram42_rightRows.map Grid.ofRows
private theorem box7225_10_gram42_right_eq : splitChild? row7225Orientation.signs box7225_10_gram24_right 0 0 3 10 (-67254754449149) true = box7225_10_gram42_right := by decide +kernel

private def box7225_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram42_left.bind (run row7225Orientation.signs 25 0xa085a865a06565a3a063a6535072506260527261a65176516521217051a6a6856573a163725175216521517075a3a873a673))).map Grid.toRows)
private def box7225_10_gram43_run0 : Option (Grid 12) := box7225_10_gram43_run0Rows.map Grid.ofRows
private theorem box7225_10_gram43_run0_eq : (box7225_10_gram42_left.bind (run row7225Orientation.signs 25 0xa085a865a06565a3a063a6535072506260527261a65176516521217051a6a6856573a163725175216521517075a3a873a673)) = box7225_10_gram43_run0 := by decide +kernel

private theorem box7225_10_gram43_run : box7225_10_gram42_left.bind (run row7225Orientation.signs 25 0xa085a865a06565a3a063a6535072506260527261a65176516521217051a6a6856573a163725175216521517075a3a873a673) = box7225_10_gram43_run0 :=
  box7225_10_gram43_run0_eq

def box7225_10_gram43 : Tree 12 := .close 25 0xa085a865a06565a3a063a6535072506260527261a65176516521217051a6a6856573a163725175216521517075a3a873a673
private theorem box7225_10_gram43_checked : box7225_10_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram43_run (by decide +kernel)

private theorem box7225_10_gram44_run : box7225_10_gram42_right.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram42_right :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram42_right

private def box7225_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram42_right 0 0 0 5 (139236086464397) false).map Grid.toRows)
private def box7225_10_gram44_left : Option (Grid 12) := box7225_10_gram44_leftRows.map Grid.ofRows
private theorem box7225_10_gram44_left_eq : splitChild? row7225Orientation.signs box7225_10_gram42_right 0 0 0 5 (139236086464397) false = box7225_10_gram44_left := by decide +kernel

private def box7225_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram42_right 0 0 0 5 (139236086464397) true).map Grid.toRows)
private def box7225_10_gram44_right : Option (Grid 12) := box7225_10_gram44_rightRows.map Grid.ofRows
private theorem box7225_10_gram44_right_eq : splitChild? row7225Orientation.signs box7225_10_gram42_right 0 0 0 5 (139236086464397) true = box7225_10_gram44_right := by decide +kernel

private theorem box7225_10_gram45_run : box7225_10_gram44_left.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram44_left :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram44_left

private def box7225_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram44_left 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box7225_10_gram45_left : Option (Grid 12) := box7225_10_gram45_leftRows.map Grid.ofRows
private theorem box7225_10_gram45_left_eq : splitChild? row7225Orientation.signs box7225_10_gram44_left 0 0 3 5 (-47336463770566) false = box7225_10_gram45_left := by decide +kernel

private def box7225_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram44_left 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box7225_10_gram45_right : Option (Grid 12) := box7225_10_gram45_rightRows.map Grid.ofRows
private theorem box7225_10_gram45_right_eq : splitChild? row7225Orientation.signs box7225_10_gram44_left 0 0 3 5 (-47336463770566) true = box7225_10_gram45_right := by decide +kernel

private def box7225_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram45_left.bind (run row7225Orientation.signs 1 0x5163))).map Grid.toRows)
private def box7225_10_gram46_run0 : Option (Grid 12) := box7225_10_gram46_run0Rows.map Grid.ofRows
private theorem box7225_10_gram46_run0_eq : (box7225_10_gram45_left.bind (run row7225Orientation.signs 1 0x5163)) = box7225_10_gram46_run0 := by decide +kernel

private theorem box7225_10_gram46_run : box7225_10_gram45_left.bind (run row7225Orientation.signs 1 0x5163) = box7225_10_gram46_run0 :=
  box7225_10_gram46_run0_eq

private def box7225_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram46_run0 0 0 3 10 (-45830236656700) false).map Grid.toRows)
private def box7225_10_gram46_left : Option (Grid 12) := box7225_10_gram46_leftRows.map Grid.ofRows
private theorem box7225_10_gram46_left_eq : splitChild? row7225Orientation.signs box7225_10_gram46_run0 0 0 3 10 (-45830236656700) false = box7225_10_gram46_left := by decide +kernel

private def box7225_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram46_run0 0 0 3 10 (-45830236656700) true).map Grid.toRows)
private def box7225_10_gram46_right : Option (Grid 12) := box7225_10_gram46_rightRows.map Grid.ofRows
private theorem box7225_10_gram46_right_eq : splitChild? row7225Orientation.signs box7225_10_gram46_run0 0 0 3 10 (-45830236656700) true = box7225_10_gram46_right := by decide +kernel

private def box7225_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram46_left.bind (run row7225Orientation.signs 7 0x605260838673657387a375a3a853))).map Grid.toRows)
private def box7225_10_gram47_run0 : Option (Grid 12) := box7225_10_gram47_run0Rows.map Grid.ofRows
private theorem box7225_10_gram47_run0_eq : (box7225_10_gram46_left.bind (run row7225Orientation.signs 7 0x605260838673657387a375a3a853)) = box7225_10_gram47_run0 := by decide +kernel

private theorem box7225_10_gram47_run : box7225_10_gram46_left.bind (run row7225Orientation.signs 7 0x605260838673657387a375a3a853) = box7225_10_gram47_run0 :=
  box7225_10_gram47_run0_eq

def box7225_10_gram47 : Tree 12 := .close 7 0x605260838673657387a375a3a853
private theorem box7225_10_gram47_checked : box7225_10_gram47.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram47_run (by decide +kernel)

private def box7225_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram46_right.bind (run row7225Orientation.signs 3 0xb3a775a3a673))).map Grid.toRows)
private def box7225_10_gram48_run0 : Option (Grid 12) := box7225_10_gram48_run0Rows.map Grid.ofRows
private theorem box7225_10_gram48_run0_eq : (box7225_10_gram46_right.bind (run row7225Orientation.signs 3 0xb3a775a3a673)) = box7225_10_gram48_run0 := by decide +kernel

private theorem box7225_10_gram48_run : box7225_10_gram46_right.bind (run row7225Orientation.signs 3 0xb3a775a3a673) = box7225_10_gram48_run0 :=
  box7225_10_gram48_run0_eq

private def box7225_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram48_run0 0 0 0 5 (120097691864372) false).map Grid.toRows)
private def box7225_10_gram48_left : Option (Grid 12) := box7225_10_gram48_leftRows.map Grid.ofRows
private theorem box7225_10_gram48_left_eq : splitChild? row7225Orientation.signs box7225_10_gram48_run0 0 0 0 5 (120097691864372) false = box7225_10_gram48_left := by decide +kernel

private def box7225_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram48_run0 0 0 0 5 (120097691864372) true).map Grid.toRows)
private def box7225_10_gram48_right : Option (Grid 12) := box7225_10_gram48_rightRows.map Grid.ofRows
private theorem box7225_10_gram48_right_eq : splitChild? row7225Orientation.signs box7225_10_gram48_run0 0 0 0 5 (120097691864372) true = box7225_10_gram48_right := by decide +kernel

private def box7225_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram48_left.bind (run row7225Orientation.signs 11 0x20535032321021303210325021303251215051305170))).map Grid.toRows)
private def box7225_10_gram49_run0 : Option (Grid 12) := box7225_10_gram49_run0Rows.map Grid.ofRows
private theorem box7225_10_gram49_run0_eq : (box7225_10_gram48_left.bind (run row7225Orientation.signs 11 0x20535032321021303210325021303251215051305170)) = box7225_10_gram49_run0 := by decide +kernel

private theorem box7225_10_gram49_run : box7225_10_gram48_left.bind (run row7225Orientation.signs 11 0x20535032321021303210325021303251215051305170) = box7225_10_gram49_run0 :=
  box7225_10_gram49_run0_eq

def box7225_10_gram49 : Tree 12 := .close 11 0x20535032321021303210325021303251215051305170
private theorem box7225_10_gram49_checked : box7225_10_gram49.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram49_run (by decide +kernel)

private def box7225_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram48_right.bind (run row7225Orientation.signs 21 0x726121707250b5867563765372617251652121707261725151702170a250a0637063a053605272515120))).map Grid.toRows)
private def box7225_10_gram50_run0 : Option (Grid 12) := box7225_10_gram50_run0Rows.map Grid.ofRows
private theorem box7225_10_gram50_run0_eq : (box7225_10_gram48_right.bind (run row7225Orientation.signs 21 0x726121707250b5867563765372617251652121707261725151702170a250a0637063a053605272515120)) = box7225_10_gram50_run0 := by decide +kernel

private theorem box7225_10_gram50_run : box7225_10_gram48_right.bind (run row7225Orientation.signs 21 0x726121707250b5867563765372617251652121707261725151702170a250a0637063a053605272515120) = box7225_10_gram50_run0 :=
  box7225_10_gram50_run0_eq

private def box7225_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram50_run0 0 0 3 5 (-58801836223724) false).map Grid.toRows)
private def box7225_10_gram50_left : Option (Grid 12) := box7225_10_gram50_leftRows.map Grid.ofRows
private theorem box7225_10_gram50_left_eq : splitChild? row7225Orientation.signs box7225_10_gram50_run0 0 0 3 5 (-58801836223724) false = box7225_10_gram50_left := by decide +kernel

private def box7225_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram50_run0 0 0 3 5 (-58801836223724) true).map Grid.toRows)
private def box7225_10_gram50_right : Option (Grid 12) := box7225_10_gram50_rightRows.map Grid.ofRows
private theorem box7225_10_gram50_right_eq : splitChild? row7225Orientation.signs box7225_10_gram50_run0 0 0 3 5 (-58801836223724) true = box7225_10_gram50_right := by decide +kernel

private def box7225_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram50_left.bind (run row7225Orientation.signs 23 0xb163b365b376b57375637653652121703210b586b376865376537261725165212170725075a35163765364536153))).map Grid.toRows)
private def box7225_10_gram51_run0 : Option (Grid 12) := box7225_10_gram51_run0Rows.map Grid.ofRows
private theorem box7225_10_gram51_run0_eq : (box7225_10_gram50_left.bind (run row7225Orientation.signs 23 0xb163b365b376b57375637653652121703210b586b376865376537261725165212170725075a35163765364536153)) = box7225_10_gram51_run0 := by decide +kernel

private theorem box7225_10_gram51_run : box7225_10_gram50_left.bind (run row7225Orientation.signs 23 0xb163b365b376b57375637653652121703210b586b376865376537261725165212170725075a35163765364536153) = box7225_10_gram51_run0 :=
  box7225_10_gram51_run0_eq

private def box7225_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram51_run0 0 0 3 10 (-35117977760475) false).map Grid.toRows)
private def box7225_10_gram51_left : Option (Grid 12) := box7225_10_gram51_leftRows.map Grid.ofRows
private theorem box7225_10_gram51_left_eq : splitChild? row7225Orientation.signs box7225_10_gram51_run0 0 0 3 10 (-35117977760475) false = box7225_10_gram51_left := by decide +kernel

private def box7225_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram51_run0 0 0 3 10 (-35117977760475) true).map Grid.toRows)
private def box7225_10_gram51_right : Option (Grid 12) := box7225_10_gram51_rightRows.map Grid.ofRows
private theorem box7225_10_gram51_right_eq : splitChild? row7225Orientation.signs box7225_10_gram51_run0 0 0 3 10 (-35117977760475) true = box7225_10_gram51_right := by decide +kernel

private def box7225_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram51_left.bind (run row7225Orientation.signs 5 0x6052603265a3a673a653))).map Grid.toRows)
private def box7225_10_gram52_run0 : Option (Grid 12) := box7225_10_gram52_run0Rows.map Grid.ofRows
private theorem box7225_10_gram52_run0_eq : (box7225_10_gram51_left.bind (run row7225Orientation.signs 5 0x6052603265a3a673a653)) = box7225_10_gram52_run0 := by decide +kernel

private theorem box7225_10_gram52_run : box7225_10_gram51_left.bind (run row7225Orientation.signs 5 0x6052603265a3a673a653) = box7225_10_gram52_run0 :=
  box7225_10_gram52_run0_eq

def box7225_10_gram52 : Tree 12 := .close 5 0x6052603265a3a673a653
private theorem box7225_10_gram52_checked : box7225_10_gram52.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram52_run (by decide +kernel)

private def box7225_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram51_right.bind (run row7225Orientation.signs 32 0xb561b5416541652164b5b465b16551b4b19454a3b453645143519170b365b16554a39041643140316521432154a042a09780217043103210b5a7b586a2858265916590a486a340a3ba739073a063a253726172514251403121707250431096b895b893a8a6b7b8a7b5a7b3a787a375a340a3a983ba73a063a853a653))).map Grid.toRows)
private def box7225_10_gram53_run0 : Option (Grid 12) := box7225_10_gram53_run0Rows.map Grid.ofRows
private theorem box7225_10_gram53_run0_eq : (box7225_10_gram51_right.bind (run row7225Orientation.signs 32 0xb561b5416541652164b5b465b16551b4b19454a3b453645143519170b365b16554a39041643140316521432154a042a09780217043103210b5a7b586a2858265916590a486a340a3ba739073a063a253726172514251403121707250431096b895b893a8a6b7b8a7b5a7b3a787a375a340a3a983ba73a063a853a653)) = box7225_10_gram53_run0 := by decide +kernel

private def box7225_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram53_run0.bind (run row7225Orientation.signs 30 0xb561b5416541652164b5b465b16551b4b19454a3b453645143519170b365b16554a39041643140316521432154a042a09780217043103210b5a7b586))).map Grid.toRows)
private def box7225_10_gram53_run32 : Option (Grid 12) := box7225_10_gram53_run32Rows.map Grid.ofRows
private theorem box7225_10_gram53_run32_eq : (box7225_10_gram53_run0.bind (run row7225Orientation.signs 30 0xb561b5416541652164b5b465b16551b4b19454a3b453645143519170b365b16554a39041643140316521432154a042a09780217043103210b5a7b586)) = box7225_10_gram53_run32 := by decide +kernel

private theorem box7225_10_gram53_run : box7225_10_gram51_right.bind (run row7225Orientation.signs 62 0xb561b5416541652164b5b465b16551b4b19454a3b453645143519170b365b16554a39041643140316521432154a042a09780217043103210b5a7b586a2858265916590a486a340a3ba739073a063a253726172514251403121707250431096b895b893a8a6b7b8a7b5a7b3a787a375a340a3a983ba73a063a853a653) = box7225_10_gram53_run32 :=
  run_from_eq row7225Orientation.signs 32 30 0xb561b5416541652164b5b465b16551b4b19454a3b453645143519170b365b16554a39041643140316521432154a042a09780217043103210b5a7b586a2858265916590a486a340a3ba739073a063a253726172514251403121707250431096b895b893a8a6b7b8a7b5a7b3a787a375a340a3a983ba73a063a853a653 box7225_10_gram53_run0_eq (box7225_10_gram53_run32_eq)

def box7225_10_gram53 : Tree 12 := .close 62 0xb561b5416541652164b5b465b16551b4b19454a3b453645143519170b365b16554a39041643140316521432154a042a09780217043103210b5a7b586a2858265916590a486a340a3ba739073a063a253726172514251403121707250431096b895b893a8a6b7b8a7b5a7b3a787a375a340a3a983ba73a063a853a653
private theorem box7225_10_gram53_checked : box7225_10_gram53.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box7225_10_gram53_run (by decide +kernel)

def box7225_10_gram51 : Tree 12 := .split 23 0xb163b365b376b57375637653652121703210b586b376865376537261725165212170725075a35163765364536153 3 10 (-35117977760475) box7225_10_gram52 box7225_10_gram53
private theorem box7225_10_gram51_checked : box7225_10_gram51.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box7225_10_gram51_run box7225_10_gram51_left_eq box7225_10_gram51_right_eq box7225_10_gram52_checked box7225_10_gram53_checked

private def box7225_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram50_right.bind (run row7225Orientation.signs 32 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b07375637653b453615391725132603254a1726172514251325140316521432142a09780613021303210a285b365826590a4a154b5737563a0638753a65386537653a253a153615351326032425132514051403165212170513043103210b365b57390737563726172514051652151702170725093a89286b37675a3a983a85376536153))).map Grid.toRows)
private def box7225_10_gram54_run0 : Option (Grid 12) := box7225_10_gram54_run0Rows.map Grid.ofRows
private theorem box7225_10_gram54_run0_eq : (box7225_10_gram50_right.bind (run row7225Orientation.signs 32 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b07375637653b453615391725132603254a1726172514251325140316521432142a09780613021303210a285b365826590a4a154b5737563a0638753a65386537653a253a153615351326032425132514051403165212170513043103210b365b57390737563726172514051652151702170725093a89286b37675a3a983a85376536153)) = box7225_10_gram54_run0 := by decide +kernel

private def box7225_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram54_run0.bind (run row7225Orientation.signs 32 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b07375637653b453615391725132603254a1726172514251325140316521432142a09780613021303210a285b365826590a4a154b5737563a0638753a65386537653a253))).map Grid.toRows)
private def box7225_10_gram54_run32 : Option (Grid 12) := box7225_10_gram54_run32Rows.map Grid.ofRows
private theorem box7225_10_gram54_run32_eq : (box7225_10_gram54_run0.bind (run row7225Orientation.signs 32 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b07375637653b453615391725132603254a1726172514251325140316521432142a09780613021303210a285b365826590a4a154b5737563a0638753a65386537653a253)) = box7225_10_gram54_run32 := by decide +kernel

private def box7225_10_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram54_run32.bind (run row7225Orientation.signs 28 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b0737563))).map Grid.toRows)
private def box7225_10_gram54_run64 : Option (Grid 12) := box7225_10_gram54_run64Rows.map Grid.ofRows
private theorem box7225_10_gram54_run64_eq : (box7225_10_gram54_run32.bind (run row7225Orientation.signs 28 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b0737563)) = box7225_10_gram54_run64 := by decide +kernel

private theorem box7225_10_gram54_run : box7225_10_gram50_right.bind (run row7225Orientation.signs 92 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b07375637653b453615391725132603254a1726172514251325140316521432142a09780613021303210a285b365826590a4a154b5737563a0638753a65386537653a253a153615351326032425132514051403165212170513043103210b365b57390737563726172514051652151702170725093a89286b37675a3a983a85376536153) = box7225_10_gram54_run64 :=
  run_from_eq row7225Orientation.signs 32 60 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b07375637653b453615391725132603254a1726172514251325140316521432142a09780613021303210a285b365826590a4a154b5737563a0638753a65386537653a253a153615351326032425132514051403165212170513043103210b365b57390737563726172514051652151702170725093a89286b37675a3a983a85376536153 box7225_10_gram54_run0_eq (run_from_eq row7225Orientation.signs 32 28 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b07375637653b453615391725132603254a1726172514251325140316521432142a09780613021303210a285b365826590a4a154b5737563a0638753a65386537653a253 box7225_10_gram54_run32_eq (box7225_10_gram54_run64_eq))

def box7225_10_gram54 : Tree 12 := .close 92 0xb043b372b0627261b4514351b2513251b051b54140314321b450423021303210b08643b5b365b265b165b194b5a354a3ba73b573b07375637653b453615391725132603254a1726172514251325140316521432142a09780613021303210a285b365826590a4a154b5737563a0638753a65386537653a253a153615351326032425132514051403165212170513043103210b365b57390737563726172514051652151702170725093a89286b37675a3a983a85376536153
private theorem box7225_10_gram54_checked : box7225_10_gram54.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box7225_10_gram54_run (by decide +kernel)

def box7225_10_gram50 : Tree 12 := .split 21 0x726121707250b5867563765372617251652121707261725151702170a250a0637063a053605272515120 3 5 (-58801836223724) box7225_10_gram51 box7225_10_gram54
private theorem box7225_10_gram50_checked : box7225_10_gram50.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram50_run box7225_10_gram50_left_eq box7225_10_gram50_right_eq box7225_10_gram51_checked box7225_10_gram54_checked

def box7225_10_gram48 : Tree 12 := .split 3 0xb3a775a3a673 0 5 (120097691864372) box7225_10_gram49 box7225_10_gram50
private theorem box7225_10_gram48_checked : box7225_10_gram48.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram48_run box7225_10_gram48_left_eq box7225_10_gram48_right_eq box7225_10_gram49_checked box7225_10_gram50_checked

def box7225_10_gram46 : Tree 12 := .split 1 0x5163 3 10 (-45830236656700) box7225_10_gram47 box7225_10_gram48
private theorem box7225_10_gram46_checked : box7225_10_gram46.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box7225_10_gram46_run box7225_10_gram46_left_eq box7225_10_gram46_right_eq box7225_10_gram47_checked box7225_10_gram48_checked

private def box7225_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram45_right.bind (run row7225Orientation.signs 11 0x51305310513250323210215332515130517075a35183))).map Grid.toRows)
private def box7225_10_gram55_run0 : Option (Grid 12) := box7225_10_gram55_run0Rows.map Grid.ofRows
private theorem box7225_10_gram55_run0_eq : (box7225_10_gram45_right.bind (run row7225Orientation.signs 11 0x51305310513250323210215332515130517075a35183)) = box7225_10_gram55_run0 := by decide +kernel

private theorem box7225_10_gram55_run : box7225_10_gram45_right.bind (run row7225Orientation.signs 11 0x51305310513250323210215332515130517075a35183) = box7225_10_gram55_run0 :=
  box7225_10_gram55_run0_eq

def box7225_10_gram55 : Tree 12 := .close 11 0x51305310513250323210215332515130517075a35183
private theorem box7225_10_gram55_checked : box7225_10_gram55.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box7225_10_gram55_run (by decide +kernel)

def box7225_10_gram45 : Tree 12 := .split 0 0x0 3 5 (-47336463770566) box7225_10_gram46 box7225_10_gram55
private theorem box7225_10_gram45_checked : box7225_10_gram45.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box7225_10_gram45_run box7225_10_gram45_left_eq box7225_10_gram45_right_eq box7225_10_gram46_checked box7225_10_gram55_checked

private def box7225_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram44_right.bind (run row7225Orientation.signs 32 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031752165214370326051607230613021303210a6b7b16575a3ba53536250626032b57140317521652197804370326051608730723071306130213076103210b365b165907351637063b17250626032726165212130612042103210b58651862130b387b1876521b87032605160873081306130761080637063b062a05260525120))).map Grid.toRows)
private def box7225_10_gram56_run0 : Option (Grid 12) := box7225_10_gram56_run0Rows.map Grid.ofRows
private theorem box7225_10_gram56_run0_eq : (box7225_10_gram44_right.bind (run row7225Orientation.signs 32 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031752165214370326051607230613021303210a6b7b16575a3ba53536250626032b57140317521652197804370326051608730723071306130213076103210b365b165907351637063b17250626032726165212130612042103210b58651862130b387b1876521b87032605160873081306130761080637063b062a05260525120)) = box7225_10_gram56_run0 := by decide +kernel

private def box7225_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram56_run0.bind (run row7225Orientation.signs 32 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031752165214370326051607230613021303210a6b7b16575a3ba53536250626032b57140317521652197804370326051608730723071306130213076103210b365))).map Grid.toRows)
private def box7225_10_gram56_run32 : Option (Grid 12) := box7225_10_gram56_run32Rows.map Grid.ofRows
private theorem box7225_10_gram56_run32_eq : (box7225_10_gram56_run0.bind (run row7225Orientation.signs 32 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031752165214370326051607230613021303210a6b7b16575a3ba53536250626032b57140317521652197804370326051608730723071306130213076103210b365)) = box7225_10_gram56_run32 := by decide +kernel

private def box7225_10_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram56_run32.bind (run row7225Orientation.signs 32 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031))).map Grid.toRows)
private def box7225_10_gram56_run64 : Option (Grid 12) := box7225_10_gram56_run64Rows.map Grid.ofRows
private theorem box7225_10_gram56_run64_eq : (box7225_10_gram56_run32.bind (run row7225Orientation.signs 32 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031)) = box7225_10_gram56_run64 := by decide +kernel

private def box7225_10_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram56_run64.bind (run row7225Orientation.signs 7 0xb194b15454a3b453536254b154a1))).map Grid.toRows)
private def box7225_10_gram56_run96 : Option (Grid 12) := box7225_10_gram56_run96Rows.map Grid.ofRows
private theorem box7225_10_gram56_run96_eq : (box7225_10_gram56_run64.bind (run row7225Orientation.signs 7 0xb194b15454a3b453536254b154a1)) = box7225_10_gram56_run96 := by decide +kernel

private theorem box7225_10_gram56_run : box7225_10_gram44_right.bind (run row7225Orientation.signs 103 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031752165214370326051607230613021303210a6b7b16575a3ba53536250626032b57140317521652197804370326051608730723071306130213076103210b365b165907351637063b17250626032726165212130612042103210b58651862130b387b1876521b87032605160873081306130761080637063b062a05260525120) = box7225_10_gram56_run96 :=
  run_from_eq row7225Orientation.signs 32 71 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031752165214370326051607230613021303210a6b7b16575a3ba53536250626032b57140317521652197804370326051608730723071306130213076103210b365b165907351637063b17250626032726165212130612042103210b58651862130b387b1876521b87032605160873081306130761080637063b062a05260525120 box7225_10_gram56_run0_eq (run_from_eq row7225Orientation.signs 32 39 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031752165214370326051607230613021303210a6b7b16575a3ba53536250626032b57140317521652197804370326051608730723071306130213076103210b365 box7225_10_gram56_run32_eq (run_from_eq row7225Orientation.signs 32 7 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031 box7225_10_gram56_run64_eq (box7225_10_gram56_run96_eq)))

def box7225_10_gram56 : Tree 12 := .close 103 0xb194b15454a3b453536254b154a1b571435175216521432154a05160723061302130612043103210b365b165a165a065a1838163a063a853a653b1729172536250626032b5717251425140514031752165214370326051607230613021303210a6b7b16575a3ba53536250626032b57140317521652197804370326051608730723071306130213076103210b365b165907351637063b17250626032726165212130612042103210b58651862130b387b1876521b87032605160873081306130761080637063b062a05260525120
private theorem box7225_10_gram56_checked : box7225_10_gram56.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box7225_10_gram56_run (by decide +kernel)

def box7225_10_gram44 : Tree 12 := .split 0 0x0 0 5 (139236086464397) box7225_10_gram45 box7225_10_gram56
private theorem box7225_10_gram44_checked : box7225_10_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram44_run box7225_10_gram44_left_eq box7225_10_gram44_right_eq box7225_10_gram45_checked box7225_10_gram56_checked

def box7225_10_gram42 : Tree 12 := .split 0 0x0 3 10 (-67254754449149) box7225_10_gram43 box7225_10_gram44
theorem box7225_10_gram42_checked : box7225_10_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram42_run box7225_10_gram42_left_eq box7225_10_gram42_right_eq box7225_10_gram43_checked box7225_10_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
