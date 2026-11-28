module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box12.Bounds

/-! # Gram checks for row 30336 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30336_12_gram7_run : box30336_12_gram6_left.bind (run row30336Orientation.signs 0 0x0) = box30336_12_gram6_left :=
  run_from_zero row30336Orientation.signs 0 box30336_12_gram6_left

private def box30336_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram6_left 0 0 4 7 (-70861200318567) false).map Grid.toRows)
private def box30336_12_gram7_left : Option (Grid 12) := box30336_12_gram7_leftRows.map Grid.ofRows
private theorem box30336_12_gram7_left_eq : splitChild? row30336Orientation.signs box30336_12_gram6_left 0 0 4 7 (-70861200318567) false = box30336_12_gram7_left := by decide +kernel

private def box30336_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram6_left 0 0 4 7 (-70861200318567) true).map Grid.toRows)
private def box30336_12_gram7_right : Option (Grid 12) := box30336_12_gram7_rightRows.map Grid.ofRows
private theorem box30336_12_gram7_right_eq : splitChild? row30336Orientation.signs box30336_12_gram6_left 0 0 4 7 (-70861200318567) true = box30336_12_gram7_right := by decide +kernel

private def box30336_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram7_left.bind (run row30336Orientation.signs 3 0xa19771b4a974))).map Grid.toRows)
private def box30336_12_gram8_run0 : Option (Grid 12) := box30336_12_gram8_run0Rows.map Grid.ofRows
private theorem box30336_12_gram8_run0_eq : (box30336_12_gram7_left.bind (run row30336Orientation.signs 3 0xa19771b4a974)) = box30336_12_gram8_run0 := by decide +kernel

private theorem box30336_12_gram8_run : box30336_12_gram7_left.bind (run row30336Orientation.signs 3 0xa19771b4a974) = box30336_12_gram8_run0 :=
  box30336_12_gram8_run0_eq

private def box30336_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram8_run0 0 0 7 8 (70861200318567) false).map Grid.toRows)
private def box30336_12_gram8_left : Option (Grid 12) := box30336_12_gram8_leftRows.map Grid.ofRows
private theorem box30336_12_gram8_left_eq : splitChild? row30336Orientation.signs box30336_12_gram8_run0 0 0 7 8 (70861200318567) false = box30336_12_gram8_left := by decide +kernel

private def box30336_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram8_run0 0 0 7 8 (70861200318567) true).map Grid.toRows)
private def box30336_12_gram8_right : Option (Grid 12) := box30336_12_gram8_rightRows.map Grid.ofRows
private theorem box30336_12_gram8_right_eq : splitChild? row30336Orientation.signs box30336_12_gram8_run0 0 0 7 8 (70861200318567) true = box30336_12_gram8_right := by decide +kernel

private def box30336_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram8_left.bind (run row30336Orientation.signs 4 0xb873b38787b3b387))).map Grid.toRows)
private def box30336_12_gram9_run0 : Option (Grid 12) := box30336_12_gram9_run0Rows.map Grid.ofRows
private theorem box30336_12_gram9_run0_eq : (box30336_12_gram8_left.bind (run row30336Orientation.signs 4 0xb873b38787b3b387)) = box30336_12_gram9_run0 := by decide +kernel

private theorem box30336_12_gram9_run : box30336_12_gram8_left.bind (run row30336Orientation.signs 4 0xb873b38787b3b387) = box30336_12_gram9_run0 :=
  box30336_12_gram9_run0_eq

def box30336_12_gram9 : Tree 12 := .close 4 0xb873b38787b3b387
private theorem box30336_12_gram9_checked : box30336_12_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box30336_12_gram9_run (by decide +kernel)

private def box30336_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram8_right.bind (run row30336Orientation.signs 2 0xa6946487))).map Grid.toRows)
private def box30336_12_gram10_run0 : Option (Grid 12) := box30336_12_gram10_run0Rows.map Grid.ofRows
private theorem box30336_12_gram10_run0_eq : (box30336_12_gram8_right.bind (run row30336Orientation.signs 2 0xa6946487)) = box30336_12_gram10_run0 := by decide +kernel

private theorem box30336_12_gram10_run : box30336_12_gram8_right.bind (run row30336Orientation.signs 2 0xa6946487) = box30336_12_gram10_run0 :=
  box30336_12_gram10_run0_eq

private def box30336_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram10_run0 0 0 4 7 (-92997719735622) false).map Grid.toRows)
private def box30336_12_gram10_left : Option (Grid 12) := box30336_12_gram10_leftRows.map Grid.ofRows
private theorem box30336_12_gram10_left_eq : splitChild? row30336Orientation.signs box30336_12_gram10_run0 0 0 4 7 (-92997719735622) false = box30336_12_gram10_left := by decide +kernel

private def box30336_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram10_run0 0 0 4 7 (-92997719735622) true).map Grid.toRows)
private def box30336_12_gram10_right : Option (Grid 12) := box30336_12_gram10_rightRows.map Grid.ofRows
private theorem box30336_12_gram10_right_eq : splitChild? row30336Orientation.signs box30336_12_gram10_run0 0 0 4 7 (-92997719735622) true = box30336_12_gram10_right := by decide +kernel

private def box30336_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram10_left.bind (run row30336Orientation.signs 12 0xba74a17491b471b4ba94b971b471648771b491a471a4a974))).map Grid.toRows)
private def box30336_12_gram11_run0 : Option (Grid 12) := box30336_12_gram11_run0Rows.map Grid.ofRows
private theorem box30336_12_gram11_run0_eq : (box30336_12_gram10_left.bind (run row30336Orientation.signs 12 0xba74a17491b471b4ba94b971b471648771b491a471a4a974)) = box30336_12_gram11_run0 := by decide +kernel

private theorem box30336_12_gram11_run : box30336_12_gram10_left.bind (run row30336Orientation.signs 12 0xba74a17491b471b4ba94b971b471648771b491a471a4a974) = box30336_12_gram11_run0 :=
  box30336_12_gram11_run0_eq

private def box30336_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram11_run0 0 0 7 8 (92997719735621) false).map Grid.toRows)
private def box30336_12_gram11_left : Option (Grid 12) := box30336_12_gram11_leftRows.map Grid.ofRows
private theorem box30336_12_gram11_left_eq : splitChild? row30336Orientation.signs box30336_12_gram11_run0 0 0 7 8 (92997719735621) false = box30336_12_gram11_left := by decide +kernel

private def box30336_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram11_run0 0 0 7 8 (92997719735621) true).map Grid.toRows)
private def box30336_12_gram11_right : Option (Grid 12) := box30336_12_gram11_rightRows.map Grid.ofRows
private theorem box30336_12_gram11_right_eq : splitChild? row30336Orientation.signs box30336_12_gram11_run0 0 0 7 8 (92997719735621) true = box30336_12_gram11_right := by decide +kernel

private def box30336_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram11_left.bind (run row30336Orientation.signs 4 0x75b4a3b7ba87b387))).map Grid.toRows)
private def box30336_12_gram12_run0 : Option (Grid 12) := box30336_12_gram12_run0Rows.map Grid.ofRows
private theorem box30336_12_gram12_run0_eq : (box30336_12_gram11_left.bind (run row30336Orientation.signs 4 0x75b4a3b7ba87b387)) = box30336_12_gram12_run0 := by decide +kernel

private theorem box30336_12_gram12_run : box30336_12_gram11_left.bind (run row30336Orientation.signs 4 0x75b4a3b7ba87b387) = box30336_12_gram12_run0 :=
  box30336_12_gram12_run0_eq

private def box30336_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram12_run0 0 0 4 7 (-104065979444149) false).map Grid.toRows)
private def box30336_12_gram12_left : Option (Grid 12) := box30336_12_gram12_leftRows.map Grid.ofRows
private theorem box30336_12_gram12_left_eq : splitChild? row30336Orientation.signs box30336_12_gram12_run0 0 0 4 7 (-104065979444149) false = box30336_12_gram12_left := by decide +kernel

private def box30336_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram12_run0 0 0 4 7 (-104065979444149) true).map Grid.toRows)
private def box30336_12_gram12_right : Option (Grid 12) := box30336_12_gram12_rightRows.map Grid.ofRows
private theorem box30336_12_gram12_right_eq : splitChild? row30336Orientation.signs box30336_12_gram12_run0 0 0 4 7 (-104065979444149) true = box30336_12_gram12_right := by decide +kernel

private def box30336_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram12_left.bind (run row30336Orientation.signs 32 0x6321613021303120321063b831b7b6a732a62176ba94b694a6946184b174817460a26172a6327691b4717251a05150212130321072a821a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471))).map Grid.toRows)
private def box30336_12_gram13_run0 : Option (Grid 12) := box30336_12_gram13_run0Rows.map Grid.ofRows
private theorem box30336_12_gram13_run0_eq : (box30336_12_gram12_left.bind (run row30336Orientation.signs 32 0x6321613021303120321063b831b7b6a732a62176ba94b694a6946184b174817460a26172a6327691b4717251a05150212130321072a821a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471)) = box30336_12_gram13_run0 := by decide +kernel

private def box30336_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram13_run0.bind (run row30336Orientation.signs 18 0x6321613021303120321063b831b7b6a732a62176ba94b694a6946184b174817460a26172))).map Grid.toRows)
private def box30336_12_gram13_run32 : Option (Grid 12) := box30336_12_gram13_run32Rows.map Grid.ofRows
private theorem box30336_12_gram13_run32_eq : (box30336_12_gram13_run0.bind (run row30336Orientation.signs 18 0x6321613021303120321063b831b7b6a732a62176ba94b694a6946184b174817460a26172)) = box30336_12_gram13_run32 := by decide +kernel

private theorem box30336_12_gram13_run : box30336_12_gram12_left.bind (run row30336Orientation.signs 50 0x6321613021303120321063b831b7b6a732a62176ba94b694a6946184b174817460a26172a6327691b4717251a05150212130321072a821a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471) = box30336_12_gram13_run32 :=
  run_from_eq row30336Orientation.signs 32 18 0x6321613021303120321063b831b7b6a732a62176ba94b694a6946184b174817460a26172a6327691b4717251a05150212130321072a821a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471 box30336_12_gram13_run0_eq (box30336_12_gram13_run32_eq)

def box30336_12_gram13 : Tree 12 := .close 50 0x6321613021303120321063b831b7b6a732a62176ba94b694a6946184b174817460a26172a6327691b4717251a05150212130321072a821a8a3b781b731b7b9a7a1976487618782a632a675b471b491a471a4ba94a6946184ba74a974b1748174b4715471
private theorem box30336_12_gram13_checked : box30336_12_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_12_gram13_run (by decide +kernel)

private def box30336_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram12_right.bind (run row30336Orientation.signs 21 0xb1a575b491b471b4ba747691b471547181b7618775b45471b1748174617491a471a4a69476946184a974))).map Grid.toRows)
private def box30336_12_gram14_run0 : Option (Grid 12) := box30336_12_gram14_run0Rows.map Grid.ofRows
private theorem box30336_12_gram14_run0_eq : (box30336_12_gram12_right.bind (run row30336Orientation.signs 21 0xb1a575b491b471b4ba747691b471547181b7618775b45471b1748174617491a471a4a69476946184a974)) = box30336_12_gram14_run0 := by decide +kernel

private theorem box30336_12_gram14_run : box30336_12_gram12_right.bind (run row30336Orientation.signs 21 0xb1a575b491b471b4ba747691b471547181b7618775b45471b1748174617491a471a4a69476946184a974) = box30336_12_gram14_run0 :=
  box30336_12_gram14_run0_eq

private def box30336_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram14_run0 0 0 7 8 (81929460027094) false).map Grid.toRows)
private def box30336_12_gram14_left : Option (Grid 12) := box30336_12_gram14_leftRows.map Grid.ofRows
private theorem box30336_12_gram14_left_eq : splitChild? row30336Orientation.signs box30336_12_gram14_run0 0 0 7 8 (81929460027094) false = box30336_12_gram14_left := by decide +kernel

private def box30336_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram14_run0 0 0 7 8 (81929460027094) true).map Grid.toRows)
private def box30336_12_gram14_right : Option (Grid 12) := box30336_12_gram14_rightRows.map Grid.ofRows
private theorem box30336_12_gram14_right_eq : splitChild? row30336Orientation.signs box30336_12_gram14_run0 0 0 7 8 (81929460027094) true = box30336_12_gram14_right := by decide +kernel

private def box30336_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram14_left.bind (run row30336Orientation.signs 20 0x9186617272617251213072a832a821a86198a3b731b7ba87618782a675b4a8949874817498715471))).map Grid.toRows)
private def box30336_12_gram15_run0 : Option (Grid 12) := box30336_12_gram15_run0Rows.map Grid.ofRows
private theorem box30336_12_gram15_run0_eq : (box30336_12_gram14_left.bind (run row30336Orientation.signs 20 0x9186617272617251213072a832a821a86198a3b731b7ba87618782a675b4a8949874817498715471)) = box30336_12_gram15_run0 := by decide +kernel

private theorem box30336_12_gram15_run : box30336_12_gram14_left.bind (run row30336Orientation.signs 20 0x9186617272617251213072a832a821a86198a3b731b7ba87618782a675b4a8949874817498715471) = box30336_12_gram15_run0 :=
  box30336_12_gram15_run0_eq

def box30336_12_gram15 : Tree 12 := .close 20 0x9186617272617251213072a832a821a86198a3b731b7ba87618782a675b4a8949874817498715471
private theorem box30336_12_gram15_checked : box30336_12_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box30336_12_gram15_run (by decide +kernel)

private def box30336_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram14_right.bind (run row30336Orientation.signs 32 0x76327691726172512130321063b832a8b69831b7b6a782a62196b1a5a694618498746172769192717251213072a832a8a3b731b7b9a798a7ba87a6876487b387618782a675b4a87481745471))).map Grid.toRows)
private def box30336_12_gram16_run0 : Option (Grid 12) := box30336_12_gram16_run0Rows.map Grid.ofRows
private theorem box30336_12_gram16_run0_eq : (box30336_12_gram14_right.bind (run row30336Orientation.signs 32 0x76327691726172512130321063b832a8b69831b7b6a782a62196b1a5a694618498746172769192717251213072a832a8a3b731b7b9a798a7ba87a6876487b387618782a675b4a87481745471)) = box30336_12_gram16_run0 := by decide +kernel

private def box30336_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram16_run0.bind (run row30336Orientation.signs 6 0x763276917261725121303210))).map Grid.toRows)
private def box30336_12_gram16_run32 : Option (Grid 12) := box30336_12_gram16_run32Rows.map Grid.ofRows
private theorem box30336_12_gram16_run32_eq : (box30336_12_gram16_run0.bind (run row30336Orientation.signs 6 0x763276917261725121303210)) = box30336_12_gram16_run32 := by decide +kernel

private theorem box30336_12_gram16_run : box30336_12_gram14_right.bind (run row30336Orientation.signs 38 0x76327691726172512130321063b832a8b69831b7b6a782a62196b1a5a694618498746172769192717251213072a832a8a3b731b7b9a798a7ba87a6876487b387618782a675b4a87481745471) = box30336_12_gram16_run32 :=
  run_from_eq row30336Orientation.signs 32 6 0x76327691726172512130321063b832a8b69831b7b6a782a62196b1a5a694618498746172769192717251213072a832a8a3b731b7b9a798a7ba87a6876487b387618782a675b4a87481745471 box30336_12_gram16_run0_eq (box30336_12_gram16_run32_eq)

def box30336_12_gram16 : Tree 12 := .close 38 0x76327691726172512130321063b832a8b69831b7b6a782a62196b1a5a694618498746172769192717251213072a832a8a3b731b7b9a798a7ba87a6876487b387618782a675b4a87481745471
private theorem box30336_12_gram16_checked : box30336_12_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box30336_12_gram16_run (by decide +kernel)

def box30336_12_gram14 : Tree 12 := .split 21 0xb1a575b491b471b4ba747691b471547181b7618775b45471b1748174617491a471a4a69476946184a974 7 8 (81929460027094) box30336_12_gram15 box30336_12_gram16
private theorem box30336_12_gram14_checked : box30336_12_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_12_gram14_run box30336_12_gram14_left_eq box30336_12_gram14_right_eq box30336_12_gram15_checked box30336_12_gram16_checked

def box30336_12_gram12 : Tree 12 := .split 4 0x75b4a3b7ba87b387 4 7 (-104065979444149) box30336_12_gram13 box30336_12_gram14
private theorem box30336_12_gram12_checked : box30336_12_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_12_gram12_run box30336_12_gram12_left_eq box30336_12_gram12_right_eq box30336_12_gram13_checked box30336_12_gram14_checked

private def box30336_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram11_right.bind (run row30336Orientation.signs 32 0x21a5a174a26321303210a3b732a6217671b47263321063b872a672862176b6917691b671b47172a831b782a6b1a5a694618481b7b9a7ba87a6876487b3878174))).map Grid.toRows)
private def box30336_12_gram17_run0 : Option (Grid 12) := box30336_12_gram17_run0Rows.map Grid.ofRows
private theorem box30336_12_gram17_run0_eq : (box30336_12_gram11_right.bind (run row30336Orientation.signs 32 0x21a5a174a26321303210a3b732a6217671b47263321063b872a672862176b6917691b671b47172a831b782a6b1a5a694618481b7b9a7ba87a6876487b3878174)) = box30336_12_gram17_run0 := by decide +kernel

private theorem box30336_12_gram17_run : box30336_12_gram11_right.bind (run row30336Orientation.signs 32 0x21a5a174a26321303210a3b732a6217671b47263321063b872a672862176b6917691b671b47172a831b782a6b1a5a694618481b7b9a7ba87a6876487b3878174) = box30336_12_gram17_run0 :=
  box30336_12_gram17_run0_eq

def box30336_12_gram17 : Tree 12 := .close 32 0x21a5a174a26321303210a3b732a6217671b47263321063b872a672862176b6917691b671b47172a831b782a6b1a5a694618481b7b9a7ba87a6876487b3878174
private theorem box30336_12_gram17_checked : box30336_12_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box30336_12_gram17_run (by decide +kernel)

def box30336_12_gram11 : Tree 12 := .split 12 0xba74a17491b471b4ba94b971b471648771b491a471a4a974 7 8 (92997719735621) box30336_12_gram12 box30336_12_gram17
private theorem box30336_12_gram11_checked : box30336_12_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_12_gram11_run box30336_12_gram11_left_eq box30336_12_gram11_right_eq box30336_12_gram12_checked box30336_12_gram17_checked

private def box30336_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram10_right.bind (run row30336Orientation.signs 2 0x71a4a974))).map Grid.toRows)
private def box30336_12_gram18_run0 : Option (Grid 12) := box30336_12_gram18_run0Rows.map Grid.ofRows
private theorem box30336_12_gram18_run0_eq : (box30336_12_gram10_right.bind (run row30336Orientation.signs 2 0x71a4a974)) = box30336_12_gram18_run0 := by decide +kernel

private theorem box30336_12_gram18_run : box30336_12_gram10_right.bind (run row30336Orientation.signs 2 0x71a4a974) = box30336_12_gram18_run0 :=
  box30336_12_gram18_run0_eq

private def box30336_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram18_run0 0 0 7 8 (92997719735621) false).map Grid.toRows)
private def box30336_12_gram18_left : Option (Grid 12) := box30336_12_gram18_leftRows.map Grid.ofRows
private theorem box30336_12_gram18_left_eq : splitChild? row30336Orientation.signs box30336_12_gram18_run0 0 0 7 8 (92997719735621) false = box30336_12_gram18_left := by decide +kernel

private def box30336_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram18_run0 0 0 7 8 (92997719735621) true).map Grid.toRows)
private def box30336_12_gram18_right : Option (Grid 12) := box30336_12_gram18_rightRows.map Grid.ofRows
private theorem box30336_12_gram18_right_eq : splitChild? row30336Orientation.signs box30336_12_gram18_run0 0 0 7 8 (92997719735621) true = box30336_12_gram18_right := by decide +kernel

private def box30336_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram18_left.bind (run row30336Orientation.signs 3 0xba94a687b387))).map Grid.toRows)
private def box30336_12_gram19_run0 : Option (Grid 12) := box30336_12_gram19_run0Rows.map Grid.ofRows
private theorem box30336_12_gram19_run0_eq : (box30336_12_gram18_left.bind (run row30336Orientation.signs 3 0xba94a687b387)) = box30336_12_gram19_run0 := by decide +kernel

private theorem box30336_12_gram19_run : box30336_12_gram18_left.bind (run row30336Orientation.signs 3 0xba94a687b387) = box30336_12_gram19_run0 :=
  box30336_12_gram19_run0_eq

private def box30336_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram19_run0 0 0 4 7 (-81929460027095) false).map Grid.toRows)
private def box30336_12_gram19_left : Option (Grid 12) := box30336_12_gram19_leftRows.map Grid.ofRows
private theorem box30336_12_gram19_left_eq : splitChild? row30336Orientation.signs box30336_12_gram19_run0 0 0 4 7 (-81929460027095) false = box30336_12_gram19_left := by decide +kernel

private def box30336_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram19_run0 0 0 4 7 (-81929460027095) true).map Grid.toRows)
private def box30336_12_gram19_right : Option (Grid 12) := box30336_12_gram19_rightRows.map Grid.ofRows
private theorem box30336_12_gram19_right_eq : splitChild? row30336Orientation.signs box30336_12_gram19_run0 0 0 4 7 (-81929460027095) true = box30336_12_gram19_right := by decide +kernel

private def box30336_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram19_left.bind (run row30336Orientation.signs 14 0xa17492a8b1a571b4ba74987498a7b48782a691a471a4a694a974a874))).map Grid.toRows)
private def box30336_12_gram20_run0 : Option (Grid 12) := box30336_12_gram20_run0Rows.map Grid.ofRows
private theorem box30336_12_gram20_run0_eq : (box30336_12_gram19_left.bind (run row30336Orientation.signs 14 0xa17492a8b1a571b4ba74987498a7b48782a691a471a4a694a974a874)) = box30336_12_gram20_run0 := by decide +kernel

private theorem box30336_12_gram20_run : box30336_12_gram19_left.bind (run row30336Orientation.signs 14 0xa17492a8b1a571b4ba74987498a7b48782a691a471a4a694a974a874) = box30336_12_gram20_run0 :=
  box30336_12_gram20_run0_eq

private def box30336_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram20_run0 0 0 7 8 (81929460027094) false).map Grid.toRows)
private def box30336_12_gram20_left : Option (Grid 12) := box30336_12_gram20_leftRows.map Grid.ofRows
private theorem box30336_12_gram20_left_eq : splitChild? row30336Orientation.signs box30336_12_gram20_run0 0 0 7 8 (81929460027094) false = box30336_12_gram20_left := by decide +kernel

private def box30336_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram20_run0 0 0 7 8 (81929460027094) true).map Grid.toRows)
private def box30336_12_gram20_right : Option (Grid 12) := box30336_12_gram20_rightRows.map Grid.ofRows
private theorem box30336_12_gram20_right_eq : splitChild? row30336Orientation.signs box30336_12_gram20_run0 0 0 7 8 (81929460027094) true = box30336_12_gram20_right := by decide +kernel

private def box30336_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram20_left.bind (run row30336Orientation.signs 25 0x432121303120321032a8219831b7829642969286b1a592a382a3321021a86498a3b731b7ba87938743878296a87498748174))).map Grid.toRows)
private def box30336_12_gram21_run0 : Option (Grid 12) := box30336_12_gram21_run0Rows.map Grid.ofRows
private theorem box30336_12_gram21_run0_eq : (box30336_12_gram20_left.bind (run row30336Orientation.signs 25 0x432121303120321032a8219831b7829642969286b1a592a382a3321021a86498a3b731b7ba87938743878296a87498748174)) = box30336_12_gram21_run0 := by decide +kernel

private theorem box30336_12_gram21_run : box30336_12_gram20_left.bind (run row30336Orientation.signs 25 0x432121303120321032a8219831b7829642969286b1a592a382a3321021a86498a3b731b7ba87938743878296a87498748174) = box30336_12_gram21_run0 :=
  box30336_12_gram21_run0_eq

def box30336_12_gram21 : Tree 12 := .close 25 0x432121303120321032a8219831b7829642969286b1a592a382a3321021a86498a3b731b7ba87938743878296a87498748174
private theorem box30336_12_gram21_checked : box30336_12_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box30336_12_gram21_run (by decide +kernel)

private def box30336_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram20_right.bind (run row30336Orientation.signs 32 0x42a992a8a29892a782a642969286a2b582a3b273b291729142712130321072a832a8829621969286617482a36172a63276912130321092a872a832a88296217482a3617242712130321092a872a832a821a882964296928682a3321092a821a882966184a174817482a3321063a892a821a831b782a6b1a591b471b4a6947694a3b7b9a7ba87a687b4876487b387a87498748174))).map Grid.toRows)
private def box30336_12_gram22_run0 : Option (Grid 12) := box30336_12_gram22_run0Rows.map Grid.ofRows
private theorem box30336_12_gram22_run0_eq : (box30336_12_gram20_right.bind (run row30336Orientation.signs 32 0x42a992a8a29892a782a642969286a2b582a3b273b291729142712130321072a832a8829621969286617482a36172a63276912130321092a872a832a88296217482a3617242712130321092a872a832a821a882964296928682a3321092a821a882966184a174817482a3321063a892a821a831b782a6b1a591b471b4a6947694a3b7b9a7ba87a687b4876487b387a87498748174)) = box30336_12_gram22_run0 := by decide +kernel

private def box30336_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram22_run0.bind (run row30336Orientation.signs 32 0x42a992a8a29892a782a642969286a2b582a3b273b291729142712130321072a832a8829621969286617482a36172a63276912130321092a872a832a88296217482a3617242712130321092a872a832a821a88296))).map Grid.toRows)
private def box30336_12_gram22_run32 : Option (Grid 12) := box30336_12_gram22_run32Rows.map Grid.ofRows
private theorem box30336_12_gram22_run32_eq : (box30336_12_gram22_run0.bind (run row30336Orientation.signs 32 0x42a992a8a29892a782a642969286a2b582a3b273b291729142712130321072a832a8829621969286617482a36172a63276912130321092a872a832a88296217482a3617242712130321092a872a832a821a88296)) = box30336_12_gram22_run32 := by decide +kernel

private def box30336_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram22_run32.bind (run row30336Orientation.signs 10 0x42a992a8a29892a782a642969286a2b582a3b273))).map Grid.toRows)
private def box30336_12_gram22_run64 : Option (Grid 12) := box30336_12_gram22_run64Rows.map Grid.ofRows
private theorem box30336_12_gram22_run64_eq : (box30336_12_gram22_run32.bind (run row30336Orientation.signs 10 0x42a992a8a29892a782a642969286a2b582a3b273)) = box30336_12_gram22_run64 := by decide +kernel

private theorem box30336_12_gram22_run : box30336_12_gram20_right.bind (run row30336Orientation.signs 74 0x42a992a8a29892a782a642969286a2b582a3b273b291729142712130321072a832a8829621969286617482a36172a63276912130321092a872a832a88296217482a3617242712130321092a872a832a821a882964296928682a3321092a821a882966184a174817482a3321063a892a821a831b782a6b1a591b471b4a6947694a3b7b9a7ba87a687b4876487b387a87498748174) = box30336_12_gram22_run64 :=
  run_from_eq row30336Orientation.signs 32 42 0x42a992a8a29892a782a642969286a2b582a3b273b291729142712130321072a832a8829621969286617482a36172a63276912130321092a872a832a88296217482a3617242712130321092a872a832a821a882964296928682a3321092a821a882966184a174817482a3321063a892a821a831b782a6b1a591b471b4a6947694a3b7b9a7ba87a687b4876487b387a87498748174 box30336_12_gram22_run0_eq (run_from_eq row30336Orientation.signs 32 10 0x42a992a8a29892a782a642969286a2b582a3b273b291729142712130321072a832a8829621969286617482a36172a63276912130321092a872a832a88296217482a3617242712130321092a872a832a821a88296 box30336_12_gram22_run32_eq (box30336_12_gram22_run64_eq))

def box30336_12_gram22 : Tree 12 := .close 74 0x42a992a8a29892a782a642969286a2b582a3b273b291729142712130321072a832a8829621969286617482a36172a63276912130321092a872a832a88296217482a3617242712130321092a872a832a821a882964296928682a3321092a821a882966184a174817482a3321063a892a821a831b782a6b1a591b471b4a6947694a3b7b9a7ba87a687b4876487b387a87498748174
private theorem box30336_12_gram22_checked : box30336_12_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box30336_12_gram22_run (by decide +kernel)

def box30336_12_gram20 : Tree 12 := .split 14 0xa17492a8b1a571b4ba74987498a7b48782a691a471a4a694a974a874 7 8 (81929460027094) box30336_12_gram21 box30336_12_gram22
private theorem box30336_12_gram20_checked : box30336_12_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box30336_12_gram20_run box30336_12_gram20_left_eq box30336_12_gram20_right_eq box30336_12_gram21_checked box30336_12_gram22_checked

private def box30336_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram19_right.bind (run row30336Orientation.signs 17 0xa17492a882a6b1a571b4a894ba74987482a3a3b798a7ba87b48771a4ba94a974a874))).map Grid.toRows)
private def box30336_12_gram23_run0 : Option (Grid 12) := box30336_12_gram23_run0Rows.map Grid.ofRows
private theorem box30336_12_gram23_run0_eq : (box30336_12_gram19_right.bind (run row30336Orientation.signs 17 0xa17492a882a6b1a571b4a894ba74987482a3a3b798a7ba87b48771a4ba94a974a874)) = box30336_12_gram23_run0 := by decide +kernel

private theorem box30336_12_gram23_run : box30336_12_gram19_right.bind (run row30336Orientation.signs 17 0xa17492a882a6b1a571b4a894ba74987482a3a3b798a7ba87b48771a4ba94a974a874) = box30336_12_gram23_run0 :=
  box30336_12_gram23_run0_eq

private def box30336_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram23_run0 0 0 7 8 (81929460027094) false).map Grid.toRows)
private def box30336_12_gram23_left : Option (Grid 12) := box30336_12_gram23_leftRows.map Grid.ofRows
private theorem box30336_12_gram23_left_eq : splitChild? row30336Orientation.signs box30336_12_gram23_run0 0 0 7 8 (81929460027094) false = box30336_12_gram23_left := by decide +kernel

private def box30336_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram23_run0 0 0 7 8 (81929460027094) true).map Grid.toRows)
private def box30336_12_gram23_right : Option (Grid 12) := box30336_12_gram23_rightRows.map Grid.ofRows
private theorem box30336_12_gram23_right_eq : splitChild? row30336Orientation.signs box30336_12_gram23_run0 0 0 7 8 (81929460027094) true = box30336_12_gram23_right := by decide +kernel

private def box30336_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram23_left.bind (run row30336Orientation.signs 32 0x2198829692869284817482a3718381a2427121303120321072a842a832a821a831b78296b1a571b492a3321021a8a3b731b7ba87b48793878296a89498748174))).map Grid.toRows)
private def box30336_12_gram24_run0 : Option (Grid 12) := box30336_12_gram24_run0Rows.map Grid.ofRows
private theorem box30336_12_gram24_run0_eq : (box30336_12_gram23_left.bind (run row30336Orientation.signs 32 0x2198829692869284817482a3718381a2427121303120321072a842a832a821a831b78296b1a571b492a3321021a8a3b731b7ba87b48793878296a89498748174)) = box30336_12_gram24_run0 := by decide +kernel

private theorem box30336_12_gram24_run : box30336_12_gram23_left.bind (run row30336Orientation.signs 32 0x2198829692869284817482a3718381a2427121303120321072a842a832a821a831b78296b1a571b492a3321021a8a3b731b7ba87b48793878296a89498748174) = box30336_12_gram24_run0 :=
  box30336_12_gram24_run0_eq

def box30336_12_gram24 : Tree 12 := .close 32 0x2198829692869284817482a3718381a2427121303120321072a842a832a821a831b78296b1a571b492a3321021a8a3b731b7ba87b48793878296a89498748174
private theorem box30336_12_gram24_checked : box30336_12_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box30336_12_gram24_run (by decide +kernel)

private def box30336_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram23_right.bind (run row30336Orientation.signs 32 0x82a99286a2b5b27482a3b2912130321072a832a8219882964296928692a382a3321032a821a88296a174817492a3321032a821a831b782a6b1a591b471b4a6946498a3b7b9a7ba87b487b3879387a87498748174))).map Grid.toRows)
private def box30336_12_gram25_run0 : Option (Grid 12) := box30336_12_gram25_run0Rows.map Grid.ofRows
private theorem box30336_12_gram25_run0_eq : (box30336_12_gram23_right.bind (run row30336Orientation.signs 32 0x82a99286a2b5b27482a3b2912130321072a832a8219882964296928692a382a3321032a821a88296a174817492a3321032a821a831b782a6b1a591b471b4a6946498a3b7b9a7ba87b487b3879387a87498748174)) = box30336_12_gram25_run0 := by decide +kernel

private def box30336_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram25_run0.bind (run row30336Orientation.signs 10 0x82a99286a2b5b27482a3b2912130321072a832a8))).map Grid.toRows)
private def box30336_12_gram25_run32 : Option (Grid 12) := box30336_12_gram25_run32Rows.map Grid.ofRows
private theorem box30336_12_gram25_run32_eq : (box30336_12_gram25_run0.bind (run row30336Orientation.signs 10 0x82a99286a2b5b27482a3b2912130321072a832a8)) = box30336_12_gram25_run32 := by decide +kernel

private theorem box30336_12_gram25_run : box30336_12_gram23_right.bind (run row30336Orientation.signs 42 0x82a99286a2b5b27482a3b2912130321072a832a8219882964296928692a382a3321032a821a88296a174817492a3321032a821a831b782a6b1a591b471b4a6946498a3b7b9a7ba87b487b3879387a87498748174) = box30336_12_gram25_run32 :=
  run_from_eq row30336Orientation.signs 32 10 0x82a99286a2b5b27482a3b2912130321072a832a8219882964296928692a382a3321032a821a88296a174817492a3321032a821a831b782a6b1a591b471b4a6946498a3b7b9a7ba87b487b3879387a87498748174 box30336_12_gram25_run0_eq (box30336_12_gram25_run32_eq)

def box30336_12_gram25 : Tree 12 := .close 42 0x82a99286a2b5b27482a3b2912130321072a832a8219882964296928692a382a3321032a821a88296a174817492a3321032a821a831b782a6b1a591b471b4a6946498a3b7b9a7ba87b487b3879387a87498748174
private theorem box30336_12_gram25_checked : box30336_12_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box30336_12_gram25_run (by decide +kernel)

def box30336_12_gram23 : Tree 12 := .split 17 0xa17492a882a6b1a571b4a894ba74987482a3a3b798a7ba87b48771a4ba94a974a874 7 8 (81929460027094) box30336_12_gram24 box30336_12_gram25
private theorem box30336_12_gram23_checked : box30336_12_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box30336_12_gram23_run box30336_12_gram23_left_eq box30336_12_gram23_right_eq box30336_12_gram24_checked box30336_12_gram25_checked

def box30336_12_gram19 : Tree 12 := .split 3 0xba94a687b387 4 7 (-81929460027095) box30336_12_gram20 box30336_12_gram23
private theorem box30336_12_gram19_checked : box30336_12_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box30336_12_gram19_run box30336_12_gram19_left_eq box30336_12_gram19_right_eq box30336_12_gram20_checked box30336_12_gram23_checked

private def box30336_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram18_right.bind (run row30336Orientation.signs 3 0xa69472a86487))).map Grid.toRows)
private def box30336_12_gram26_run0 : Option (Grid 12) := box30336_12_gram26_run0Rows.map Grid.ofRows
private theorem box30336_12_gram26_run0_eq : (box30336_12_gram18_right.bind (run row30336Orientation.signs 3 0xa69472a86487)) = box30336_12_gram26_run0 := by decide +kernel

private theorem box30336_12_gram26_run : box30336_12_gram18_right.bind (run row30336Orientation.signs 3 0xa69472a86487) = box30336_12_gram26_run0 :=
  box30336_12_gram26_run0_eq

private def box30336_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram26_run0 0 0 4 7 (-81929460027095) false).map Grid.toRows)
private def box30336_12_gram26_left : Option (Grid 12) := box30336_12_gram26_leftRows.map Grid.ofRows
private theorem box30336_12_gram26_left_eq : splitChild? row30336Orientation.signs box30336_12_gram26_run0 0 0 4 7 (-81929460027095) false = box30336_12_gram26_left := by decide +kernel

private def box30336_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram26_run0 0 0 4 7 (-81929460027095) true).map Grid.toRows)
private def box30336_12_gram26_right : Option (Grid 12) := box30336_12_gram26_rightRows.map Grid.ofRows
private theorem box30336_12_gram26_right_eq : splitChild? row30336Orientation.signs box30336_12_gram26_run0 0 0 4 7 (-81929460027095) true = box30336_12_gram26_right := by decide +kernel

private def box30336_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram26_left.bind (run row30336Orientation.signs 16 0x617482a6b1a571b4a69476946184ba74a1748174b471648791a471a4ba94a974))).map Grid.toRows)
private def box30336_12_gram27_run0 : Option (Grid 12) := box30336_12_gram27_run0Rows.map Grid.ofRows
private theorem box30336_12_gram27_run0_eq : (box30336_12_gram26_left.bind (run row30336Orientation.signs 16 0x617482a6b1a571b4a69476946184ba74a1748174b471648791a471a4ba94a974)) = box30336_12_gram27_run0 := by decide +kernel

private theorem box30336_12_gram27_run : box30336_12_gram26_left.bind (run row30336Orientation.signs 16 0x617482a6b1a571b4a69476946184ba74a1748174b471648791a471a4ba94a974) = box30336_12_gram27_run0 :=
  box30336_12_gram27_run0_eq

private def box30336_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram27_run0 0 0 7 8 (104065979444148) false).map Grid.toRows)
private def box30336_12_gram27_left : Option (Grid 12) := box30336_12_gram27_leftRows.map Grid.ofRows
private theorem box30336_12_gram27_left_eq : splitChild? row30336Orientation.signs box30336_12_gram27_run0 0 0 7 8 (104065979444148) false = box30336_12_gram27_left := by decide +kernel

private def box30336_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram27_run0 0 0 7 8 (104065979444148) true).map Grid.toRows)
private def box30336_12_gram27_right : Option (Grid 12) := box30336_12_gram27_rightRows.map Grid.ofRows
private theorem box30336_12_gram27_right_eq : splitChild? row30336Orientation.signs box30336_12_gram27_run0 0 0 7 8 (104065979444148) true = box30336_12_gram27_right := by decide +kernel

private def box30336_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram27_left.bind (run row30336Orientation.signs 32 0x632161203120321063b8b6a732a6217621a560a37283a263a6326032b6917691a05150212130321063b872a8b6a782a632a62176728372636172a632b69176913210217682a3726361722130321072a882a632a621767263a632321063b82176a174617472a3b691321072a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387))).map Grid.toRows)
private def box30336_12_gram28_run0 : Option (Grid 12) := box30336_12_gram28_run0Rows.map Grid.ofRows
private theorem box30336_12_gram28_run0_eq : (box30336_12_gram27_left.bind (run row30336Orientation.signs 32 0x632161203120321063b8b6a732a6217621a560a37283a263a6326032b6917691a05150212130321063b872a8b6a782a632a62176728372636172a632b69176913210217682a3726361722130321072a882a632a621767263a632321063b82176a174617472a3b691321072a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387)) = box30336_12_gram28_run0 := by decide +kernel

private def box30336_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram28_run0.bind (run row30336Orientation.signs 32 0x632161203120321063b8b6a732a6217621a560a37283a263a6326032b6917691a05150212130321063b872a8b6a782a632a62176728372636172a632b69176913210217682a372636172))).map Grid.toRows)
private def box30336_12_gram28_run32 : Option (Grid 12) := box30336_12_gram28_run32Rows.map Grid.ofRows
private theorem box30336_12_gram28_run32_eq : (box30336_12_gram28_run0.bind (run row30336Orientation.signs 32 0x632161203120321063b8b6a732a6217621a560a37283a263a6326032b6917691a05150212130321063b872a8b6a782a632a62176728372636172a632b69176913210217682a372636172)) = box30336_12_gram28_run32 := by decide +kernel

private def box30336_12_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram28_run32.bind (run row30336Orientation.signs 5 0x632161203120321063b8))).map Grid.toRows)
private def box30336_12_gram28_run64 : Option (Grid 12) := box30336_12_gram28_run64Rows.map Grid.ofRows
private theorem box30336_12_gram28_run64_eq : (box30336_12_gram28_run32.bind (run row30336Orientation.signs 5 0x632161203120321063b8)) = box30336_12_gram28_run64 := by decide +kernel

private theorem box30336_12_gram28_run : box30336_12_gram27_left.bind (run row30336Orientation.signs 69 0x632161203120321063b8b6a732a6217621a560a37283a263a6326032b6917691a05150212130321063b872a8b6a782a632a62176728372636172a632b69176913210217682a3726361722130321072a882a632a621767263a632321063b82176a174617472a3b691321072a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387) = box30336_12_gram28_run64 :=
  run_from_eq row30336Orientation.signs 32 37 0x632161203120321063b8b6a732a6217621a560a37283a263a6326032b6917691a05150212130321063b872a8b6a782a632a62176728372636172a632b69176913210217682a3726361722130321072a882a632a621767263a632321063b82176a174617472a3b691321072a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387 box30336_12_gram28_run0_eq (run_from_eq row30336Orientation.signs 32 5 0x632161203120321063b8b6a732a6217621a560a37283a263a6326032b6917691a05150212130321063b872a8b6a782a632a62176728372636172a632b69176913210217682a372636172 box30336_12_gram28_run32_eq (box30336_12_gram28_run64_eq))

def box30336_12_gram28 : Tree 12 := .close 69 0x632161203120321063b8b6a732a6217621a560a37283a263a6326032b6917691a05150212130321063b872a8b6a782a632a62176728372636172a632b69176913210217682a3726361722130321072a882a632a621767263a632321063b82176a174617472a3b691321072a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387
private theorem box30336_12_gram28_checked : box30336_12_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box30336_12_gram28_run (by decide +kernel)

private def box30336_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram27_right.bind (run row30336Orientation.signs 30 0x432121303120321031b732a6437642762176b1a5a6947694618442a37263321063b8a3b743b731b7b6a7ba87a6876487b38772862176768461848174))).map Grid.toRows)
private def box30336_12_gram29_run0 : Option (Grid 12) := box30336_12_gram29_run0Rows.map Grid.ofRows
private theorem box30336_12_gram29_run0_eq : (box30336_12_gram27_right.bind (run row30336Orientation.signs 30 0x432121303120321031b732a6437642762176b1a5a6947694618442a37263321063b8a3b743b731b7b6a7ba87a6876487b38772862176768461848174)) = box30336_12_gram29_run0 := by decide +kernel

private theorem box30336_12_gram29_run : box30336_12_gram27_right.bind (run row30336Orientation.signs 30 0x432121303120321031b732a6437642762176b1a5a6947694618442a37263321063b8a3b743b731b7b6a7ba87a6876487b38772862176768461848174) = box30336_12_gram29_run0 :=
  box30336_12_gram29_run0_eq

def box30336_12_gram29 : Tree 12 := .close 30 0x432121303120321031b732a6437642762176b1a5a6947694618442a37263321063b8a3b743b731b7b6a7ba87a6876487b38772862176768461848174
private theorem box30336_12_gram29_checked : box30336_12_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box30336_12_gram29_run (by decide +kernel)

def box30336_12_gram27 : Tree 12 := .split 16 0x617482a6b1a571b4a69476946184ba74a1748174b471648791a471a4ba94a974 7 8 (104065979444148) box30336_12_gram28 box30336_12_gram29
private theorem box30336_12_gram27_checked : box30336_12_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box30336_12_gram27_run box30336_12_gram27_left_eq box30336_12_gram27_right_eq box30336_12_gram28_checked box30336_12_gram29_checked

private def box30336_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram26_right.bind (run row30336Orientation.signs 5 0x618471a4ba94a974a174))).map Grid.toRows)
private def box30336_12_gram30_run0 : Option (Grid 12) := box30336_12_gram30_run0Rows.map Grid.ofRows
private theorem box30336_12_gram30_run0_eq : (box30336_12_gram26_right.bind (run row30336Orientation.signs 5 0x618471a4ba94a974a174)) = box30336_12_gram30_run0 := by decide +kernel

private theorem box30336_12_gram30_run : box30336_12_gram26_right.bind (run row30336Orientation.signs 5 0x618471a4ba94a974a174) = box30336_12_gram30_run0 :=
  box30336_12_gram30_run0_eq

private def box30336_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram30_run0 0 0 7 8 (104065979444148) false).map Grid.toRows)
private def box30336_12_gram30_left : Option (Grid 12) := box30336_12_gram30_leftRows.map Grid.ofRows
private theorem box30336_12_gram30_left_eq : splitChild? row30336Orientation.signs box30336_12_gram30_run0 0 0 7 8 (104065979444148) false = box30336_12_gram30_left := by decide +kernel

private def box30336_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram30_run0 0 0 7 8 (104065979444148) true).map Grid.toRows)
private def box30336_12_gram30_right : Option (Grid 12) := box30336_12_gram30_rightRows.map Grid.ofRows
private theorem box30336_12_gram30_right_eq : splitChild? row30336Orientation.signs box30336_12_gram30_run0 0 0 7 8 (104065979444148) true = box30336_12_gram30_right := by decide +kernel

private def box30336_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram30_left.bind (run row30336Orientation.signs 32 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3a632b691321092a872a842969286217682a36172321092a872a8217482a34271321072a842969286217682a3321092a872a8217682a3321072a8217682a3321072a8217682a3321072a82176a174617482a32130321032a831b782a62176b1a591b471b49874617476a863a872a8a3b7b9a798a7ba87a687b487b38782a6a874))).map Grid.toRows)
private def box30336_12_gram31_run0 : Option (Grid 12) := box30336_12_gram31_run0Rows.map Grid.ofRows
private theorem box30336_12_gram31_run0_eq : (box30336_12_gram30_left.bind (run row30336Orientation.signs 32 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3a632b691321092a872a842969286217682a36172321092a872a8217482a34271321072a842969286217682a3321092a872a8217682a3321072a8217682a3321072a8217682a3321072a82176a174617482a32130321032a831b782a62176b1a591b471b49874617476a863a872a8a3b7b9a798a7ba87a687b487b38782a6a874)) = box30336_12_gram31_run0 := by decide +kernel

private def box30336_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram31_run0.bind (run row30336Orientation.signs 32 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3a632b691321092a872a842969286217682a36172321092a872a8217482a34271321072a842969286217682a3321092a872a8217682a3321072a8217682a33210))).map Grid.toRows)
private def box30336_12_gram31_run32 : Option (Grid 12) := box30336_12_gram31_run32Rows.map Grid.ofRows
private theorem box30336_12_gram31_run32_eq : (box30336_12_gram31_run0.bind (run row30336Orientation.signs 32 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3a632b691321092a872a842969286217682a36172321092a872a8217482a34271321072a842969286217682a3321092a872a8217682a3321072a8217682a33210)) = box30336_12_gram31_run32 := by decide +kernel

private def box30336_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram31_run32.bind (run row30336Orientation.signs 31 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3))).map Grid.toRows)
private def box30336_12_gram31_run64 : Option (Grid 12) := box30336_12_gram31_run64Rows.map Grid.ofRows
private theorem box30336_12_gram31_run64_eq : (box30336_12_gram31_run32.bind (run row30336Orientation.signs 31 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3)) = box30336_12_gram31_run64 := by decide +kernel

private theorem box30336_12_gram31_run : box30336_12_gram30_left.bind (run row30336Orientation.signs 95 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3a632b691321092a872a842969286217682a36172321092a872a8217482a34271321072a842969286217682a3321092a872a8217682a3321072a8217682a3321072a8217682a3321072a82176a174617482a32130321032a831b782a62176b1a591b471b49874617476a863a872a8a3b7b9a798a7ba87a687b487b38782a6a874) = box30336_12_gram31_run64 :=
  run_from_eq row30336Orientation.signs 32 63 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3a632b691321092a872a842969286217682a36172321092a872a8217482a34271321072a842969286217682a3321092a872a8217682a3321072a8217682a3321072a8217682a3321072a82176a174617482a32130321032a831b782a62176b1a591b471b49874617476a863a872a8a3b7b9a798a7ba87a687b487b38782a6a874 box30336_12_gram31_run0_eq (run_from_eq row30336Orientation.signs 32 31 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3a632b691321092a872a842969286217682a36172321092a872a8217482a34271321072a842969286217682a3321092a872a8217682a3321072a8217682a33210 box30336_12_gram31_run32_eq (box30336_12_gram31_run64_eq))

def box30336_12_gram31 : Tree 12 := .close 95 0x21a52174a263729121303120321063a872a832a882a642969286a2b5217482a3a632b2912130321063b892a872a832a8b698b6a782a642969286217482a3a632b691321092a872a842969286217682a36172321092a872a8217482a34271321072a842969286217682a3321092a872a8217682a3321072a8217682a3321072a8217682a3321072a82176a174617482a32130321032a831b782a62176b1a591b471b49874617476a863a872a8a3b7b9a798a7ba87a687b487b38782a6a874
private theorem box30336_12_gram31_checked : box30336_12_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box30336_12_gram31_run (by decide +kernel)

private def box30336_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram30_right.bind (run row30336Orientation.signs 32 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a051502132a02130612063b832a6217660a37263a06360a25062a632b691a051502132a02130612063b832a62176b6a365a360a3b6737263a0636032a05150212130321063b832a62176b6a3b6737263213063b853b732a6a1746174b6a375ba63b8a3b731b7b9a7b6a7b1a591b471b4a6947694ba7475a872a8ba87a687b4876487b387))).map Grid.toRows)
private def box30336_12_gram32_run0 : Option (Grid 12) := box30336_12_gram32_run0Rows.map Grid.ofRows
private theorem box30336_12_gram32_run0_eq : (box30336_12_gram30_right.bind (run row30336Orientation.signs 32 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a051502132a02130612063b832a6217660a37263a06360a25062a632b691a051502132a02130612063b832a62176b6a365a360a3b6737263a0636032a05150212130321063b832a62176b6a3b6737263213063b853b732a6a1746174b6a375ba63b8a3b731b7b9a7b6a7b1a591b471b4a6947694ba7475a872a8ba87a687b4876487b387)) = box30336_12_gram32_run0 := by decide +kernel

private def box30336_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram32_run0.bind (run row30336Orientation.signs 32 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a051502132a02130612063b832a6217660a37263a06360a25062a632b691a051502132a02130612063b832a62176b6a365a360a3b6737263a0636032a051502121303210))).map Grid.toRows)
private def box30336_12_gram32_run32 : Option (Grid 12) := box30336_12_gram32_run32Rows.map Grid.ofRows
private theorem box30336_12_gram32_run32_eq : (box30336_12_gram32_run0.bind (run row30336Orientation.signs 32 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a051502132a02130612063b832a6217660a37263a06360a25062a632b691a051502132a02130612063b832a62176b6a365a360a3b6737263a0636032a051502121303210)) = box30336_12_gram32_run32 := by decide +kernel

private def box30336_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram32_run32.bind (run row30336Orientation.signs 24 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a0515021))).map Grid.toRows)
private def box30336_12_gram32_run64 : Option (Grid 12) := box30336_12_gram32_run64Rows.map Grid.ofRows
private theorem box30336_12_gram32_run64_eq : (box30336_12_gram32_run32.bind (run row30336Orientation.signs 24 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a0515021)) = box30336_12_gram32_run64 := by decide +kernel

private theorem box30336_12_gram32_run : box30336_12_gram30_right.bind (run row30336Orientation.signs 88 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a051502132a02130612063b832a6217660a37263a06360a25062a632b691a051502132a02130612063b832a62176b6a365a360a3b6737263a0636032a05150212130321063b832a62176b6a3b6737263213063b853b732a6a1746174b6a375ba63b8a3b731b7b9a7b6a7b1a591b471b4a6947694ba7475a872a8ba87a687b4876487b387) = box30336_12_gram32_run64 :=
  run_from_eq row30336Orientation.signs 32 56 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a051502132a02130612063b832a6217660a37263a06360a25062a632b691a051502132a02130612063b832a62176b6a365a360a3b6737263a0636032a05150212130321063b832a62176b6a3b6737263213063b853b732a6a1746174b6a375ba63b8a3b731b7b9a7b6a7b1a591b471b4a6947694ba7475a872a8ba87a687b4876487b387 box30336_12_gram32_run0_eq (run_from_eq row30336Orientation.signs 32 24 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a051502132a02130612063b832a6217660a37263a06360a25062a632b691a051502132a02130612063b832a62176b6a365a360a3b6737263a0636032a051502121303210 box30336_12_gram32_run32_eq (box30336_12_gram32_run64_eq))

def box30336_12_gram32 : Tree 12 := .close 88 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b832a6a2b565a3b2a360a3a263a06360a2b691b671a051502132a02130612063b832a6217660a37263a06360a25062a632b691a051502132a02130612063b832a62176b6a365a360a3b6737263a0636032a05150212130321063b832a62176b6a3b6737263213063b853b732a6a1746174b6a375ba63b8a3b731b7b9a7b6a7b1a591b471b4a6947694ba7475a872a8ba87a687b4876487b387
private theorem box30336_12_gram32_checked : box30336_12_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box30336_12_gram32_run (by decide +kernel)

def box30336_12_gram30 : Tree 12 := .split 5 0x618471a4ba94a974a174 7 8 (104065979444148) box30336_12_gram31 box30336_12_gram32
private theorem box30336_12_gram30_checked : box30336_12_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box30336_12_gram30_run box30336_12_gram30_left_eq box30336_12_gram30_right_eq box30336_12_gram31_checked box30336_12_gram32_checked

def box30336_12_gram26 : Tree 12 := .split 3 0xa69472a86487 4 7 (-81929460027095) box30336_12_gram27 box30336_12_gram30
private theorem box30336_12_gram26_checked : box30336_12_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box30336_12_gram26_run box30336_12_gram26_left_eq box30336_12_gram26_right_eq box30336_12_gram27_checked box30336_12_gram30_checked

def box30336_12_gram18 : Tree 12 := .split 2 0x71a4a974 7 8 (92997719735621) box30336_12_gram19 box30336_12_gram26
private theorem box30336_12_gram18_checked : box30336_12_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_12_gram18_run box30336_12_gram18_left_eq box30336_12_gram18_right_eq box30336_12_gram19_checked box30336_12_gram26_checked

def box30336_12_gram10 : Tree 12 := .split 2 0xa6946487 4 7 (-92997719735622) box30336_12_gram11 box30336_12_gram18
private theorem box30336_12_gram10_checked : box30336_12_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_12_gram10_run box30336_12_gram10_left_eq box30336_12_gram10_right_eq box30336_12_gram11_checked box30336_12_gram18_checked

def box30336_12_gram8 : Tree 12 := .split 3 0xa19771b4a974 7 8 (70861200318567) box30336_12_gram9 box30336_12_gram10
private theorem box30336_12_gram8_checked : box30336_12_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box30336_12_gram8_run box30336_12_gram8_left_eq box30336_12_gram8_right_eq box30336_12_gram9_checked box30336_12_gram10_checked

private def box30336_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram7_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974))).map Grid.toRows)
private def box30336_12_gram33_run0 : Option (Grid 12) := box30336_12_gram33_run0Rows.map Grid.ofRows
private theorem box30336_12_gram33_run0_eq : (box30336_12_gram7_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974)) = box30336_12_gram33_run0 := by decide +kernel

private theorem box30336_12_gram33_run : box30336_12_gram7_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974) = box30336_12_gram33_run0 :=
  box30336_12_gram33_run0_eq

def box30336_12_gram33 : Tree 12 := .close 5 0xa97474a9a97474a9a974
private theorem box30336_12_gram33_checked : box30336_12_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30336_12_gram33_run (by decide +kernel)

def box30336_12_gram7 : Tree 12 := .split 0 0x0 4 7 (-70861200318567) box30336_12_gram8 box30336_12_gram33
theorem box30336_12_gram7_checked : box30336_12_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box30336_12_gram7_run box30336_12_gram7_left_eq box30336_12_gram7_right_eq box30336_12_gram8_checked box30336_12_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
