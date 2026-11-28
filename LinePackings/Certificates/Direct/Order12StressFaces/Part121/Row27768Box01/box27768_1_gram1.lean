module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box01.Bounds

/-! # Gram checks for row 27768 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_1_gram1_run : box27768_1_gram0_left.bind (run row27768Orientation.signs 0 0x0) = box27768_1_gram0_left :=
  run_from_zero row27768Orientation.signs 0 box27768_1_gram0_left

private def box27768_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram0_left 0 0 1 2 (81845625570824) false).map Grid.toRows)
private def box27768_1_gram1_left : Option (Grid 12) := box27768_1_gram1_leftRows.map Grid.ofRows
private theorem box27768_1_gram1_left_eq : splitChild? row27768Orientation.signs box27768_1_gram0_left 0 0 1 2 (81845625570824) false = box27768_1_gram1_left := by decide +kernel

private def box27768_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram0_left 0 0 1 2 (81845625570824) true).map Grid.toRows)
private def box27768_1_gram1_right : Option (Grid 12) := box27768_1_gram1_rightRows.map Grid.ofRows
private theorem box27768_1_gram1_right_eq : splitChild? row27768Orientation.signs box27768_1_gram0_left 0 0 1 2 (81845625570824) true = box27768_1_gram1_right := by decide +kernel

private def box27768_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram1_left.bind (run row27768Orientation.signs 5 0x73a28271a32182a7a271))).map Grid.toRows)
private def box27768_1_gram2_run0 : Option (Grid 12) := box27768_1_gram2_run0Rows.map Grid.ofRows
private theorem box27768_1_gram2_run0_eq : (box27768_1_gram1_left.bind (run row27768Orientation.signs 5 0x73a28271a32182a7a271)) = box27768_1_gram2_run0 := by decide +kernel

private theorem box27768_1_gram2_run : box27768_1_gram1_left.bind (run row27768Orientation.signs 5 0x73a28271a32182a7a271) = box27768_1_gram2_run0 :=
  box27768_1_gram2_run0_eq

private def box27768_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram2_run0 0 0 0 5 (65744366799136) false).map Grid.toRows)
private def box27768_1_gram2_left : Option (Grid 12) := box27768_1_gram2_leftRows.map Grid.ofRows
private theorem box27768_1_gram2_left_eq : splitChild? row27768Orientation.signs box27768_1_gram2_run0 0 0 0 5 (65744366799136) false = box27768_1_gram2_left := by decide +kernel

private def box27768_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram2_run0 0 0 0 5 (65744366799136) true).map Grid.toRows)
private def box27768_1_gram2_right : Option (Grid 12) := box27768_1_gram2_rightRows.map Grid.ofRows
private theorem box27768_1_gram2_right_eq : splitChild? row27768Orientation.signs box27768_1_gram2_run0 0 0 0 5 (65744366799136) true = box27768_1_gram2_right := by decide +kernel

private def box27768_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram2_left.bind (run row27768Orientation.signs 32 0x863286b982b996b8638798b698a596a582a5a6858593a9838673925385a2a38273826372a952a352763287a1a27173219640954086b982b998a5b26471548593a983925390536372a952a352635298327532a27142314031a32173215321502132502150964095407354a98392539053a35260527642983243517521532150219650435092503250215095405210))).map Grid.toRows)
private def box27768_1_gram3_run0 : Option (Grid 12) := box27768_1_gram3_run0Rows.map Grid.ofRows
private theorem box27768_1_gram3_run0_eq : (box27768_1_gram2_left.bind (run row27768Orientation.signs 32 0x863286b982b996b8638798b698a596a582a5a6858593a9838673925385a2a38273826372a952a352763287a1a27173219640954086b982b998a5b26471548593a983925390536372a952a352635298327532a27142314031a32173215321502132502150964095407354a98392539053a35260527642983243517521532150219650435092503250215095405210)) = box27768_1_gram3_run0 := by decide +kernel

private def box27768_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram3_run0.bind (run row27768Orientation.signs 32 0x863286b982b996b8638798b698a596a582a5a6858593a9838673925385a2a38273826372a952a352763287a1a27173219640954086b982b998a5b26471548593a983925390536372a952a3526352))).map Grid.toRows)
private def box27768_1_gram3_run32 : Option (Grid 12) := box27768_1_gram3_run32Rows.map Grid.ofRows
private theorem box27768_1_gram3_run32_eq : (box27768_1_gram3_run0.bind (run row27768Orientation.signs 32 0x863286b982b996b8638798b698a596a582a5a6858593a9838673925385a2a38273826372a952a352763287a1a27173219640954086b982b998a5b26471548593a983925390536372a952a3526352)) = box27768_1_gram3_run32 := by decide +kernel

private def box27768_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram3_run32.bind (run row27768Orientation.signs 7 0x863286b982b996b8638798b698a5))).map Grid.toRows)
private def box27768_1_gram3_run64 : Option (Grid 12) := box27768_1_gram3_run64Rows.map Grid.ofRows
private theorem box27768_1_gram3_run64_eq : (box27768_1_gram3_run32.bind (run row27768Orientation.signs 7 0x863286b982b996b8638798b698a5)) = box27768_1_gram3_run64 := by decide +kernel

private theorem box27768_1_gram3_run : box27768_1_gram2_left.bind (run row27768Orientation.signs 71 0x863286b982b996b8638798b698a596a582a5a6858593a9838673925385a2a38273826372a952a352763287a1a27173219640954086b982b998a5b26471548593a983925390536372a952a352635298327532a27142314031a32173215321502132502150964095407354a98392539053a35260527642983243517521532150219650435092503250215095405210) = box27768_1_gram3_run64 :=
  run_from_eq row27768Orientation.signs 32 39 0x863286b982b996b8638798b698a596a582a5a6858593a9838673925385a2a38273826372a952a352763287a1a27173219640954086b982b998a5b26471548593a983925390536372a952a352635298327532a27142314031a32173215321502132502150964095407354a98392539053a35260527642983243517521532150219650435092503250215095405210 box27768_1_gram3_run0_eq (run_from_eq row27768Orientation.signs 32 7 0x863286b982b996b8638798b698a596a582a5a6858593a9838673925385a2a38273826372a952a352763287a1a27173219640954086b982b998a5b26471548593a983925390536372a952a3526352 box27768_1_gram3_run32_eq (box27768_1_gram3_run64_eq))

def box27768_1_gram3 : Tree 12 := .close 71 0x863286b982b996b8638798b698a596a582a5a6858593a9838673925385a2a38273826372a952a352763287a1a27173219640954086b982b998a5b26471548593a983925390536372a952a352635298327532a27142314031a32173215321502132502150964095407354a98392539053a35260527642983243517521532150219650435092503250215095405210
private theorem box27768_1_gram3_checked : box27768_1_gram3.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27768_1_gram3_run (by decide +kernel)

private def box27768_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram2_right.bind (run row27768Orientation.signs 5 0x73a24051a32143503250))).map Grid.toRows)
private def box27768_1_gram4_run0 : Option (Grid 12) := box27768_1_gram4_run0Rows.map Grid.ofRows
private theorem box27768_1_gram4_run0_eq : (box27768_1_gram2_right.bind (run row27768Orientation.signs 5 0x73a24051a32143503250)) = box27768_1_gram4_run0 := by decide +kernel

private theorem box27768_1_gram4_run : box27768_1_gram2_right.bind (run row27768Orientation.signs 5 0x73a24051a32143503250) = box27768_1_gram4_run0 :=
  box27768_1_gram4_run0_eq

private def box27768_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram4_run0 0 0 1 2 (48263179900232) false).map Grid.toRows)
private def box27768_1_gram4_left : Option (Grid 12) := box27768_1_gram4_leftRows.map Grid.ofRows
private theorem box27768_1_gram4_left_eq : splitChild? row27768Orientation.signs box27768_1_gram4_run0 0 0 1 2 (48263179900232) false = box27768_1_gram4_left := by decide +kernel

private def box27768_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram4_run0 0 0 1 2 (48263179900232) true).map Grid.toRows)
private def box27768_1_gram4_right : Option (Grid 12) := box27768_1_gram4_rightRows.map Grid.ofRows
private theorem box27768_1_gram4_right_eq : splitChild? row27768Orientation.signs box27768_1_gram4_run0 0 0 1 2 (48263179900232) true = box27768_1_gram4_right := by decide +kernel

private def box27768_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram4_left.bind (run row27768Orientation.signs 32 0x82b6b28582a1a271864086b996b898b6b586718485a281a284729640864096b882b6602184909840864061828472607270818021849082b6b2648593849390538672647260527642983282a1a27142514051532180215021925032505210))).map Grid.toRows)
private def box27768_1_gram5_run0 : Option (Grid 12) := box27768_1_gram5_run0Rows.map Grid.ofRows
private theorem box27768_1_gram5_run0_eq : (box27768_1_gram4_left.bind (run row27768Orientation.signs 32 0x82b6b28582a1a271864086b996b898b6b586718485a281a284729640864096b882b6602184909840864061828472607270818021849082b6b2648593849390538672647260527642983282a1a27142514051532180215021925032505210)) = box27768_1_gram5_run0 := by decide +kernel

private def box27768_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram5_run0.bind (run row27768Orientation.signs 15 0x82b6b28582a1a271864086b996b898b6b586718485a281a2847296408640))).map Grid.toRows)
private def box27768_1_gram5_run32 : Option (Grid 12) := box27768_1_gram5_run32Rows.map Grid.ofRows
private theorem box27768_1_gram5_run32_eq : (box27768_1_gram5_run0.bind (run row27768Orientation.signs 15 0x82b6b28582a1a271864086b996b898b6b586718485a281a2847296408640)) = box27768_1_gram5_run32 := by decide +kernel

private theorem box27768_1_gram5_run : box27768_1_gram4_left.bind (run row27768Orientation.signs 47 0x82b6b28582a1a271864086b996b898b6b586718485a281a284729640864096b882b6602184909840864061828472607270818021849082b6b2648593849390538672647260527642983282a1a27142514051532180215021925032505210) = box27768_1_gram5_run32 :=
  run_from_eq row27768Orientation.signs 32 15 0x82b6b28582a1a271864086b996b898b6b586718485a281a284729640864096b882b6602184909840864061828472607270818021849082b6b2648593849390538672647260527642983282a1a27142514051532180215021925032505210 box27768_1_gram5_run0_eq (box27768_1_gram5_run32_eq)

def box27768_1_gram5 : Tree 12 := .close 47 0x82b6b28582a1a271864086b996b898b6b586718485a281a284729640864096b882b6602184909840864061828472607270818021849082b6b2648593849390538672647260527642983282a1a27142514051532180215021925032505210
private theorem box27768_1_gram5_checked : box27768_1_gram5.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27768_1_gram5_run (by decide +kernel)

private def box27768_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram4_right.bind (run row27768Orientation.signs 3 0x708180323210))).map Grid.toRows)
private def box27768_1_gram6_run0 : Option (Grid 12) := box27768_1_gram6_run0Rows.map Grid.ofRows
private theorem box27768_1_gram6_run0_eq : (box27768_1_gram4_right.bind (run row27768Orientation.signs 3 0x708180323210)) = box27768_1_gram6_run0 := by decide +kernel

private theorem box27768_1_gram6_run : box27768_1_gram4_right.bind (run row27768Orientation.signs 3 0x708180323210) = box27768_1_gram6_run0 :=
  box27768_1_gram6_run0_eq

private def box27768_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram6_run0 0 0 0 5 (88874764824676) false).map Grid.toRows)
private def box27768_1_gram6_left : Option (Grid 12) := box27768_1_gram6_leftRows.map Grid.ofRows
private theorem box27768_1_gram6_left_eq : splitChild? row27768Orientation.signs box27768_1_gram6_run0 0 0 0 5 (88874764824676) false = box27768_1_gram6_left := by decide +kernel

private def box27768_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram6_run0 0 0 0 5 (88874764824676) true).map Grid.toRows)
private def box27768_1_gram6_right : Option (Grid 12) := box27768_1_gram6_rightRows.map Grid.ofRows
private theorem box27768_1_gram6_right_eq : splitChild? row27768Orientation.signs box27768_1_gram6_run0 0 0 0 5 (88874764824676) true = box27768_1_gram6_right := by decide +kernel

private def box27768_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram6_left.bind (run row27768Orientation.signs 32 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a170818271849096408640954082b96084915481939053607298328432803287a182717021849092509150954082b970848193905398328432803287a18271849092509150954082b9819390539832803287a18271925091509540915484938193905398329250915095409130b264925390536372764240514231a321732143503250954053105210))).map Grid.toRows)
private def box27768_1_gram7_run0 : Option (Grid 12) := box27768_1_gram7_run0Rows.map Grid.ofRows
private theorem box27768_1_gram7_run0_eq : (box27768_1_gram6_left.bind (run row27768Orientation.signs 32 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a170818271849096408640954082b96084915481939053607298328432803287a182717021849092509150954082b970848193905398328432803287a18271849092509150954082b9819390539832803287a18271925091509540915484938193905398329250915095409130b264925390536372764240514231a321732143503250954053105210)) = box27768_1_gram7_run0 := by decide +kernel

private def box27768_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram7_run0.bind (run row27768Orientation.signs 32 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a170818271849096408640954082b96084915481939053607298328432803287a182717021849092509150954082b970848193905398328432803287a18271849092509150954082b9))).map Grid.toRows)
private def box27768_1_gram7_run32 : Option (Grid 12) := box27768_1_gram7_run32Rows.map Grid.ofRows
private theorem box27768_1_gram7_run32_eq : (box27768_1_gram7_run0.bind (run row27768Orientation.signs 32 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a170818271849096408640954082b96084915481939053607298328432803287a182717021849092509150954082b970848193905398328432803287a18271849092509150954082b9)) = box27768_1_gram7_run32 := by decide +kernel

private def box27768_1_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram7_run32.bind (run row27768Orientation.signs 32 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a17081827184909640))).map Grid.toRows)
private def box27768_1_gram7_run64 : Option (Grid 12) := box27768_1_gram7_run64Rows.map Grid.ofRows
private theorem box27768_1_gram7_run64_eq : (box27768_1_gram7_run32.bind (run row27768Orientation.signs 32 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a17081827184909640)) = box27768_1_gram7_run64 := by decide +kernel

private def box27768_1_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram7_run64.bind (run row27768Orientation.signs 32 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b67084))).map Grid.toRows)
private def box27768_1_gram7_run96 : Option (Grid 12) := box27768_1_gram7_run96Rows.map Grid.ofRows
private theorem box27768_1_gram7_run96_eq : (box27768_1_gram7_run64.bind (run row27768Orientation.signs 32 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b67084)) = box27768_1_gram7_run96 := by decide +kernel

private def box27768_1_gram7_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram7_run96.bind (run row27768Orientation.signs 7 0x42767684763287a1738184909840))).map Grid.toRows)
private def box27768_1_gram7_run128 : Option (Grid 12) := box27768_1_gram7_run128Rows.map Grid.ofRows
private theorem box27768_1_gram7_run128_eq : (box27768_1_gram7_run96.bind (run row27768Orientation.signs 7 0x42767684763287a1738184909840)) = box27768_1_gram7_run128 := by decide +kernel

private theorem box27768_1_gram7_run : box27768_1_gram6_left.bind (run row27768Orientation.signs 135 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a170818271849096408640954082b96084915481939053607298328432803287a182717021849092509150954082b970848193905398328432803287a18271849092509150954082b9819390539832803287a18271925091509540915484938193905398329250915095409130b264925390536372764240514231a321732143503250954053105210) = box27768_1_gram7_run128 :=
  run_from_eq row27768Orientation.signs 32 103 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a170818271849096408640954082b96084915481939053607298328432803287a182717021849092509150954082b970848193905398328432803287a18271849092509150954082b9819390539832803287a18271925091509540915484938193905398329250915095409130b264925390536372764240514231a321732143503250954053105210 box27768_1_gram7_run0_eq (run_from_eq row27768Orientation.signs 32 71 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a170818271849096408640954082b96084915481939053607298328432803287a182717021849092509150954082b970848193905398328432803287a18271849092509150954082b9 box27768_1_gram7_run32_eq (run_from_eq row27768Orientation.signs 32 39 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a17081827184909640 box27768_1_gram7_run64_eq (run_from_eq row27768Orientation.signs 32 7 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b67084 box27768_1_gram7_run96_eq (box27768_1_gram7_run128_eq))))

def box27768_1_gram7 : Tree 12 := .close 135 0x42767684763287a173818490984086b996b8638798b684768193763286b996b863a898b69640864086b996b8a6856084607298328432803287a173818271849092509640864086b996b882b670846084859381939053607298328432803287a1827184909250915096408640954086b982b996b87084608481939053607298328432803287a170818271849096408640954082b96084915481939053607298328432803287a182717021849092509150954082b970848193905398328432803287a18271849092509150954082b9819390539832803287a18271925091509540915484938193905398329250915095409130b264925390536372764240514231a321732143503250954053105210
private theorem box27768_1_gram7_checked : box27768_1_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27768_1_gram7_run (by decide +kernel)

private def box27768_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram6_right.bind (run row27768Orientation.signs 5 0x90539540905340515310))).map Grid.toRows)
private def box27768_1_gram8_run0 : Option (Grid 12) := box27768_1_gram8_run0Rows.map Grid.ofRows
private theorem box27768_1_gram8_run0_eq : (box27768_1_gram6_right.bind (run row27768Orientation.signs 5 0x90539540905340515310)) = box27768_1_gram8_run0 := by decide +kernel

private theorem box27768_1_gram8_run : box27768_1_gram6_right.bind (run row27768Orientation.signs 5 0x90539540905340515310) = box27768_1_gram8_run0 :=
  box27768_1_gram8_run0_eq

private def box27768_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram8_run0 0 0 1 2 (65054402735528) false).map Grid.toRows)
private def box27768_1_gram8_left : Option (Grid 12) := box27768_1_gram8_leftRows.map Grid.ofRows
private theorem box27768_1_gram8_left_eq : splitChild? row27768Orientation.signs box27768_1_gram8_run0 0 0 1 2 (65054402735528) false = box27768_1_gram8_left := by decide +kernel

private def box27768_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram8_run0 0 0 1 2 (65054402735528) true).map Grid.toRows)
private def box27768_1_gram8_right : Option (Grid 12) := box27768_1_gram8_rightRows.map Grid.ofRows
private theorem box27768_1_gram8_right_eq : splitChild? row27768Orientation.signs box27768_1_gram8_run0 0 0 1 2 (65054402735528) true = box27768_1_gram8_right := by decide +kernel

private def box27768_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram8_left.bind (run row27768Orientation.signs 32 0x409898b6847686a5859376328032849086b996b863a898b684a5a68586b996b886a585939832843282a1a621964095409253905363726072615260527642a2714231a321732153217021954052103210))).map Grid.toRows)
private def box27768_1_gram9_run0 : Option (Grid 12) := box27768_1_gram9_run0Rows.map Grid.ofRows
private theorem box27768_1_gram9_run0_eq : (box27768_1_gram8_left.bind (run row27768Orientation.signs 32 0x409898b6847686a5859376328032849086b996b863a898b684a5a68586b996b886a585939832843282a1a621964095409253905363726072615260527642a2714231a321732153217021954052103210)) = box27768_1_gram9_run0 := by decide +kernel

private def box27768_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram9_run0.bind (run row27768Orientation.signs 8 0x409898b6847686a58593763280328490))).map Grid.toRows)
private def box27768_1_gram9_run32 : Option (Grid 12) := box27768_1_gram9_run32Rows.map Grid.ofRows
private theorem box27768_1_gram9_run32_eq : (box27768_1_gram9_run0.bind (run row27768Orientation.signs 8 0x409898b6847686a58593763280328490)) = box27768_1_gram9_run32 := by decide +kernel

private theorem box27768_1_gram9_run : box27768_1_gram8_left.bind (run row27768Orientation.signs 40 0x409898b6847686a5859376328032849086b996b863a898b684a5a68586b996b886a585939832843282a1a621964095409253905363726072615260527642a2714231a321732153217021954052103210) = box27768_1_gram9_run32 :=
  run_from_eq row27768Orientation.signs 32 8 0x409898b6847686a5859376328032849086b996b863a898b684a5a68586b996b886a585939832843282a1a621964095409253905363726072615260527642a2714231a321732153217021954052103210 box27768_1_gram9_run0_eq (box27768_1_gram9_run32_eq)

def box27768_1_gram9 : Tree 12 := .close 40 0x409898b6847686a5859376328032849086b996b863a898b684a5a68586b996b886a585939832843282a1a621964095409253905363726072615260527642a2714231a321732153217021954052103210
private theorem box27768_1_gram9_checked : box27768_1_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27768_1_gram9_run (by decide +kernel)

private def box27768_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram8_right.bind (run row27768Orientation.signs 15 0x86b996b898b6983286717621965096409253615260527642954052103210))).map Grid.toRows)
private def box27768_1_gram10_run0 : Option (Grid 12) := box27768_1_gram10_run0Rows.map Grid.ofRows
private theorem box27768_1_gram10_run0_eq : (box27768_1_gram8_right.bind (run row27768Orientation.signs 15 0x86b996b898b6983286717621965096409253615260527642954052103210)) = box27768_1_gram10_run0 := by decide +kernel

private theorem box27768_1_gram10_run : box27768_1_gram8_right.bind (run row27768Orientation.signs 15 0x86b996b898b6983286717621965096409253615260527642954052103210) = box27768_1_gram10_run0 :=
  box27768_1_gram10_run0_eq

def box27768_1_gram10 : Tree 12 := .close 15 0x86b996b898b6983286717621965096409253615260527642954052103210
private theorem box27768_1_gram10_checked : box27768_1_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27768_1_gram10_run (by decide +kernel)

def box27768_1_gram8 : Tree 12 := .split 5 0x90539540905340515310 1 2 (65054402735528) box27768_1_gram9 box27768_1_gram10
private theorem box27768_1_gram8_checked : box27768_1_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27768_1_gram8_run box27768_1_gram8_left_eq box27768_1_gram8_right_eq box27768_1_gram9_checked box27768_1_gram10_checked

def box27768_1_gram6 : Tree 12 := .split 3 0x708180323210 0 5 (88874764824676) box27768_1_gram7 box27768_1_gram8
private theorem box27768_1_gram6_checked : box27768_1_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27768_1_gram6_run box27768_1_gram6_left_eq box27768_1_gram6_right_eq box27768_1_gram7_checked box27768_1_gram8_checked

def box27768_1_gram4 : Tree 12 := .split 5 0x73a24051a32143503250 1 2 (48263179900232) box27768_1_gram5 box27768_1_gram6
private theorem box27768_1_gram4_checked : box27768_1_gram4.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_1_gram4_run box27768_1_gram4_left_eq box27768_1_gram4_right_eq box27768_1_gram5_checked box27768_1_gram6_checked

def box27768_1_gram2 : Tree 12 := .split 5 0x73a28271a32182a7a271 0 5 (65744366799136) box27768_1_gram3 box27768_1_gram4
private theorem box27768_1_gram2_checked : box27768_1_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_1_gram2_run box27768_1_gram2_left_eq box27768_1_gram2_right_eq box27768_1_gram3_checked box27768_1_gram4_checked

private def box27768_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram1_right.bind (run row27768Orientation.signs 24 0x607298328032435182739253637273215321702121307320521032107081213032108032827182312130321021303210))).map Grid.toRows)
private def box27768_1_gram11_run0 : Option (Grid 12) := box27768_1_gram11_run0Rows.map Grid.ofRows
private theorem box27768_1_gram11_run0_eq : (box27768_1_gram1_right.bind (run row27768Orientation.signs 24 0x607298328032435182739253637273215321702121307320521032107081213032108032827182312130321021303210)) = box27768_1_gram11_run0 := by decide +kernel

private theorem box27768_1_gram11_run : box27768_1_gram1_right.bind (run row27768Orientation.signs 24 0x607298328032435182739253637273215321702121307320521032107081213032108032827182312130321021303210) = box27768_1_gram11_run0 :=
  box27768_1_gram11_run0_eq

private def box27768_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram11_run0 0 0 0 5 (65814876244132) false).map Grid.toRows)
private def box27768_1_gram11_left : Option (Grid 12) := box27768_1_gram11_leftRows.map Grid.ofRows
private theorem box27768_1_gram11_left_eq : splitChild? row27768Orientation.signs box27768_1_gram11_run0 0 0 0 5 (65814876244132) false = box27768_1_gram11_left := by decide +kernel

private def box27768_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram11_run0 0 0 0 5 (65814876244132) true).map Grid.toRows)
private def box27768_1_gram11_right : Option (Grid 12) := box27768_1_gram11_rightRows.map Grid.ofRows
private theorem box27768_1_gram11_right_eq : splitChild? row27768Orientation.signs box27768_1_gram11_run0 0 0 0 5 (65814876244132) true = box27768_1_gram11_right := by decide +kernel

private def box27768_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram11_left.bind (run row27768Orientation.signs 32 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273925390536072983276328432803287a142314031a621a321732170218490435096408640954086b982b996b8847671548493809386738273925390536372607260429832763275328432803287a1a27182714231403173217021435096409540b264715492539053635261527642604275324351425140315321435095405210))).map Grid.toRows)
private def box27768_1_gram12_run0 : Option (Grid 12) := box27768_1_gram12_run0Rows.map Grid.ofRows
private theorem box27768_1_gram12_run0_eq : (box27768_1_gram11_left.bind (run row27768Orientation.signs 32 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273925390536072983276328432803287a142314031a621a321732170218490435096408640954086b982b996b8847671548493809386738273925390536372607260429832763275328432803287a1a27182714231403173217021435096409540b264715492539053635261527642604275324351425140315321435095405210)) = box27768_1_gram12_run0 := by decide +kernel

private def box27768_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram12_run0.bind (run row27768Orientation.signs 32 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273925390536072983276328432803287a142314031a621a321732170218490435096408640954086b982b996b88476715484938093867382739253905363726072))).map Grid.toRows)
private def box27768_1_gram12_run32 : Option (Grid 12) := box27768_1_gram12_run32Rows.map Grid.ofRows
private theorem box27768_1_gram12_run32_eq : (box27768_1_gram12_run0.bind (run row27768Orientation.signs 32 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273925390536072983276328432803287a142314031a621a321732170218490435096408640954086b982b996b88476715484938093867382739253905363726072)) = box27768_1_gram12_run32 := by decide +kernel

private def box27768_1_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram12_run32.bind (run row27768Orientation.signs 19 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273))).map Grid.toRows)
private def box27768_1_gram12_run64 : Option (Grid 12) := box27768_1_gram12_run64Rows.map Grid.ofRows
private theorem box27768_1_gram12_run64_eq : (box27768_1_gram12_run32.bind (run row27768Orientation.signs 19 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273)) = box27768_1_gram12_run64 := by decide +kernel

private theorem box27768_1_gram12_run : box27768_1_gram11_left.bind (run row27768Orientation.signs 83 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273925390536072983276328432803287a142314031a621a321732170218490435096408640954086b982b996b8847671548493809386738273925390536372607260429832763275328432803287a1a27182714231403173217021435096409540b264715492539053635261527642604275324351425140315321435095405210) = box27768_1_gram12_run64 :=
  run_from_eq row27768Orientation.signs 32 51 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273925390536072983276328432803287a142314031a621a321732170218490435096408640954086b982b996b8847671548493809386738273925390536372607260429832763275328432803287a1a27182714231403173217021435096409540b264715492539053635261527642604275324351425140315321435095405210 box27768_1_gram12_run0_eq (run_from_eq row27768Orientation.signs 32 19 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273925390536072983276328432803287a142314031a621a321732170218490435096408640954086b982b996b88476715484938093867382739253905363726072 box27768_1_gram12_run32_eq (box27768_1_gram12_run64_eq))

def box27768_1_gram12 : Tree 12 := .close 83 0x409898b684769832763280329640864086b982b996b863a898b68476a6856084859380938273925390536072983276328432803287a142314031a621a321732170218490435096408640954086b982b996b8847671548493809386738273925390536372607260429832763275328432803287a1a27182714231403173217021435096409540b264715492539053635261527642604275324351425140315321435095405210
private theorem box27768_1_gram12_checked : box27768_1_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box27768_1_gram12_run (by decide +kernel)

private def box27768_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram11_right.bind (run row27768Orientation.signs 9 0x849098328493925343514051532143505210))).map Grid.toRows)
private def box27768_1_gram13_run0 : Option (Grid 12) := box27768_1_gram13_run0Rows.map Grid.ofRows
private theorem box27768_1_gram13_run0_eq : (box27768_1_gram11_right.bind (run row27768Orientation.signs 9 0x849098328493925343514051532143505210)) = box27768_1_gram13_run0 := by decide +kernel

private theorem box27768_1_gram13_run : box27768_1_gram11_right.bind (run row27768Orientation.signs 9 0x849098328493925343514051532143505210) = box27768_1_gram13_run0 :=
  box27768_1_gram13_run0_eq

private def box27768_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram13_run0 0 0 0 5 (88910019547174) false).map Grid.toRows)
private def box27768_1_gram13_left : Option (Grid 12) := box27768_1_gram13_leftRows.map Grid.ofRows
private theorem box27768_1_gram13_left_eq : splitChild? row27768Orientation.signs box27768_1_gram13_run0 0 0 0 5 (88910019547174) false = box27768_1_gram13_left := by decide +kernel

private def box27768_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_1_gram13_run0 0 0 0 5 (88910019547174) true).map Grid.toRows)
private def box27768_1_gram13_right : Option (Grid 12) := box27768_1_gram13_rightRows.map Grid.ofRows
private theorem box27768_1_gram13_right_eq : splitChild? row27768Orientation.signs box27768_1_gram13_run0 0 0 0 5 (88910019547174) true = box27768_1_gram13_right := by decide +kernel

private def box27768_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram13_left.bind (run row27768Orientation.signs 15 0x86b996b898b6983296509640864095409253905360528432435095405210))).map Grid.toRows)
private def box27768_1_gram14_run0 : Option (Grid 12) := box27768_1_gram14_run0Rows.map Grid.ofRows
private theorem box27768_1_gram14_run0_eq : (box27768_1_gram13_left.bind (run row27768Orientation.signs 15 0x86b996b898b6983296509640864095409253905360528432435095405210)) = box27768_1_gram14_run0 := by decide +kernel

private theorem box27768_1_gram14_run : box27768_1_gram13_left.bind (run row27768Orientation.signs 15 0x86b996b898b6983296509640864095409253905360528432435095405210) = box27768_1_gram14_run0 :=
  box27768_1_gram14_run0_eq

def box27768_1_gram14 : Tree 12 := .close 15 0x86b996b898b6983296509640864095409253905360528432435095405210
private theorem box27768_1_gram14_checked : box27768_1_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27768_1_gram14_run (by decide +kernel)

private def box27768_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_1_gram13_right.bind (run row27768Orientation.signs 15 0x63b996b8b39898b69640864084a585939053a45263526052405153105210))).map Grid.toRows)
private def box27768_1_gram15_run0 : Option (Grid 12) := box27768_1_gram15_run0Rows.map Grid.ofRows
private theorem box27768_1_gram15_run0_eq : (box27768_1_gram13_right.bind (run row27768Orientation.signs 15 0x63b996b8b39898b69640864084a585939053a45263526052405153105210)) = box27768_1_gram15_run0 := by decide +kernel

private theorem box27768_1_gram15_run : box27768_1_gram13_right.bind (run row27768Orientation.signs 15 0x63b996b8b39898b69640864084a585939053a45263526052405153105210) = box27768_1_gram15_run0 :=
  box27768_1_gram15_run0_eq

def box27768_1_gram15 : Tree 12 := .close 15 0x63b996b8b39898b69640864084a585939053a45263526052405153105210
private theorem box27768_1_gram15_checked : box27768_1_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27768_1_gram15_run (by decide +kernel)

def box27768_1_gram13 : Tree 12 := .split 9 0x849098328493925343514051532143505210 0 5 (88910019547174) box27768_1_gram14 box27768_1_gram15
private theorem box27768_1_gram13_checked : box27768_1_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27768_1_gram13_run box27768_1_gram13_left_eq box27768_1_gram13_right_eq box27768_1_gram14_checked box27768_1_gram15_checked

def box27768_1_gram11 : Tree 12 := .split 24 0x607298328032435182739253637273215321702121307320521032107081213032108032827182312130321021303210 0 5 (65814876244132) box27768_1_gram12 box27768_1_gram13
private theorem box27768_1_gram11_checked : box27768_1_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_1_gram11_run box27768_1_gram11_left_eq box27768_1_gram11_right_eq box27768_1_gram12_checked box27768_1_gram13_checked

def box27768_1_gram1 : Tree 12 := .split 0 0x0 1 2 (81845625570824) box27768_1_gram2 box27768_1_gram11
theorem box27768_1_gram1_checked : box27768_1_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_1_gram1_run box27768_1_gram1_left_eq box27768_1_gram1_right_eq box27768_1_gram2_checked box27768_1_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
