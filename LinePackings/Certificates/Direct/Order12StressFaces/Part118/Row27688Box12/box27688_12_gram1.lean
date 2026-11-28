module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

/-! # Gram checks for row 27688 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram0_left.bind (run row27688Orientation.signs 8 0x21303210213032102187327170417531))).map Grid.toRows)
private def box27688_12_gram1_run0 : Option (Grid 12) := box27688_12_gram1_run0Rows.map Grid.ofRows
private theorem box27688_12_gram1_run0_eq : (box27688_12_gram0_left.bind (run row27688Orientation.signs 8 0x21303210213032102187327170417531)) = box27688_12_gram1_run0 := by decide +kernel

private theorem box27688_12_gram1_run : box27688_12_gram0_left.bind (run row27688Orientation.signs 8 0x21303210213032102187327170417531) = box27688_12_gram1_run0 :=
  box27688_12_gram1_run0_eq

private def box27688_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram1_run0 0 0 3 7 (69146302144928) false).map Grid.toRows)
private def box27688_12_gram1_left : Option (Grid 12) := box27688_12_gram1_leftRows.map Grid.ofRows
private theorem box27688_12_gram1_left_eq : splitChild? row27688Orientation.signs box27688_12_gram1_run0 0 0 3 7 (69146302144928) false = box27688_12_gram1_left := by decide +kernel

private def box27688_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram1_run0 0 0 3 7 (69146302144928) true).map Grid.toRows)
private def box27688_12_gram1_right : Option (Grid 12) := box27688_12_gram1_rightRows.map Grid.ofRows
private theorem box27688_12_gram1_right_eq : splitChild? row27688Orientation.signs box27688_12_gram1_run0 0 0 3 7 (69146302144928) true = box27688_12_gram1_right := by decide +kernel

private theorem box27688_12_gram2_run : box27688_12_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram1_left

private def box27688_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram1_left 0 0 1 7 (-147316194164494) false).map Grid.toRows)
private def box27688_12_gram2_left : Option (Grid 12) := box27688_12_gram2_leftRows.map Grid.ofRows
private theorem box27688_12_gram2_left_eq : splitChild? row27688Orientation.signs box27688_12_gram1_left 0 0 1 7 (-147316194164494) false = box27688_12_gram2_left := by decide +kernel

private def box27688_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram1_left 0 0 1 7 (-147316194164494) true).map Grid.toRows)
private def box27688_12_gram2_right : Option (Grid 12) := box27688_12_gram2_rightRows.map Grid.ofRows
private theorem box27688_12_gram2_right_eq : splitChild? row27688Orientation.signs box27688_12_gram1_left 0 0 1 7 (-147316194164494) true = box27688_12_gram2_right := by decide +kernel

private def box27688_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram2_left.bind (run row27688Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27688_12_gram3_run0 : Option (Grid 12) := box27688_12_gram3_run0Rows.map Grid.ofRows
private theorem box27688_12_gram3_run0_eq : (box27688_12_gram2_left.bind (run row27688Orientation.signs 1 0x3271)) = box27688_12_gram3_run0 := by decide +kernel

private theorem box27688_12_gram3_run : box27688_12_gram2_left.bind (run row27688Orientation.signs 1 0x3271) = box27688_12_gram3_run0 :=
  box27688_12_gram3_run0_eq

def box27688_12_gram3 : Tree 12 := .close 1 0x3271
private theorem box27688_12_gram3_checked : box27688_12_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram3_run (by decide +kernel)

private theorem box27688_12_gram4_run : box27688_12_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram2_right

private def box27688_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram2_right 0 0 3 7 (47867231814693) false).map Grid.toRows)
private def box27688_12_gram4_left : Option (Grid 12) := box27688_12_gram4_leftRows.map Grid.ofRows
private theorem box27688_12_gram4_left_eq : splitChild? row27688Orientation.signs box27688_12_gram2_right 0 0 3 7 (47867231814693) false = box27688_12_gram4_left := by decide +kernel

private def box27688_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram2_right 0 0 3 7 (47867231814693) true).map Grid.toRows)
private def box27688_12_gram4_right : Option (Grid 12) := box27688_12_gram4_rightRows.map Grid.ofRows
private theorem box27688_12_gram4_right_eq : splitChild? row27688Orientation.signs box27688_12_gram2_right 0 0 3 7 (47867231814693) true = box27688_12_gram4_right := by decide +kernel

private theorem box27688_12_gram5_run : box27688_12_gram4_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram4_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram4_left

private def box27688_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram4_left 0 0 1 7 (-131225216658585) false).map Grid.toRows)
private def box27688_12_gram5_left : Option (Grid 12) := box27688_12_gram5_leftRows.map Grid.ofRows
private theorem box27688_12_gram5_left_eq : splitChild? row27688Orientation.signs box27688_12_gram4_left 0 0 1 7 (-131225216658585) false = box27688_12_gram5_left := by decide +kernel

private def box27688_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram4_left 0 0 1 7 (-131225216658585) true).map Grid.toRows)
private def box27688_12_gram5_right : Option (Grid 12) := box27688_12_gram5_rightRows.map Grid.ofRows
private theorem box27688_12_gram5_right_eq : splitChild? row27688Orientation.signs box27688_12_gram4_left 0 0 1 7 (-131225216658585) true = box27688_12_gram5_right := by decide +kernel

private def box27688_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram5_left.bind (run row27688Orientation.signs 32 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b57390737563763263b7b497b39776329740321063b7b397b365b57390737563763270324031632153219740213063203210b39761739073437270324271423140319740213063203210907343727032427142314031602197402130321043726132427142314031213063203210437021303210a287a187217360724371827132717031))).map Grid.toRows)
private def box27688_12_gram6_run0 : Option (Grid 12) := box27688_12_gram6_run0Rows.map Grid.ofRows
private theorem box27688_12_gram6_run0_eq : (box27688_12_gram5_left.bind (run row27688Orientation.signs 32 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b57390737563763263b7b497b39776329740321063b7b397b365b57390737563763270324031632153219740213063203210b39761739073437270324271423140319740213063203210907343727032427142314031602197402130321043726132427142314031213063203210437021303210a287a187217360724371827132717031)) = box27688_12_gram6_run0 := by decide +kernel

private def box27688_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram6_run0.bind (run row27688Orientation.signs 32 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b57390737563763263b7b497b39776329740321063b7b397b365b57390737563763270324031632153219740213063203210b39761739073437270324271423140319740))).map Grid.toRows)
private def box27688_12_gram6_run32 : Option (Grid 12) := box27688_12_gram6_run32Rows.map Grid.ofRows
private theorem box27688_12_gram6_run32_eq : (box27688_12_gram6_run0.bind (run row27688Orientation.signs 32 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b57390737563763263b7b497b39776329740321063b7b397b365b57390737563763270324031632153219740213063203210b39761739073437270324271423140319740)) = box27688_12_gram6_run32 := by decide +kernel

private def box27688_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram6_run32.bind (run row27688Orientation.signs 27 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b5739073))).map Grid.toRows)
private def box27688_12_gram6_run64 : Option (Grid 12) := box27688_12_gram6_run64Rows.map Grid.ofRows
private theorem box27688_12_gram6_run64_eq : (box27688_12_gram6_run32.bind (run row27688Orientation.signs 27 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b5739073)) = box27688_12_gram6_run64 := by decide +kernel

private theorem box27688_12_gram6_run : box27688_12_gram5_left.bind (run row27688Orientation.signs 91 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b57390737563763263b7b497b39776329740321063b7b397b365b57390737563763270324031632153219740213063203210b39761739073437270324271423140319740213063203210907343727032427142314031602197402130321043726132427142314031213063203210437021303210a287a187217360724371827132717031) = box27688_12_gram6_run64 :=
  run_from_eq row27688Orientation.signs 32 59 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b57390737563763263b7b497b39776329740321063b7b397b365b57390737563763270324031632153219740213063203210b39761739073437270324271423140319740213063203210907343727032427142314031602197402130321043726132427142314031213063203210437021303210a287a187217360724371827132717031 box27688_12_gram6_run0_eq (run_from_eq row27688Orientation.signs 32 27 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b57390737563763263b7b497b39776329740321063b7b397b365b57390737563763270324031632153219740213063203210b39761739073437270324271423140319740 box27688_12_gram6_run32_eq (box27688_12_gram6_run64_eq))

def box27688_12_gram6 : Tree 12 := .close 91 0x71bab1a7b1a5b174b763a172a1527632b49063b7b39752b6b376b076b273b0739073b563b06276326032974063b7b276b365b57390737563763263b7b497b39776329740321063b7b397b365b57390737563763270324031632153219740213063203210b39761739073437270324271423140319740213063203210907343727032427142314031602197402130321043726132427142314031213063203210437021303210a287a187217360724371827132717031
private theorem box27688_12_gram6_checked : box27688_12_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram6_run (by decide +kernel)

private theorem box27688_12_gram7_run : box27688_12_gram5_right.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram5_right :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram5_right

private def box27688_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram5_right 0 0 3 7 (37227696649575) false).map Grid.toRows)
private def box27688_12_gram7_left : Option (Grid 12) := box27688_12_gram7_leftRows.map Grid.ofRows
private theorem box27688_12_gram7_left_eq : splitChild? row27688Orientation.signs box27688_12_gram5_right 0 0 3 7 (37227696649575) false = box27688_12_gram7_left := by decide +kernel

private def box27688_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram5_right 0 0 3 7 (37227696649575) true).map Grid.toRows)
private def box27688_12_gram7_right : Option (Grid 12) := box27688_12_gram7_rightRows.map Grid.ofRows
private theorem box27688_12_gram7_right_eq : splitChild? row27688Orientation.signs box27688_12_gram5_right 0 0 3 7 (37227696649575) true = box27688_12_gram7_right := by decide +kernel

private def box27688_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram7_left.bind (run row27688Orientation.signs 13 0xb397974090739740b19391739073b39797404031a38743717031))).map Grid.toRows)
private def box27688_12_gram8_run0 : Option (Grid 12) := box27688_12_gram8_run0Rows.map Grid.ofRows
private theorem box27688_12_gram8_run0_eq : (box27688_12_gram7_left.bind (run row27688Orientation.signs 13 0xb397974090739740b19391739073b39797404031a38743717031)) = box27688_12_gram8_run0 := by decide +kernel

private theorem box27688_12_gram8_run : box27688_12_gram7_left.bind (run row27688Orientation.signs 13 0xb397974090739740b19391739073b39797404031a38743717031) = box27688_12_gram8_run0 :=
  box27688_12_gram8_run0_eq

private def box27688_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram8_run0 0 0 1 7 (-123179727905631) false).map Grid.toRows)
private def box27688_12_gram8_left : Option (Grid 12) := box27688_12_gram8_leftRows.map Grid.ofRows
private theorem box27688_12_gram8_left_eq : splitChild? row27688Orientation.signs box27688_12_gram8_run0 0 0 1 7 (-123179727905631) false = box27688_12_gram8_left := by decide +kernel

private def box27688_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram8_run0 0 0 1 7 (-123179727905631) true).map Grid.toRows)
private def box27688_12_gram8_right : Option (Grid 12) := box27688_12_gram8_rightRows.map Grid.ofRows
private theorem box27688_12_gram8_right_eq : splitChild? row27688Orientation.signs box27688_12_gram8_run0 0 0 1 7 (-123179727905631) true = box27688_12_gram8_right := by decide +kernel

private def box27688_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram8_left.bind (run row27688Orientation.signs 32 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a15260528271b341b4909740321081a752b6b276b1a5b573b273b0739073507376b2b062a152b471b37152b6b276b1a575b375a3b573b2736073756376b221306320321053ba63b9b397b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a5b573b173a1732173907343718271327175317031))).map Grid.toRows)
private def box27688_12_gram9_run0 : Option (Grid 12) := box27688_12_gram9_run0Rows.map Grid.ofRows
private theorem box27688_12_gram9_run0_eq : (box27688_12_gram8_left.bind (run row27688Orientation.signs 32 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a15260528271b341b4909740321081a752b6b276b1a5b573b273b0739073507376b2b062a152b471b37152b6b276b1a575b375a3b573b2736073756376b221306320321053ba63b9b397b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a5b573b173a1732173907343718271327175317031)) = box27688_12_gram9_run0 := by decide +kernel

private def box27688_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram9_run0.bind (run row27688Orientation.signs 32 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a15260528271b341b4909740321081a752b6b276b1a5b573b273b0739073507376b2b062a152b471b37152b6b276b1a575b375a3b573b2736073756376b221306320))).map Grid.toRows)
private def box27688_12_gram9_run32 : Option (Grid 12) := box27688_12_gram9_run32Rows.map Grid.ofRows
private theorem box27688_12_gram9_run32_eq : (box27688_12_gram9_run0.bind (run row27688Orientation.signs 32 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a15260528271b341b4909740321081a752b6b276b1a5b573b273b0739073507376b2b062a152b471b37152b6b276b1a575b375a3b573b2736073756376b221306320)) = box27688_12_gram9_run32 := by decide +kernel

private def box27688_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram9_run32.bind (run row27688Orientation.signs 17 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a152))).map Grid.toRows)
private def box27688_12_gram9_run64 : Option (Grid 12) := box27688_12_gram9_run64Rows.map Grid.ofRows
private theorem box27688_12_gram9_run64_eq : (box27688_12_gram9_run32.bind (run row27688Orientation.signs 17 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a152)) = box27688_12_gram9_run64 := by decide +kernel

private theorem box27688_12_gram9_run : box27688_12_gram8_left.bind (run row27688Orientation.signs 81 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a15260528271b341b4909740321081a752b6b276b1a5b573b273b0739073507376b2b062a152b471b37152b6b276b1a575b375a3b573b2736073756376b221306320321053ba63b9b397b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a5b573b173a1732173907343718271327175317031) = box27688_12_gram9_run64 :=
  run_from_eq row27688Orientation.signs 32 49 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a15260528271b341b4909740321081a752b6b276b1a5b573b273b0739073507376b2b062a152b471b37152b6b276b1a575b375a3b573b2736073756376b221306320321053ba63b9b397b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a5b573b173a1732173907343718271327175317031 box27688_12_gram9_run0_eq (run_from_eq row27688Orientation.signs 32 17 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a15260528271b341b4909740321081a752b6b276b1a5b573b273b0739073507376b2b062a152b471b37152b6b276b1a575b375a3b573b2736073756376b221306320 box27688_12_gram9_run32_eq (box27688_12_gram9_run64_eq))

def box27688_12_gram9 : Tree 12 := .close 81 0xb062b2a1b271b741b031b49021a7b397a287b1a5b7a3b173b0739073b062a352a15260528271b341b4909740321081a752b6b276b1a5b573b273b0739073507376b2b062a152b471b37152b6b276b1a575b375a3b573b2736073756376b221306320321053ba63b9b397b37196709740213032106097b1a59073b571403175219670974021303210a287a187b1a5b573b173a1732173907343718271327175317031
private theorem box27688_12_gram9_checked : box27688_12_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram9_run (by decide +kernel)

private def box27688_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram8_right.bind (run row27688Orientation.signs 32 0xb493b341b431b49043b9b397b1a5b094b7a3b493b073b062a1526052b2a152a1b371a371b43152b6b276b1a521a5b57376b2a152753252b6b573b273b1735073b39775a37563b3716370974063b9b397b1a59673b57390736073756376b2b37163709740213063b9b3976097b1a5b2739073b571b37140319670327097406320b1a5b573b173a1739073607243717031))).map Grid.toRows)
private def box27688_12_gram10_run0 : Option (Grid 12) := box27688_12_gram10_run0Rows.map Grid.ofRows
private theorem box27688_12_gram10_run0_eq : (box27688_12_gram8_right.bind (run row27688Orientation.signs 32 0xb493b341b431b49043b9b397b1a5b094b7a3b493b073b062a1526052b2a152a1b371a371b43152b6b276b1a521a5b57376b2a152753252b6b573b273b1735073b39775a37563b3716370974063b9b397b1a59673b57390736073756376b2b37163709740213063b9b3976097b1a5b2739073b571b37140319670327097406320b1a5b573b173a1739073607243717031)) = box27688_12_gram10_run0 := by decide +kernel

private def box27688_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram10_run0.bind (run row27688Orientation.signs 32 0xb493b341b431b49043b9b397b1a5b094b7a3b493b073b062a1526052b2a152a1b371a371b43152b6b276b1a521a5b57376b2a152753252b6b573b273b1735073b39775a37563b3716370974063b9b397))).map Grid.toRows)
private def box27688_12_gram10_run32 : Option (Grid 12) := box27688_12_gram10_run32Rows.map Grid.ofRows
private theorem box27688_12_gram10_run32_eq : (box27688_12_gram10_run0.bind (run row27688Orientation.signs 32 0xb493b341b431b49043b9b397b1a5b094b7a3b493b073b062a1526052b2a152a1b371a371b43152b6b276b1a521a5b57376b2a152753252b6b573b273b1735073b39775a37563b3716370974063b9b397)) = box27688_12_gram10_run32 := by decide +kernel

private def box27688_12_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram10_run32.bind (run row27688Orientation.signs 8 0xb493b341b431b49043b9b397b1a5b094))).map Grid.toRows)
private def box27688_12_gram10_run64 : Option (Grid 12) := box27688_12_gram10_run64Rows.map Grid.ofRows
private theorem box27688_12_gram10_run64_eq : (box27688_12_gram10_run32.bind (run row27688Orientation.signs 8 0xb493b341b431b49043b9b397b1a5b094)) = box27688_12_gram10_run64 := by decide +kernel

private theorem box27688_12_gram10_run : box27688_12_gram8_right.bind (run row27688Orientation.signs 72 0xb493b341b431b49043b9b397b1a5b094b7a3b493b073b062a1526052b2a152a1b371a371b43152b6b276b1a521a5b57376b2a152753252b6b573b273b1735073b39775a37563b3716370974063b9b397b1a59673b57390736073756376b2b37163709740213063b9b3976097b1a5b2739073b571b37140319670327097406320b1a5b573b173a1739073607243717031) = box27688_12_gram10_run64 :=
  run_from_eq row27688Orientation.signs 32 40 0xb493b341b431b49043b9b397b1a5b094b7a3b493b073b062a1526052b2a152a1b371a371b43152b6b276b1a521a5b57376b2a152753252b6b573b273b1735073b39775a37563b3716370974063b9b397b1a59673b57390736073756376b2b37163709740213063b9b3976097b1a5b2739073b571b37140319670327097406320b1a5b573b173a1739073607243717031 box27688_12_gram10_run0_eq (run_from_eq row27688Orientation.signs 32 8 0xb493b341b431b49043b9b397b1a5b094b7a3b493b073b062a1526052b2a152a1b371a371b43152b6b276b1a521a5b57376b2a152753252b6b573b273b1735073b39775a37563b3716370974063b9b397 box27688_12_gram10_run32_eq (box27688_12_gram10_run64_eq))

def box27688_12_gram10 : Tree 12 := .close 72 0xb493b341b431b49043b9b397b1a5b094b7a3b493b073b062a1526052b2a152a1b371a371b43152b6b276b1a521a5b57376b2a152753252b6b573b273b1735073b39775a37563b3716370974063b9b397b1a59673b57390736073756376b2b37163709740213063b9b3976097b1a5b2739073b571b37140319670327097406320b1a5b573b173a1739073607243717031
private theorem box27688_12_gram10_checked : box27688_12_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram10_run (by decide +kernel)

def box27688_12_gram8 : Tree 12 := .split 13 0xb397974090739740b19391739073b39797404031a38743717031 1 7 (-123179727905631) box27688_12_gram9 box27688_12_gram10
private theorem box27688_12_gram8_checked : box27688_12_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram8_run box27688_12_gram8_left_eq box27688_12_gram8_right_eq box27688_12_gram9_checked box27688_12_gram10_checked

private def box27688_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram7_right.bind (run row27688Orientation.signs 9 0x87a58573735185a753a775a353a7a3877531))).map Grid.toRows)
private def box27688_12_gram11_run0 : Option (Grid 12) := box27688_12_gram11_run0Rows.map Grid.ofRows
private theorem box27688_12_gram11_run0_eq : (box27688_12_gram7_right.bind (run row27688Orientation.signs 9 0x87a58573735185a753a775a353a7a3877531)) = box27688_12_gram11_run0 := by decide +kernel

private theorem box27688_12_gram11_run : box27688_12_gram7_right.bind (run row27688Orientation.signs 9 0x87a58573735185a753a775a353a7a3877531) = box27688_12_gram11_run0 :=
  box27688_12_gram11_run0_eq

def box27688_12_gram11 : Tree 12 := .close 9 0x87a58573735185a753a775a353a7a3877531
private theorem box27688_12_gram11_checked : box27688_12_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram11_run (by decide +kernel)

def box27688_12_gram7 : Tree 12 := .split 0 0x0 3 7 (37227696649575) box27688_12_gram8 box27688_12_gram11
private theorem box27688_12_gram7_checked : box27688_12_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram7_run box27688_12_gram7_left_eq box27688_12_gram7_right_eq box27688_12_gram8_checked box27688_12_gram11_checked

def box27688_12_gram5 : Tree 12 := .split 0 0x0 1 7 (-131225216658585) box27688_12_gram6 box27688_12_gram7
private theorem box27688_12_gram5_checked : box27688_12_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram5_run box27688_12_gram5_left_eq box27688_12_gram5_right_eq box27688_12_gram6_checked box27688_12_gram7_checked

private def box27688_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531))).map Grid.toRows)
private def box27688_12_gram12_run0 : Option (Grid 12) := box27688_12_gram12_run0Rows.map Grid.ofRows
private theorem box27688_12_gram12_run0_eq : (box27688_12_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531)) = box27688_12_gram12_run0 := by decide +kernel

private theorem box27688_12_gram12_run : box27688_12_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531) = box27688_12_gram12_run0 :=
  box27688_12_gram12_run0_eq

def box27688_12_gram12 : Tree 12 := .close 3 0x75a3a3877531
private theorem box27688_12_gram12_checked : box27688_12_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram12_run (by decide +kernel)

def box27688_12_gram4 : Tree 12 := .split 0 0x0 3 7 (47867231814693) box27688_12_gram5 box27688_12_gram12
private theorem box27688_12_gram4_checked : box27688_12_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram4_run box27688_12_gram4_left_eq box27688_12_gram4_right_eq box27688_12_gram5_checked box27688_12_gram12_checked

def box27688_12_gram2 : Tree 12 := .split 0 0x0 1 7 (-147316194164494) box27688_12_gram3 box27688_12_gram4
private theorem box27688_12_gram2_checked : box27688_12_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram2_run box27688_12_gram2_left_eq box27688_12_gram2_right_eq box27688_12_gram3_checked box27688_12_gram4_checked

private def box27688_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram1_right.bind (run row27688Orientation.signs 7 0x2075528382733271753173217130))).map Grid.toRows)
private def box27688_12_gram13_run0 : Option (Grid 12) := box27688_12_gram13_run0Rows.map Grid.ofRows
private theorem box27688_12_gram13_run0_eq : (box27688_12_gram1_right.bind (run row27688Orientation.signs 7 0x2075528382733271753173217130)) = box27688_12_gram13_run0 := by decide +kernel

private theorem box27688_12_gram13_run : box27688_12_gram1_right.bind (run row27688Orientation.signs 7 0x2075528382733271753173217130) = box27688_12_gram13_run0 :=
  box27688_12_gram13_run0_eq

def box27688_12_gram13 : Tree 12 := .close 7 0x2075528382733271753173217130
private theorem box27688_12_gram13_checked : box27688_12_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram13_run (by decide +kernel)

def box27688_12_gram1 : Tree 12 := .split 8 0x21303210213032102187327170417531 3 7 (69146302144928) box27688_12_gram2 box27688_12_gram13
theorem box27688_12_gram1_checked : box27688_12_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram1_run box27688_12_gram1_left_eq box27688_12_gram1_right_eq box27688_12_gram2_checked box27688_12_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
