module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

/-! # Gram checks for row 27141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27141_12_gram1_run : box27141_12_gram0_left.bind (run row27141Orientation.signs 0 0x0) = box27141_12_gram0_left :=
  run_from_zero row27141Orientation.signs 0 box27141_12_gram0_left

private def box27141_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram0_left 0 0 4 6 (-81116105753086) false).map Grid.toRows)
private def box27141_12_gram1_left : Option (Grid 12) := box27141_12_gram1_leftRows.map Grid.ofRows
private theorem box27141_12_gram1_left_eq : splitChild? row27141Orientation.signs box27141_12_gram0_left 0 0 4 6 (-81116105753086) false = box27141_12_gram1_left := by decide +kernel

private def box27141_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram0_left 0 0 4 6 (-81116105753086) true).map Grid.toRows)
private def box27141_12_gram1_right : Option (Grid 12) := box27141_12_gram1_rightRows.map Grid.ofRows
private theorem box27141_12_gram1_right_eq : splitChild? row27141Orientation.signs box27141_12_gram0_left 0 0 4 6 (-81116105753086) true = box27141_12_gram1_right := by decide +kernel

private def box27141_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram1_left.bind (run row27141Orientation.signs 6 0x64a9a16593a463a4a694a964))).map Grid.toRows)
private def box27141_12_gram2_run0 : Option (Grid 12) := box27141_12_gram2_run0Rows.map Grid.ofRows
private theorem box27141_12_gram2_run0_eq : (box27141_12_gram1_left.bind (run row27141Orientation.signs 6 0x64a9a16593a463a4a694a964)) = box27141_12_gram2_run0 := by decide +kernel

private theorem box27141_12_gram2_run : box27141_12_gram1_left.bind (run row27141Orientation.signs 6 0x64a9a16593a463a4a694a964) = box27141_12_gram2_run0 :=
  box27141_12_gram2_run0_eq

private def box27141_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram2_run0 0 0 1 6 (75137100611486) false).map Grid.toRows)
private def box27141_12_gram2_left : Option (Grid 12) := box27141_12_gram2_leftRows.map Grid.ofRows
private theorem box27141_12_gram2_left_eq : splitChild? row27141Orientation.signs box27141_12_gram2_run0 0 0 1 6 (75137100611486) false = box27141_12_gram2_left := by decide +kernel

private def box27141_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram2_run0 0 0 1 6 (75137100611486) true).map Grid.toRows)
private def box27141_12_gram2_right : Option (Grid 12) := box27141_12_gram2_rightRows.map Grid.ofRows
private theorem box27141_12_gram2_right_eq : splitChild? row27141Orientation.signs box27141_12_gram2_run0 0 0 1 6 (75137100611486) true = box27141_12_gram2_right := by decide +kernel

private def box27141_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_12_gram3_run0 : Option (Grid 12) := box27141_12_gram3_run0Rows.map Grid.ofRows
private theorem box27141_12_gram3_run0_eq : (box27141_12_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_12_gram3_run0 := by decide +kernel

private theorem box27141_12_gram3_run : box27141_12_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_12_gram3_run0 :=
  box27141_12_gram3_run0_eq

def box27141_12_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_12_gram3_checked : box27141_12_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram3_run (by decide +kernel)

private def box27141_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164))).map Grid.toRows)
private def box27141_12_gram4_run0 : Option (Grid 12) := box27141_12_gram4_run0Rows.map Grid.ofRows
private theorem box27141_12_gram4_run0_eq : (box27141_12_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164)) = box27141_12_gram4_run0 := by decide +kernel

private theorem box27141_12_gram4_run : box27141_12_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164) = box27141_12_gram4_run0 :=
  box27141_12_gram4_run0_eq

private def box27141_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram4_run0 0 0 4 6 (-106167949463445) false).map Grid.toRows)
private def box27141_12_gram4_left : Option (Grid 12) := box27141_12_gram4_leftRows.map Grid.ofRows
private theorem box27141_12_gram4_left_eq : splitChild? row27141Orientation.signs box27141_12_gram4_run0 0 0 4 6 (-106167949463445) false = box27141_12_gram4_left := by decide +kernel

private def box27141_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram4_run0 0 0 4 6 (-106167949463445) true).map Grid.toRows)
private def box27141_12_gram4_right : Option (Grid 12) := box27141_12_gram4_rightRows.map Grid.ofRows
private theorem box27141_12_gram4_right_eq : splitChild? row27141Orientation.signs box27141_12_gram4_run0 0 0 4 6 (-106167949463445) true = box27141_12_gram4_right := by decide +kernel

private def box27141_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram4_left.bind (run row27141Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27141_12_gram5_run0 : Option (Grid 12) := box27141_12_gram5_run0Rows.map Grid.ofRows
private theorem box27141_12_gram5_run0_eq : (box27141_12_gram4_left.bind (run row27141Orientation.signs 1 0xa694)) = box27141_12_gram5_run0 := by decide +kernel

private theorem box27141_12_gram5_run : box27141_12_gram4_left.bind (run row27141Orientation.signs 1 0xa694) = box27141_12_gram5_run0 :=
  box27141_12_gram5_run0_eq

def box27141_12_gram5 : Tree 12 := .close 1 0xa694
private theorem box27141_12_gram5_checked : box27141_12_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram5_run (by decide +kernel)

private def box27141_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram4_right.bind (run row27141Orientation.signs 14 0xb0655041b65454a3849354639843904360436394936493a46394a964))).map Grid.toRows)
private def box27141_12_gram6_run0 : Option (Grid 12) := box27141_12_gram6_run0Rows.map Grid.ofRows
private theorem box27141_12_gram6_run0_eq : (box27141_12_gram4_right.bind (run row27141Orientation.signs 14 0xb0655041b65454a3849354639843904360436394936493a46394a964)) = box27141_12_gram6_run0 := by decide +kernel

private theorem box27141_12_gram6_run : box27141_12_gram4_right.bind (run row27141Orientation.signs 14 0xb0655041b65454a3849354639843904360436394936493a46394a964) = box27141_12_gram6_run0 :=
  box27141_12_gram6_run0_eq

private def box27141_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram6_run0 0 0 1 6 (97379342164345) false).map Grid.toRows)
private def box27141_12_gram6_left : Option (Grid 12) := box27141_12_gram6_leftRows.map Grid.ofRows
private theorem box27141_12_gram6_left_eq : splitChild? row27141Orientation.signs box27141_12_gram6_run0 0 0 1 6 (97379342164345) false = box27141_12_gram6_left := by decide +kernel

private def box27141_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram6_run0 0 0 1 6 (97379342164345) true).map Grid.toRows)
private def box27141_12_gram6_right : Option (Grid 12) := box27141_12_gram6_rightRows.map Grid.ofRows
private theorem box27141_12_gram6_right_eq : splitChild? row27141Orientation.signs box27141_12_gram6_run0 0 0 1 6 (97379342164345) true = box27141_12_gram6_right := by decide +kernel

private def box27141_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram6_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_12_gram7_run0 : Option (Grid 12) := box27141_12_gram7_run0Rows.map Grid.ofRows
private theorem box27141_12_gram7_run0_eq : (box27141_12_gram6_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_12_gram7_run0 := by decide +kernel

private theorem box27141_12_gram7_run : box27141_12_gram6_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_12_gram7_run0 :=
  box27141_12_gram7_run0_eq

def box27141_12_gram7 : Tree 12 := .close 2 0xa694a961
private theorem box27141_12_gram7_checked : box27141_12_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram7_run (by decide +kernel)

private def box27141_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram6_right.bind (run row27141Orientation.signs 8 0x86948463869484638694b091b0618631))).map Grid.toRows)
private def box27141_12_gram8_run0 : Option (Grid 12) := box27141_12_gram8_run0Rows.map Grid.ofRows
private theorem box27141_12_gram8_run0_eq : (box27141_12_gram6_right.bind (run row27141Orientation.signs 8 0x86948463869484638694b091b0618631)) = box27141_12_gram8_run0 := by decide +kernel

private theorem box27141_12_gram8_run : box27141_12_gram6_right.bind (run row27141Orientation.signs 8 0x86948463869484638694b091b0618631) = box27141_12_gram8_run0 :=
  box27141_12_gram8_run0_eq

private def box27141_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram8_run0 0 0 4 6 (-93642027608266) false).map Grid.toRows)
private def box27141_12_gram8_left : Option (Grid 12) := box27141_12_gram8_leftRows.map Grid.ofRows
private theorem box27141_12_gram8_left_eq : splitChild? row27141Orientation.signs box27141_12_gram8_run0 0 0 4 6 (-93642027608266) false = box27141_12_gram8_left := by decide +kernel

private def box27141_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram8_run0 0 0 4 6 (-93642027608266) true).map Grid.toRows)
private def box27141_12_gram8_right : Option (Grid 12) := box27141_12_gram8_rightRows.map Grid.ofRows
private theorem box27141_12_gram8_right_eq : splitChild? row27141Orientation.signs box27141_12_gram8_run0 0 0 4 6 (-93642027608266) true = box27141_12_gram8_right := by decide +kernel

private def box27141_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram8_left.bind (run row27141Orientation.signs 32 0xa28782a6a8768694a8638463a263763298b1862132a0a260216082a7a287b1a56094a364a0649064a86382618631ba90a260216073a663a460a4a694869463946094a964a364a164a0649064))).map Grid.toRows)
private def box27141_12_gram9_run0 : Option (Grid 12) := box27141_12_gram9_run0Rows.map Grid.ofRows
private theorem box27141_12_gram9_run0_eq : (box27141_12_gram8_left.bind (run row27141Orientation.signs 32 0xa28782a6a8768694a8638463a263763298b1862132a0a260216082a7a287b1a56094a364a0649064a86382618631ba90a260216073a663a460a4a694869463946094a964a364a164a0649064)) = box27141_12_gram9_run0 := by decide +kernel

private def box27141_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram9_run0.bind (run row27141Orientation.signs 6 0xa28782a6a8768694a8638463))).map Grid.toRows)
private def box27141_12_gram9_run32 : Option (Grid 12) := box27141_12_gram9_run32Rows.map Grid.ofRows
private theorem box27141_12_gram9_run32_eq : (box27141_12_gram9_run0.bind (run row27141Orientation.signs 6 0xa28782a6a8768694a8638463)) = box27141_12_gram9_run32 := by decide +kernel

private theorem box27141_12_gram9_run : box27141_12_gram8_left.bind (run row27141Orientation.signs 38 0xa28782a6a8768694a8638463a263763298b1862132a0a260216082a7a287b1a56094a364a0649064a86382618631ba90a260216073a663a460a4a694869463946094a964a364a164a0649064) = box27141_12_gram9_run32 :=
  run_from_eq row27141Orientation.signs 32 6 0xa28782a6a8768694a8638463a263763298b1862132a0a260216082a7a287b1a56094a364a0649064a86382618631ba90a260216073a663a460a4a694869463946094a964a364a164a0649064 box27141_12_gram9_run0_eq (box27141_12_gram9_run32_eq)

def box27141_12_gram9 : Tree 12 := .close 38 0xa28782a6a8768694a8638463a263763298b1862132a0a260216082a7a287b1a56094a364a0649064a86382618631ba90a260216073a663a460a4a694869463946094a964a364a164a0649064
private theorem box27141_12_gram9_checked : box27141_12_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram9_run (by decide +kernel)

private def box27141_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram8_right.bind (run row27141Orientation.signs 32 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a26360a2763298b1b091a8618261862132a0ba90b49082a7a2877386b1a58694b0848463a2637632a861826132a0ba90b4908640a28786948094b084846398b1a8618261b1a5869498b1ba9073a6b1a5b0848463ba90b49032508640a1408694b084a364a0648463b09180915261b490216086408694639480946094a96490648463))).map Grid.toRows)
private def box27141_12_gram10_run0 : Option (Grid 12) := box27141_12_gram10_run0Rows.map Grid.ofRows
private theorem box27141_12_gram10_run0_eq : (box27141_12_gram8_right.bind (run row27141Orientation.signs 32 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a26360a2763298b1b091a8618261862132a0ba90b49082a7a2877386b1a58694b0848463a2637632a861826132a0ba90b4908640a28786948094b084846398b1a8618261b1a5869498b1ba9073a6b1a5b0848463ba90b49032508640a1408694b084a364a0648463b09180915261b490216086408694639480946094a96490648463)) = box27141_12_gram10_run0 := by decide +kernel

private def box27141_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram10_run0.bind (run row27141Orientation.signs 32 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a26360a2763298b1b091a8618261862132a0ba90b49082a7a2877386b1a58694b0848463a2637632a861826132a0ba90b4908640a28786948094b084846398b1a861))).map Grid.toRows)
private def box27141_12_gram10_run32 : Option (Grid 12) := box27141_12_gram10_run32Rows.map Grid.ofRows
private theorem box27141_12_gram10_run32_eq : (box27141_12_gram10_run0.bind (run row27141Orientation.signs 32 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a26360a2763298b1b091a8618261862132a0ba90b49082a7a2877386b1a58694b0848463a2637632a861826132a0ba90b4908640a28786948094b084846398b1a861)) = box27141_12_gram10_run32 := by decide +kernel

private def box27141_12_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram10_run32.bind (run row27141Orientation.signs 27 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a263))).map Grid.toRows)
private def box27141_12_gram10_run64 : Option (Grid 12) := box27141_12_gram10_run64Rows.map Grid.ofRows
private theorem box27141_12_gram10_run64_eq : (box27141_12_gram10_run32.bind (run row27141Orientation.signs 27 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a263)) = box27141_12_gram10_run64 := by decide +kernel

private theorem box27141_12_gram10_run : box27141_12_gram8_right.bind (run row27141Orientation.signs 91 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a26360a2763298b1b091a8618261862132a0ba90b49082a7a2877386b1a58694b0848463a2637632a861826132a0ba90b4908640a28786948094b084846398b1a8618261b1a5869498b1ba9073a6b1a5b0848463ba90b49032508640a1408694b084a364a0648463b09180915261b490216086408694639480946094a96490648463) = box27141_12_gram10_run64 :=
  run_from_eq row27141Orientation.signs 32 59 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a26360a2763298b1b091a8618261862132a0ba90b49082a7a2877386b1a58694b0848463a2637632a861826132a0ba90b4908640a28786948094b084846398b1a8618261b1a5869498b1ba9073a6b1a5b0848463ba90b49032508640a1408694b084a364a0648463b09180915261b490216086408694639480946094a96490648463 box27141_12_gram10_run0_eq (run_from_eq row27141Orientation.signs 32 27 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a26360a2763298b1b091a8618261862132a0ba90b49082a7a2877386b1a58694b0848463a2637632a861826132a0ba90b4908640a28786948094b084846398b1a861 box27141_12_gram10_run32_eq (box27141_12_gram10_run64_eq))

def box27141_12_gram10 : Tree 12 := .close 91 0xa38773a67386a876a6b58694b684a8638463763298b1862132a0ba90b490216082a7a28773a67386b1a586946094b08490648463a26360a2763298b1b091a8618261862132a0ba90b49082a7a2877386b1a58694b0848463a2637632a861826132a0ba90b4908640a28786948094b084846398b1a8618261b1a5869498b1ba9073a6b1a5b0848463ba90b49032508640a1408694b084a364a0648463b09180915261b490216086408694639480946094a96490648463
private theorem box27141_12_gram10_checked : box27141_12_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram10_run (by decide +kernel)

def box27141_12_gram8 : Tree 12 := .split 8 0x86948463869484638694b091b0618631 4 6 (-93642027608266) box27141_12_gram9 box27141_12_gram10
private theorem box27141_12_gram8_checked : box27141_12_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram8_run box27141_12_gram8_left_eq box27141_12_gram8_right_eq box27141_12_gram9_checked box27141_12_gram10_checked

def box27141_12_gram6 : Tree 12 := .split 14 0xb0655041b65454a3849354639843904360436394936493a46394a964 1 6 (97379342164345) box27141_12_gram7 box27141_12_gram8
private theorem box27141_12_gram6_checked : box27141_12_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram6_run box27141_12_gram6_left_eq box27141_12_gram6_right_eq box27141_12_gram7_checked box27141_12_gram8_checked

def box27141_12_gram4 : Tree 12 := .split 3 0x60a4a041a164 4 6 (-106167949463445) box27141_12_gram5 box27141_12_gram6
private theorem box27141_12_gram4_checked : box27141_12_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram4_run box27141_12_gram4_left_eq box27141_12_gram4_right_eq box27141_12_gram5_checked box27141_12_gram6_checked

def box27141_12_gram2 : Tree 12 := .split 6 0x64a9a16593a463a4a694a964 1 6 (75137100611486) box27141_12_gram3 box27141_12_gram4
private theorem box27141_12_gram2_checked : box27141_12_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram2_run box27141_12_gram2_left_eq box27141_12_gram2_right_eq box27141_12_gram3_checked box27141_12_gram4_checked

private theorem box27141_12_gram11_run : box27141_12_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_12_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_12_gram1_right

private def box27141_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram1_right 0 0 1 6 (75137100611486) false).map Grid.toRows)
private def box27141_12_gram11_left : Option (Grid 12) := box27141_12_gram11_leftRows.map Grid.ofRows
private theorem box27141_12_gram11_left_eq : splitChild? row27141Orientation.signs box27141_12_gram1_right 0 0 1 6 (75137100611486) false = box27141_12_gram11_left := by decide +kernel

private def box27141_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram1_right 0 0 1 6 (75137100611486) true).map Grid.toRows)
private def box27141_12_gram11_right : Option (Grid 12) := box27141_12_gram11_rightRows.map Grid.ofRows
private theorem box27141_12_gram11_right_eq : splitChild? row27141Orientation.signs box27141_12_gram1_right 0 0 1 6 (75137100611486) true = box27141_12_gram11_right := by decide +kernel

private def box27141_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram11_left.bind (run row27141Orientation.signs 5 0xb1a6ba96b165a164b691))).map Grid.toRows)
private def box27141_12_gram12_run0 : Option (Grid 12) := box27141_12_gram12_run0Rows.map Grid.ofRows
private theorem box27141_12_gram12_run0_eq : (box27141_12_gram11_left.bind (run row27141Orientation.signs 5 0xb1a6ba96b165a164b691)) = box27141_12_gram12_run0 := by decide +kernel

private theorem box27141_12_gram12_run : box27141_12_gram11_left.bind (run row27141Orientation.signs 5 0xb1a6ba96b165a164b691) = box27141_12_gram12_run0 :=
  box27141_12_gram12_run0_eq

def box27141_12_gram12 : Tree 12 := .close 5 0xb1a6ba96b165a164b691
private theorem box27141_12_gram12_checked : box27141_12_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram12_run (by decide +kernel)

private theorem box27141_12_gram13_run : box27141_12_gram11_right.bind (run row27141Orientation.signs 0 0x0) = box27141_12_gram11_right :=
  run_from_zero row27141Orientation.signs 0 box27141_12_gram11_right

private def box27141_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram11_right 0 0 4 6 (-53852133618772) false).map Grid.toRows)
private def box27141_12_gram13_left : Option (Grid 12) := box27141_12_gram13_leftRows.map Grid.ofRows
private theorem box27141_12_gram13_left_eq : splitChild? row27141Orientation.signs box27141_12_gram11_right 0 0 4 6 (-53852133618772) false = box27141_12_gram13_left := by decide +kernel

private def box27141_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram11_right 0 0 4 6 (-53852133618772) true).map Grid.toRows)
private def box27141_12_gram13_right : Option (Grid 12) := box27141_12_gram13_rightRows.map Grid.ofRows
private theorem box27141_12_gram13_right_eq : splitChild? row27141Orientation.signs box27141_12_gram11_right 0 0 4 6 (-53852133618772) true = box27141_12_gram13_right := by decide +kernel

private def box27141_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram13_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964))).map Grid.toRows)
private def box27141_12_gram14_run0 : Option (Grid 12) := box27141_12_gram14_run0Rows.map Grid.ofRows
private theorem box27141_12_gram14_run0_eq : (box27141_12_gram13_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964)) = box27141_12_gram14_run0 := by decide +kernel

private theorem box27141_12_gram14_run : box27141_12_gram13_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964) = box27141_12_gram14_run0 :=
  box27141_12_gram14_run0_eq

private def box27141_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram14_run0 0 0 1 6 (97379342164345) false).map Grid.toRows)
private def box27141_12_gram14_left : Option (Grid 12) := box27141_12_gram14_leftRows.map Grid.ofRows
private theorem box27141_12_gram14_left_eq : splitChild? row27141Orientation.signs box27141_12_gram14_run0 0 0 1 6 (97379342164345) false = box27141_12_gram14_left := by decide +kernel

private def box27141_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram14_run0 0 0 1 6 (97379342164345) true).map Grid.toRows)
private def box27141_12_gram14_right : Option (Grid 12) := box27141_12_gram14_rightRows.map Grid.ofRows
private theorem box27141_12_gram14_right_eq : splitChild? row27141Orientation.signs box27141_12_gram14_run0 0 0 1 6 (97379342164345) true = box27141_12_gram14_right := by decide +kernel

private def box27141_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram14_left.bind (run row27141Orientation.signs 2 0x43616341))).map Grid.toRows)
private def box27141_12_gram15_run0 : Option (Grid 12) := box27141_12_gram15_run0Rows.map Grid.ofRows
private theorem box27141_12_gram15_run0_eq : (box27141_12_gram14_left.bind (run row27141Orientation.signs 2 0x43616341)) = box27141_12_gram15_run0 := by decide +kernel

private theorem box27141_12_gram15_run : box27141_12_gram14_left.bind (run row27141Orientation.signs 2 0x43616341) = box27141_12_gram15_run0 :=
  box27141_12_gram15_run0_eq

def box27141_12_gram15 : Tree 12 := .close 2 0x43616341
private theorem box27141_12_gram15_checked : box27141_12_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram15_run (by decide +kernel)

private def box27141_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram14_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
private def box27141_12_gram16_run0 : Option (Grid 12) := box27141_12_gram16_run0Rows.map Grid.ofRows
private theorem box27141_12_gram16_run0_eq : (box27141_12_gram14_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_12_gram16_run0 := by decide +kernel

private theorem box27141_12_gram16_run : box27141_12_gram14_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_12_gram16_run0 :=
  box27141_12_gram16_run0_eq

private def box27141_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram16_run0 0 0 4 6 (-67484119685929) false).map Grid.toRows)
private def box27141_12_gram16_left : Option (Grid 12) := box27141_12_gram16_leftRows.map Grid.ofRows
private theorem box27141_12_gram16_left_eq : splitChild? row27141Orientation.signs box27141_12_gram16_run0 0 0 4 6 (-67484119685929) false = box27141_12_gram16_left := by decide +kernel

private def box27141_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram16_run0 0 0 4 6 (-67484119685929) true).map Grid.toRows)
private def box27141_12_gram16_right : Option (Grid 12) := box27141_12_gram16_rightRows.map Grid.ofRows
private theorem box27141_12_gram16_right_eq : splitChild? row27141Orientation.signs box27141_12_gram16_run0 0 0 4 6 (-67484119685929) true = box27141_12_gram16_right := by decide +kernel

private def box27141_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram16_left.bind (run row27141Orientation.signs 6 0x8493936463a490a46394a964))).map Grid.toRows)
private def box27141_12_gram17_run0 : Option (Grid 12) := box27141_12_gram17_run0Rows.map Grid.ofRows
private theorem box27141_12_gram17_run0_eq : (box27141_12_gram16_left.bind (run row27141Orientation.signs 6 0x8493936463a490a46394a964)) = box27141_12_gram17_run0 := by decide +kernel

private theorem box27141_12_gram17_run : box27141_12_gram16_left.bind (run row27141Orientation.signs 6 0x8493936463a490a46394a964) = box27141_12_gram17_run0 :=
  box27141_12_gram17_run0_eq

private def box27141_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram17_run0 0 0 1 6 (108500462940774) false).map Grid.toRows)
private def box27141_12_gram17_left : Option (Grid 12) := box27141_12_gram17_leftRows.map Grid.ofRows
private theorem box27141_12_gram17_left_eq : splitChild? row27141Orientation.signs box27141_12_gram17_run0 0 0 1 6 (108500462940774) false = box27141_12_gram17_left := by decide +kernel

private def box27141_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram17_run0 0 0 1 6 (108500462940774) true).map Grid.toRows)
private def box27141_12_gram17_right : Option (Grid 12) := box27141_12_gram17_rightRows.map Grid.ofRows
private theorem box27141_12_gram17_right_eq : splitChild? row27141Orientation.signs box27141_12_gram17_run0 0 0 1 6 (108500462940774) true = box27141_12_gram17_right := by decide +kernel

private def box27141_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram17_left.bind (run row27141Orientation.signs 1 0x4361))).map Grid.toRows)
private def box27141_12_gram18_run0 : Option (Grid 12) := box27141_12_gram18_run0Rows.map Grid.ofRows
private theorem box27141_12_gram18_run0_eq : (box27141_12_gram17_left.bind (run row27141Orientation.signs 1 0x4361)) = box27141_12_gram18_run0 := by decide +kernel

private theorem box27141_12_gram18_run : box27141_12_gram17_left.bind (run row27141Orientation.signs 1 0x4361) = box27141_12_gram18_run0 :=
  box27141_12_gram18_run0_eq

def box27141_12_gram18 : Tree 12 := .close 1 0x4361
private theorem box27141_12_gram18_checked : box27141_12_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram18_run (by decide +kernel)

private def box27141_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram17_right.bind (run row27141Orientation.signs 4 0xb496b69150616031))).map Grid.toRows)
private def box27141_12_gram19_run0 : Option (Grid 12) := box27141_12_gram19_run0Rows.map Grid.ofRows
private theorem box27141_12_gram19_run0_eq : (box27141_12_gram17_right.bind (run row27141Orientation.signs 4 0xb496b69150616031)) = box27141_12_gram19_run0 := by decide +kernel

private theorem box27141_12_gram19_run : box27141_12_gram17_right.bind (run row27141Orientation.signs 4 0xb496b69150616031) = box27141_12_gram19_run0 :=
  box27141_12_gram19_run0_eq

private def box27141_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram19_run0 0 0 4 6 (-74300112719508) false).map Grid.toRows)
private def box27141_12_gram19_left : Option (Grid 12) := box27141_12_gram19_leftRows.map Grid.ofRows
private theorem box27141_12_gram19_left_eq : splitChild? row27141Orientation.signs box27141_12_gram19_run0 0 0 4 6 (-74300112719508) false = box27141_12_gram19_left := by decide +kernel

private def box27141_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram19_run0 0 0 4 6 (-74300112719508) true).map Grid.toRows)
private def box27141_12_gram19_right : Option (Grid 12) := box27141_12_gram19_rightRows.map Grid.ofRows
private theorem box27141_12_gram19_right_eq : splitChild? row27141Orientation.signs box27141_12_gram19_run0 0 0 4 6 (-74300112719508) true = box27141_12_gram19_right := by decide +kernel

private def box27141_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram19_left.bind (run row27141Orientation.signs 32 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463a263763298b1a861826132a0ba90a28773a6b1a58694b084a863846398b18261ba90b4903250b1a58694b08476a298b1b091809152615061ba90b4902160b1a5b084a9648463a263a653a0439043b0918631ba90b49086948094a964a3649364a06490648463a65360435361b06163418631b06563a460a486946394a364a164))).map Grid.toRows)
private def box27141_12_gram20_run0 : Option (Grid 12) := box27141_12_gram20_run0Rows.map Grid.ofRows
private theorem box27141_12_gram20_run0_eq : (box27141_12_gram19_left.bind (run row27141Orientation.signs 32 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463a263763298b1a861826132a0ba90a28773a6b1a58694b084a863846398b18261ba90b4903250b1a58694b08476a298b1b091809152615061ba90b4902160b1a5b084a9648463a263a653a0439043b0918631ba90b49086948094a964a3649364a06490648463a65360435361b06163418631b06563a460a486946394a364a164)) = box27141_12_gram20_run0 := by decide +kernel

private def box27141_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram20_run0.bind (run row27141Orientation.signs 32 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463a263763298b1a861826132a0ba90a28773a6b1a58694b084a863846398b18261ba90b4903250b1a58694b08476a298b1b091809152615061ba90b4902160b1a5))).map Grid.toRows)
private def box27141_12_gram20_run32 : Option (Grid 12) := box27141_12_gram20_run32Rows.map Grid.ofRows
private theorem box27141_12_gram20_run32_eq : (box27141_12_gram20_run0.bind (run row27141Orientation.signs 32 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463a263763298b1a861826132a0ba90a28773a6b1a58694b084a863846398b18261ba90b4903250b1a58694b08476a298b1b091809152615061ba90b4902160b1a5)) = box27141_12_gram20_run32 := by decide +kernel

private def box27141_12_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram20_run32.bind (run row27141Orientation.signs 16 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463))).map Grid.toRows)
private def box27141_12_gram20_run64 : Option (Grid 12) := box27141_12_gram20_run64Rows.map Grid.ofRows
private theorem box27141_12_gram20_run64_eq : (box27141_12_gram20_run32.bind (run row27141Orientation.signs 16 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463)) = box27141_12_gram20_run64 := by decide +kernel

private theorem box27141_12_gram20_run : box27141_12_gram19_left.bind (run row27141Orientation.signs 80 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463a263763298b1a861826132a0ba90a28773a6b1a58694b084a863846398b18261ba90b4903250b1a58694b08476a298b1b091809152615061ba90b4902160b1a5b084a9648463a263a653a0439043b0918631ba90b49086948094a964a3649364a06490648463a65360435361b06163418631b06563a460a486946394a364a164) = box27141_12_gram20_run64 :=
  run_from_eq row27141Orientation.signs 32 48 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463a263763298b1a861826132a0ba90a28773a6b1a58694b084a863846398b18261ba90b4903250b1a58694b08476a298b1b091809152615061ba90b4902160b1a5b084a9648463a263a653a0439043b0918631ba90b49086948094a964a3649364a06490648463a65360435361b06163418631b06563a460a486946394a364a164 box27141_12_gram20_run0_eq (run_from_eq row27141Orientation.signs 32 16 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463a263763298b1a861826132a0ba90a28773a6b1a58694b084a863846398b18261ba90b4903250b1a58694b08476a298b1b091809152615061ba90b4902160b1a5 box27141_12_gram20_run32_eq (box27141_12_gram20_run64_eq))

def box27141_12_gram20 : Tree 12 := .close 80 0xa29882a792a6a87686948463a263763298b1a86132a0a2877386b1a586948463a263763298b1a861826132a0ba90a28773a6b1a58694b084a863846398b18261ba90b4903250b1a58694b08476a298b1b091809152615061ba90b4902160b1a5b084a9648463a263a653a0439043b0918631ba90b49086948094a964a3649364a06490648463a65360435361b06163418631b06563a460a486946394a364a164
private theorem box27141_12_gram20_checked : box27141_12_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram20_run (by decide +kernel)

private def box27141_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram19_right.bind (run row27141Orientation.signs 26 0x21b882a7b296b165b684a2649264a86384634263a653b490426021608640b0658694639480946094906484638653536163416041))).map Grid.toRows)
private def box27141_12_gram21_run0 : Option (Grid 12) := box27141_12_gram21_run0Rows.map Grid.ofRows
private theorem box27141_12_gram21_run0_eq : (box27141_12_gram19_right.bind (run row27141Orientation.signs 26 0x21b882a7b296b165b684a2649264a86384634263a653b490426021608640b0658694639480946094906484638653536163416041)) = box27141_12_gram21_run0 := by decide +kernel

private theorem box27141_12_gram21_run : box27141_12_gram19_right.bind (run row27141Orientation.signs 26 0x21b882a7b296b165b684a2649264a86384634263a653b490426021608640b0658694639480946094906484638653536163416041) = box27141_12_gram21_run0 :=
  box27141_12_gram21_run0_eq

def box27141_12_gram21 : Tree 12 := .close 26 0x21b882a7b296b165b684a2649264a86384634263a653b490426021608640b0658694639480946094906484638653536163416041
private theorem box27141_12_gram21_checked : box27141_12_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram21_run (by decide +kernel)

def box27141_12_gram19 : Tree 12 := .split 4 0xb496b69150616031 4 6 (-74300112719508) box27141_12_gram20 box27141_12_gram21
private theorem box27141_12_gram19_checked : box27141_12_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram19_run box27141_12_gram19_left_eq box27141_12_gram19_right_eq box27141_12_gram20_checked box27141_12_gram21_checked

def box27141_12_gram17 : Tree 12 := .split 6 0x8493936463a490a46394a964 1 6 (108500462940774) box27141_12_gram18 box27141_12_gram19
private theorem box27141_12_gram17_checked : box27141_12_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram17_run box27141_12_gram17_left_eq box27141_12_gram17_right_eq box27141_12_gram18_checked box27141_12_gram19_checked

private def box27141_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram16_right.bind (run row27141Orientation.signs 31 0x86b4b684846386b1b691b681b4818641b4909140b165b06581649064846361439043604386b1b68150618641864093a686946394a9648463865360436341))).map Grid.toRows)
private def box27141_12_gram22_run0 : Option (Grid 12) := box27141_12_gram22_run0Rows.map Grid.ofRows
private theorem box27141_12_gram22_run0_eq : (box27141_12_gram16_right.bind (run row27141Orientation.signs 31 0x86b4b684846386b1b691b681b4818641b4909140b165b06581649064846361439043604386b1b68150618641864093a686946394a9648463865360436341)) = box27141_12_gram22_run0 := by decide +kernel

private theorem box27141_12_gram22_run : box27141_12_gram16_right.bind (run row27141Orientation.signs 31 0x86b4b684846386b1b691b681b4818641b4909140b165b06581649064846361439043604386b1b68150618641864093a686946394a9648463865360436341) = box27141_12_gram22_run0 :=
  box27141_12_gram22_run0_eq

def box27141_12_gram22 : Tree 12 := .close 31 0x86b4b684846386b1b691b681b4818641b4909140b165b06581649064846361439043604386b1b68150618641864093a686946394a9648463865360436341
private theorem box27141_12_gram22_checked : box27141_12_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram22_run (by decide +kernel)

def box27141_12_gram16 : Tree 12 := .split 2 0x86b9b691 4 6 (-67484119685929) box27141_12_gram17 box27141_12_gram22
private theorem box27141_12_gram16_checked : box27141_12_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram16_run box27141_12_gram16_left_eq box27141_12_gram16_right_eq box27141_12_gram17_checked box27141_12_gram22_checked

def box27141_12_gram14 : Tree 12 := .split 4 0x639493a463a4a964 1 6 (97379342164345) box27141_12_gram15 box27141_12_gram16
private theorem box27141_12_gram14_checked : box27141_12_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram14_run box27141_12_gram14_left_eq box27141_12_gram14_right_eq box27141_12_gram15_checked box27141_12_gram16_checked

private def box27141_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram13_right.bind (run row27141Orientation.signs 28 0x86b486408430b410b0648064846386b1b640b41086b9b061b640b06550616041863184a36043a861634186b98653b6a163a1ba416394a164))).map Grid.toRows)
private def box27141_12_gram23_run0 : Option (Grid 12) := box27141_12_gram23_run0Rows.map Grid.ofRows
private theorem box27141_12_gram23_run0_eq : (box27141_12_gram13_right.bind (run row27141Orientation.signs 28 0x86b486408430b410b0648064846386b1b640b41086b9b061b640b06550616041863184a36043a861634186b98653b6a163a1ba416394a164)) = box27141_12_gram23_run0 := by decide +kernel

private theorem box27141_12_gram23_run : box27141_12_gram13_right.bind (run row27141Orientation.signs 28 0x86b486408430b410b0648064846386b1b640b41086b9b061b640b06550616041863184a36043a861634186b98653b6a163a1ba416394a164) = box27141_12_gram23_run0 :=
  box27141_12_gram23_run0_eq

def box27141_12_gram23 : Tree 12 := .close 28 0x86b486408430b410b0648064846386b1b640b41086b9b061b640b06550616041863184a36043a861634186b98653b6a163a1ba416394a164
private theorem box27141_12_gram23_checked : box27141_12_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram23_run (by decide +kernel)

def box27141_12_gram13 : Tree 12 := .split 0 0x0 4 6 (-53852133618772) box27141_12_gram14 box27141_12_gram23
private theorem box27141_12_gram13_checked : box27141_12_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram13_run box27141_12_gram13_left_eq box27141_12_gram13_right_eq box27141_12_gram14_checked box27141_12_gram23_checked

def box27141_12_gram11 : Tree 12 := .split 0 0x0 1 6 (75137100611486) box27141_12_gram12 box27141_12_gram13
private theorem box27141_12_gram11_checked : box27141_12_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram11_run box27141_12_gram11_left_eq box27141_12_gram11_right_eq box27141_12_gram12_checked box27141_12_gram13_checked

def box27141_12_gram1 : Tree 12 := .split 0 0x0 4 6 (-81116105753086) box27141_12_gram2 box27141_12_gram11
theorem box27141_12_gram1_checked : box27141_12_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram1_run box27141_12_gram1_left_eq box27141_12_gram1_right_eq box27141_12_gram2_checked box27141_12_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
