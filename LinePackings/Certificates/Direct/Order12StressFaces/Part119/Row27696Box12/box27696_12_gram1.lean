module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.Bounds

/-! # Gram checks for row 27696 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b2))).map Grid.toRows)
private def box27696_12_gram1_run0 : Option (Grid 12) := box27696_12_gram1_run0Rows.map Grid.ofRows
private theorem box27696_12_gram1_run0_eq : (box27696_12_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b2)) = box27696_12_gram1_run0 := by decide +kernel

private theorem box27696_12_gram1_run : box27696_12_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b2) = box27696_12_gram1_run0 :=
  box27696_12_gram1_run0_eq

private def box27696_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram1_run0 0 0 6 7 (82205932122089) false).map Grid.toRows)
private def box27696_12_gram1_left : Option (Grid 12) := box27696_12_gram1_leftRows.map Grid.ofRows
private theorem box27696_12_gram1_left_eq : splitChild? row27696Orientation.signs box27696_12_gram1_run0 0 0 6 7 (82205932122089) false = box27696_12_gram1_left := by decide +kernel

private def box27696_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram1_run0 0 0 6 7 (82205932122089) true).map Grid.toRows)
private def box27696_12_gram1_right : Option (Grid 12) := box27696_12_gram1_rightRows.map Grid.ofRows
private theorem box27696_12_gram1_right_eq : splitChild? row27696Orientation.signs box27696_12_gram1_run0 0 0 6 7 (82205932122089) true = box27696_12_gram1_right := by decide +kernel

private def box27696_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram1_left.bind (run row27696Orientation.signs 2 0x75bab576))).map Grid.toRows)
private def box27696_12_gram2_run0 : Option (Grid 12) := box27696_12_gram2_run0Rows.map Grid.ofRows
private theorem box27696_12_gram2_run0_eq : (box27696_12_gram1_left.bind (run row27696Orientation.signs 2 0x75bab576)) = box27696_12_gram2_run0 := by decide +kernel

private theorem box27696_12_gram2_run : box27696_12_gram1_left.bind (run row27696Orientation.signs 2 0x75bab576) = box27696_12_gram2_run0 :=
  box27696_12_gram2_run0_eq

private def box27696_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram2_run0 0 0 7 11 (-137412251574123) false).map Grid.toRows)
private def box27696_12_gram2_left : Option (Grid 12) := box27696_12_gram2_leftRows.map Grid.ofRows
private theorem box27696_12_gram2_left_eq : splitChild? row27696Orientation.signs box27696_12_gram2_run0 0 0 7 11 (-137412251574123) false = box27696_12_gram2_left := by decide +kernel

private def box27696_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram2_run0 0 0 7 11 (-137412251574123) true).map Grid.toRows)
private def box27696_12_gram2_right : Option (Grid 12) := box27696_12_gram2_rightRows.map Grid.ofRows
private theorem box27696_12_gram2_right_eq : splitChild? row27696Orientation.signs box27696_12_gram2_run0 0 0 7 11 (-137412251574123) true = box27696_12_gram2_right := by decide +kernel

private def box27696_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7))).map Grid.toRows)
private def box27696_12_gram3_run0 : Option (Grid 12) := box27696_12_gram3_run0Rows.map Grid.ofRows
private theorem box27696_12_gram3_run0_eq : (box27696_12_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7)) = box27696_12_gram3_run0 := by decide +kernel

private theorem box27696_12_gram3_run : box27696_12_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7) = box27696_12_gram3_run0 :=
  box27696_12_gram3_run0_eq

def box27696_12_gram3 : Tree 12 := .close 2 0x412042b7
private theorem box27696_12_gram3_checked : box27696_12_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram3_run (by decide +kernel)

private def box27696_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram2_right.bind (run row27696Orientation.signs 11 0x75bab58775bab58775bab58785ba75bab58785baa8b7))).map Grid.toRows)
private def box27696_12_gram4_run0 : Option (Grid 12) := box27696_12_gram4_run0Rows.map Grid.ofRows
private theorem box27696_12_gram4_run0_eq : (box27696_12_gram2_right.bind (run row27696Orientation.signs 11 0x75bab58775bab58775bab58785ba75bab58785baa8b7)) = box27696_12_gram4_run0 := by decide +kernel

private theorem box27696_12_gram4_run : box27696_12_gram2_right.bind (run row27696Orientation.signs 11 0x75bab58775bab58775bab58785ba75bab58785baa8b7) = box27696_12_gram4_run0 :=
  box27696_12_gram4_run0_eq

private def box27696_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram4_run0 0 0 6 7 (55023854149607) false).map Grid.toRows)
private def box27696_12_gram4_left : Option (Grid 12) := box27696_12_gram4_leftRows.map Grid.ofRows
private theorem box27696_12_gram4_left_eq : splitChild? row27696Orientation.signs box27696_12_gram4_run0 0 0 6 7 (55023854149607) false = box27696_12_gram4_left := by decide +kernel

private def box27696_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram4_run0 0 0 6 7 (55023854149607) true).map Grid.toRows)
private def box27696_12_gram4_right : Option (Grid 12) := box27696_12_gram4_rightRows.map Grid.ofRows
private theorem box27696_12_gram4_right_eq : splitChild? row27696Orientation.signs box27696_12_gram4_run0 0 0 6 7 (55023854149607) true = box27696_12_gram4_right := by decide +kernel

private def box27696_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram4_left.bind (run row27696Orientation.signs 5 0xb387b396738663757365))).map Grid.toRows)
private def box27696_12_gram5_run0 : Option (Grid 12) := box27696_12_gram5_run0Rows.map Grid.ofRows
private theorem box27696_12_gram5_run0_eq : (box27696_12_gram4_left.bind (run row27696Orientation.signs 5 0xb387b396738663757365)) = box27696_12_gram5_run0 := by decide +kernel

private theorem box27696_12_gram5_run : box27696_12_gram4_left.bind (run row27696Orientation.signs 5 0xb387b396738663757365) = box27696_12_gram5_run0 :=
  box27696_12_gram5_run0_eq

def box27696_12_gram5 : Tree 12 := .close 5 0xb387b396738663757365
private theorem box27696_12_gram5_checked : box27696_12_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram5_run (by decide +kernel)

private def box27696_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram4_right.bind (run row27696Orientation.signs 1 0x97b6))).map Grid.toRows)
private def box27696_12_gram6_run0 : Option (Grid 12) := box27696_12_gram6_run0Rows.map Grid.ofRows
private theorem box27696_12_gram6_run0_eq : (box27696_12_gram4_right.bind (run row27696Orientation.signs 1 0x97b6)) = box27696_12_gram6_run0 := by decide +kernel

private theorem box27696_12_gram6_run : box27696_12_gram4_right.bind (run row27696Orientation.signs 1 0x97b6) = box27696_12_gram6_run0 :=
  box27696_12_gram6_run0_eq

private def box27696_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram6_run0 0 0 7 11 (-123545223512920) false).map Grid.toRows)
private def box27696_12_gram6_left : Option (Grid 12) := box27696_12_gram6_leftRows.map Grid.ofRows
private theorem box27696_12_gram6_left_eq : splitChild? row27696Orientation.signs box27696_12_gram6_run0 0 0 7 11 (-123545223512920) false = box27696_12_gram6_left := by decide +kernel

private def box27696_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram6_run0 0 0 7 11 (-123545223512920) true).map Grid.toRows)
private def box27696_12_gram6_right : Option (Grid 12) := box27696_12_gram6_rightRows.map Grid.ofRows
private theorem box27696_12_gram6_right_eq : splitChild? row27696Orientation.signs box27696_12_gram6_run0 0 0 7 11 (-123545223512920) true = box27696_12_gram6_right := by decide +kernel

private def box27696_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram6_left.bind (run row27696Orientation.signs 18 0xa396a386a695a395a985a68563759573985385ba75baa3b873b8a8b7b5a7b397b58797b6))).map Grid.toRows)
private def box27696_12_gram7_run0 : Option (Grid 12) := box27696_12_gram7_run0Rows.map Grid.ofRows
private theorem box27696_12_gram7_run0_eq : (box27696_12_gram6_left.bind (run row27696Orientation.signs 18 0xa396a386a695a395a985a68563759573985385ba75baa3b873b8a8b7b5a7b397b58797b6)) = box27696_12_gram7_run0 := by decide +kernel

private theorem box27696_12_gram7_run : box27696_12_gram6_left.bind (run row27696Orientation.signs 18 0xa396a386a695a395a985a68563759573985385ba75baa3b873b8a8b7b5a7b397b58797b6) = box27696_12_gram7_run0 :=
  box27696_12_gram7_run0_eq

def box27696_12_gram7 : Tree 12 := .close 18 0xa396a386a695a395a985a68563759573985385ba75baa3b873b8a8b7b5a7b397b58797b6
private theorem box27696_12_gram7_checked : box27696_12_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram7_run (by decide +kernel)

private def box27696_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram6_right.bind (run row27696Orientation.signs 32 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a653865375ba85a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a65375ba85a973b8b3a8b58795b6a3865386a39598756375a3659853a65375ba85a973b8a698b398b58795b6a38698759853a65375ba85a9a698b587a38698759853a65385baa3b8a8b7a6b7))).map Grid.toRows)
private def box27696_12_gram8_run0 : Option (Grid 12) := box27696_12_gram8_run0Rows.map Grid.ofRows
private theorem box27696_12_gram8_run0_eq : (box27696_12_gram6_right.bind (run row27696Orientation.signs 32 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a653865375ba85a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a65375ba85a973b8b3a8b58795b6a3865386a39598756375a3659853a65375ba85a973b8a698b398b58795b6a38698759853a65375ba85a9a698b587a38698759853a65385baa3b8a8b7a6b7)) = box27696_12_gram8_run0 := by decide +kernel

private def box27696_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram8_run0.bind (run row27696Orientation.signs 32 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a653865375ba85a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a65375ba85a973b8b3a8b587))).map Grid.toRows)
private def box27696_12_gram8_run32 : Option (Grid 12) := box27696_12_gram8_run32Rows.map Grid.ofRows
private theorem box27696_12_gram8_run32_eq : (box27696_12_gram8_run0.bind (run row27696Orientation.signs 32 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a653865375ba85a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a65375ba85a973b8b3a8b587)) = box27696_12_gram8_run32 := by decide +kernel

private def box27696_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram8_run32.bind (run row27696Orientation.signs 32 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b6))).map Grid.toRows)
private def box27696_12_gram8_run64 : Option (Grid 12) := box27696_12_gram8_run64Rows.map Grid.ofRows
private theorem box27696_12_gram8_run64_eq : (box27696_12_gram8_run32.bind (run row27696Orientation.signs 32 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b6)) = box27696_12_gram8_run64 := by decide +kernel

private def box27696_12_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram8_run64.bind (run row27696Orientation.signs 10 0x865385a963a953a995a89586a38698a5a895a395))).map Grid.toRows)
private def box27696_12_gram8_run96 : Option (Grid 12) := box27696_12_gram8_run96Rows.map Grid.ofRows
private theorem box27696_12_gram8_run96_eq : (box27696_12_gram8_run64.bind (run row27696Orientation.signs 10 0x865385a963a953a995a89586a38698a5a895a395)) = box27696_12_gram8_run96 := by decide +kernel

private theorem box27696_12_gram8_run : box27696_12_gram6_right.bind (run row27696Orientation.signs 106 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a653865375ba85a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a65375ba85a973b8b3a8b58795b6a3865386a39598756375a3659853a65375ba85a973b8a698b398b58795b6a38698759853a65375ba85a9a698b587a38698759853a65385baa3b8a8b7a6b7) = box27696_12_gram8_run96 :=
  run_from_eq row27696Orientation.signs 32 74 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a653865375ba85a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a65375ba85a973b8b3a8b58795b6a3865386a39598756375a3659853a65375ba85a973b8a698b398b58795b6a38698759853a65375ba85a9a698b587a38698759853a65385baa3b8a8b7a6b7 box27696_12_gram8_run0_eq (run_from_eq row27696Orientation.signs 32 42 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a653865375ba85a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a65375ba85a973b8b3a8b587 box27696_12_gram8_run32_eq (run_from_eq row27696Orientation.signs 32 10 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b6 box27696_12_gram8_run64_eq (box27696_12_gram8_run96_eq)))

def box27696_12_gram8 : Tree 12 := .close 106 0x865385a963a953a995a89586a38698a5a895a395a985637595a3a67385639853a653865385a963a953a973b8a9b698a6b3969586a386a395637595a3a67385639853a653865375ba85a963a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a653865375ba85a973b8b587a9b695b698a6b396a3865376a3956375a67385639853a65375ba85a973b8b3a8b58795b6a3865386a39598756375a3659853a65375ba85a973b8a698b398b58795b6a38698759853a65375ba85a9a698b587a38698759853a65385baa3b8a8b7a6b7
private theorem box27696_12_gram8_checked : box27696_12_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram8_run (by decide +kernel)

def box27696_12_gram6 : Tree 12 := .split 1 0x97b6 7 11 (-123545223512920) box27696_12_gram7 box27696_12_gram8
private theorem box27696_12_gram6_checked : box27696_12_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram6_run box27696_12_gram6_left_eq box27696_12_gram6_right_eq box27696_12_gram7_checked box27696_12_gram8_checked

def box27696_12_gram4 : Tree 12 := .split 11 0x75bab58775bab58775bab58785ba75bab58785baa8b7 6 7 (55023854149607) box27696_12_gram5 box27696_12_gram6
private theorem box27696_12_gram4_checked : box27696_12_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram4_run box27696_12_gram4_left_eq box27696_12_gram4_right_eq box27696_12_gram5_checked box27696_12_gram6_checked

def box27696_12_gram2 : Tree 12 := .split 2 0x75bab576 7 11 (-137412251574123) box27696_12_gram3 box27696_12_gram4
private theorem box27696_12_gram2_checked : box27696_12_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram2_run box27696_12_gram2_left_eq box27696_12_gram2_right_eq box27696_12_gram3_checked box27696_12_gram4_checked

private def box27696_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram1_right.bind (run row27696Orientation.signs 32 0x90759074975370626031403175ba63b973b8b3a75397b38797b6b796739543956184975376b1435175ba73b854b784a7b3a797b6b796a386a395a47571b476b1546175baa8b7a6b764b7a39797b695b6b7967186b576b17661846472))).map Grid.toRows)
private def box27696_12_gram9_run0 : Option (Grid 12) := box27696_12_gram9_run0Rows.map Grid.ofRows
private theorem box27696_12_gram9_run0_eq : (box27696_12_gram1_right.bind (run row27696Orientation.signs 32 0x90759074975370626031403175ba63b973b8b3a75397b38797b6b796739543956184975376b1435175ba73b854b784a7b3a797b6b796a386a395a47571b476b1546175baa8b7a6b764b7a39797b695b6b7967186b576b17661846472)) = box27696_12_gram9_run0 := by decide +kernel

private def box27696_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram9_run0.bind (run row27696Orientation.signs 14 0x90759074975370626031403175ba63b973b8b3a75397b38797b6b796))).map Grid.toRows)
private def box27696_12_gram9_run32 : Option (Grid 12) := box27696_12_gram9_run32Rows.map Grid.ofRows
private theorem box27696_12_gram9_run32_eq : (box27696_12_gram9_run0.bind (run row27696Orientation.signs 14 0x90759074975370626031403175ba63b973b8b3a75397b38797b6b796)) = box27696_12_gram9_run32 := by decide +kernel

private theorem box27696_12_gram9_run : box27696_12_gram1_right.bind (run row27696Orientation.signs 46 0x90759074975370626031403175ba63b973b8b3a75397b38797b6b796739543956184975376b1435175ba73b854b784a7b3a797b6b796a386a395a47571b476b1546175baa8b7a6b764b7a39797b695b6b7967186b576b17661846472) = box27696_12_gram9_run32 :=
  run_from_eq row27696Orientation.signs 32 14 0x90759074975370626031403175ba63b973b8b3a75397b38797b6b796739543956184975376b1435175ba73b854b784a7b3a797b6b796a386a395a47571b476b1546175baa8b7a6b764b7a39797b695b6b7967186b576b17661846472 box27696_12_gram9_run0_eq (box27696_12_gram9_run32_eq)

def box27696_12_gram9 : Tree 12 := .close 46 0x90759074975370626031403175ba63b973b8b3a75397b38797b6b796739543956184975376b1435175ba73b854b784a7b3a797b6b796a386a395a47571b476b1546175baa8b7a6b764b7a39797b695b6b7967186b576b17661846472
private theorem box27696_12_gram9_checked : box27696_12_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram9_run (by decide +kernel)

def box27696_12_gram1 : Tree 12 := .split 5 0x73b842b7b397b79676b2 6 7 (82205932122089) box27696_12_gram2 box27696_12_gram9
theorem box27696_12_gram1_checked : box27696_12_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram1_run box27696_12_gram1_left_eq box27696_12_gram1_right_eq box27696_12_gram2_checked box27696_12_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
