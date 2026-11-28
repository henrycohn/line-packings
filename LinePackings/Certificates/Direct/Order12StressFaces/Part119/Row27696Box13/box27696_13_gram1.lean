module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

/-! # Gram checks for row 27696 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b4))).map Grid.toRows)
private def box27696_13_gram1_run0 : Option (Grid 12) := box27696_13_gram1_run0Rows.map Grid.ofRows
private theorem box27696_13_gram1_run0_eq : (box27696_13_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b4)) = box27696_13_gram1_run0 := by decide +kernel

private theorem box27696_13_gram1_run : box27696_13_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b4) = box27696_13_gram1_run0 :=
  box27696_13_gram1_run0_eq

private def box27696_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram1_run0 0 0 6 7 (82695729828163) false).map Grid.toRows)
private def box27696_13_gram1_left : Option (Grid 12) := box27696_13_gram1_leftRows.map Grid.ofRows
private theorem box27696_13_gram1_left_eq : splitChild? row27696Orientation.signs box27696_13_gram1_run0 0 0 6 7 (82695729828163) false = box27696_13_gram1_left := by decide +kernel

private def box27696_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram1_run0 0 0 6 7 (82695729828163) true).map Grid.toRows)
private def box27696_13_gram1_right : Option (Grid 12) := box27696_13_gram1_rightRows.map Grid.ofRows
private theorem box27696_13_gram1_right_eq : splitChild? row27696Orientation.signs box27696_13_gram1_run0 0 0 6 7 (82695729828163) true = box27696_13_gram1_right := by decide +kernel

private def box27696_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram1_left.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_13_gram2_run0 : Option (Grid 12) := box27696_13_gram2_run0Rows.map Grid.ofRows
private theorem box27696_13_gram2_run0_eq : (box27696_13_gram1_left.bind (run row27696Orientation.signs 1 0xb576)) = box27696_13_gram2_run0 := by decide +kernel

private theorem box27696_13_gram2_run : box27696_13_gram1_left.bind (run row27696Orientation.signs 1 0xb576) = box27696_13_gram2_run0 :=
  box27696_13_gram2_run0_eq

private def box27696_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram2_run0 0 0 7 11 (-136297551406056) false).map Grid.toRows)
private def box27696_13_gram2_left : Option (Grid 12) := box27696_13_gram2_leftRows.map Grid.ofRows
private theorem box27696_13_gram2_left_eq : splitChild? row27696Orientation.signs box27696_13_gram2_run0 0 0 7 11 (-136297551406056) false = box27696_13_gram2_left := by decide +kernel

private def box27696_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram2_run0 0 0 7 11 (-136297551406056) true).map Grid.toRows)
private def box27696_13_gram2_right : Option (Grid 12) := box27696_13_gram2_rightRows.map Grid.ofRows
private theorem box27696_13_gram2_right_eq : splitChild? row27696Orientation.signs box27696_13_gram2_run0 0 0 7 11 (-136297551406056) true = box27696_13_gram2_right := by decide +kernel

private def box27696_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7))).map Grid.toRows)
private def box27696_13_gram3_run0 : Option (Grid 12) := box27696_13_gram3_run0Rows.map Grid.ofRows
private theorem box27696_13_gram3_run0_eq : (box27696_13_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7)) = box27696_13_gram3_run0 := by decide +kernel

private theorem box27696_13_gram3_run : box27696_13_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7) = box27696_13_gram3_run0 :=
  box27696_13_gram3_run0_eq

def box27696_13_gram3 : Tree 12 := .close 2 0x412042b7
private theorem box27696_13_gram3_checked : box27696_13_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram3_run (by decide +kernel)

private def box27696_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram2_right.bind (run row27696Orientation.signs 10 0x75bab58775bab58785ba75bab58785ba75baa8b7))).map Grid.toRows)
private def box27696_13_gram4_run0 : Option (Grid 12) := box27696_13_gram4_run0Rows.map Grid.ofRows
private theorem box27696_13_gram4_run0_eq : (box27696_13_gram2_right.bind (run row27696Orientation.signs 10 0x75bab58775bab58785ba75bab58785ba75baa8b7)) = box27696_13_gram4_run0 := by decide +kernel

private theorem box27696_13_gram4_run : box27696_13_gram2_right.bind (run row27696Orientation.signs 10 0x75bab58775bab58785ba75bab58785ba75baa8b7) = box27696_13_gram4_run0 :=
  box27696_13_gram4_run0_eq

private def box27696_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram4_run0 0 0 6 7 (55737046043436) false).map Grid.toRows)
private def box27696_13_gram4_left : Option (Grid 12) := box27696_13_gram4_leftRows.map Grid.ofRows
private theorem box27696_13_gram4_left_eq : splitChild? row27696Orientation.signs box27696_13_gram4_run0 0 0 6 7 (55737046043436) false = box27696_13_gram4_left := by decide +kernel

private def box27696_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram4_run0 0 0 6 7 (55737046043436) true).map Grid.toRows)
private def box27696_13_gram4_right : Option (Grid 12) := box27696_13_gram4_rightRows.map Grid.ofRows
private theorem box27696_13_gram4_right_eq : splitChild? row27696Orientation.signs box27696_13_gram4_run0 0 0 6 7 (55737046043436) true = box27696_13_gram4_right := by decide +kernel

private def box27696_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram4_left.bind (run row27696Orientation.signs 15 0x736575ba73b8b5a7b587b39663758563756375ba73b8b587b39685766375))).map Grid.toRows)
private def box27696_13_gram5_run0 : Option (Grid 12) := box27696_13_gram5_run0Rows.map Grid.ofRows
private theorem box27696_13_gram5_run0_eq : (box27696_13_gram4_left.bind (run row27696Orientation.signs 15 0x736575ba73b8b5a7b587b39663758563756375ba73b8b587b39685766375)) = box27696_13_gram5_run0 := by decide +kernel

private theorem box27696_13_gram5_run : box27696_13_gram4_left.bind (run row27696Orientation.signs 15 0x736575ba73b8b5a7b587b39663758563756375ba73b8b587b39685766375) = box27696_13_gram5_run0 :=
  box27696_13_gram5_run0_eq

def box27696_13_gram5 : Tree 12 := .close 15 0x736575ba73b8b5a7b587b39663758563756375ba73b8b587b39685766375
private theorem box27696_13_gram5_checked : box27696_13_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram5_run (by decide +kernel)

private def box27696_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram4_right.bind (run row27696Orientation.signs 1 0x97b6))).map Grid.toRows)
private def box27696_13_gram6_run0 : Option (Grid 12) := box27696_13_gram6_run0Rows.map Grid.ofRows
private theorem box27696_13_gram6_run0_eq : (box27696_13_gram4_right.bind (run row27696Orientation.signs 1 0x97b6)) = box27696_13_gram6_run0 := by decide +kernel

private theorem box27696_13_gram6_run : box27696_13_gram4_right.bind (run row27696Orientation.signs 1 0x97b6) = box27696_13_gram6_run0 :=
  box27696_13_gram6_run0_eq

private def box27696_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram6_run0 0 0 7 11 (-122659350143996) false).map Grid.toRows)
private def box27696_13_gram6_left : Option (Grid 12) := box27696_13_gram6_leftRows.map Grid.ofRows
private theorem box27696_13_gram6_left_eq : splitChild? row27696Orientation.signs box27696_13_gram6_run0 0 0 7 11 (-122659350143996) false = box27696_13_gram6_left := by decide +kernel

private def box27696_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram6_run0 0 0 7 11 (-122659350143996) true).map Grid.toRows)
private def box27696_13_gram6_right : Option (Grid 12) := box27696_13_gram6_rightRows.map Grid.ofRows
private theorem box27696_13_gram6_right_eq : splitChild? row27696Orientation.signs box27696_13_gram6_run0 0 0 7 11 (-122659350143996) true = box27696_13_gram6_right := by decide +kernel

private def box27696_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram6_left.bind (run row27696Orientation.signs 16 0x765375ba63b973b8b387b596b39673956375957375ba73b8b5a7b39797b6b576))).map Grid.toRows)
private def box27696_13_gram7_run0 : Option (Grid 12) := box27696_13_gram7_run0Rows.map Grid.ofRows
private theorem box27696_13_gram7_run0_eq : (box27696_13_gram6_left.bind (run row27696Orientation.signs 16 0x765375ba63b973b8b387b596b39673956375957375ba73b8b5a7b39797b6b576)) = box27696_13_gram7_run0 := by decide +kernel

private theorem box27696_13_gram7_run : box27696_13_gram6_left.bind (run row27696Orientation.signs 16 0x765375ba63b973b8b387b596b39673956375957375ba73b8b5a7b39797b6b576) = box27696_13_gram7_run0 :=
  box27696_13_gram7_run0_eq

def box27696_13_gram7 : Tree 12 := .close 16 0x765375ba63b973b8b387b596b39673956375957375ba73b8b5a7b39797b6b576
private theorem box27696_13_gram7_checked : box27696_13_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram7_run (by decide +kernel)

private def box27696_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram6_right.bind (run row27696Orientation.signs 7 0x75bab58775bab587985385baa8b7))).map Grid.toRows)
private def box27696_13_gram8_run0 : Option (Grid 12) := box27696_13_gram8_run0Rows.map Grid.ofRows
private theorem box27696_13_gram8_run0_eq : (box27696_13_gram6_right.bind (run row27696Orientation.signs 7 0x75bab58775bab587985385baa8b7)) = box27696_13_gram8_run0 := by decide +kernel

private theorem box27696_13_gram8_run : box27696_13_gram6_right.bind (run row27696Orientation.signs 7 0x75bab58775bab587985385baa8b7) = box27696_13_gram8_run0 :=
  box27696_13_gram8_run0_eq

private def box27696_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram8_run0 0 0 6 7 (69216387935799) false).map Grid.toRows)
private def box27696_13_gram8_left : Option (Grid 12) := box27696_13_gram8_leftRows.map Grid.ofRows
private theorem box27696_13_gram8_left_eq : splitChild? row27696Orientation.signs box27696_13_gram8_run0 0 0 6 7 (69216387935799) false = box27696_13_gram8_left := by decide +kernel

private def box27696_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram8_run0 0 0 6 7 (69216387935799) true).map Grid.toRows)
private def box27696_13_gram8_right : Option (Grid 12) := box27696_13_gram8_rightRows.map Grid.ofRows
private theorem box27696_13_gram8_right_eq : splitChild? row27696Orientation.signs box27696_13_gram8_run0 0 0 6 7 (69216387935799) true = box27696_13_gram8_right := by decide +kernel

private def box27696_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram8_left.bind (run row27696Orientation.signs 32 0xb387b39673966375976595737563975375ba73b8b587b396b5769576537663758563975375ba73b8b398b58795b6b576987563758563985385ba75ba86b7b58797b695b6b57653766375))).map Grid.toRows)
private def box27696_13_gram9_run0 : Option (Grid 12) := box27696_13_gram9_run0Rows.map Grid.ofRows
private theorem box27696_13_gram9_run0_eq : (box27696_13_gram8_left.bind (run row27696Orientation.signs 32 0xb387b39673966375976595737563975375ba73b8b587b396b5769576537663758563975375ba73b8b398b58795b6b576987563758563985385ba75ba86b7b58797b695b6b57653766375)) = box27696_13_gram9_run0 := by decide +kernel

private def box27696_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram9_run0.bind (run row27696Orientation.signs 5 0xb387b396739663759765))).map Grid.toRows)
private def box27696_13_gram9_run32 : Option (Grid 12) := box27696_13_gram9_run32Rows.map Grid.ofRows
private theorem box27696_13_gram9_run32_eq : (box27696_13_gram9_run0.bind (run row27696Orientation.signs 5 0xb387b396739663759765)) = box27696_13_gram9_run32 := by decide +kernel

private theorem box27696_13_gram9_run : box27696_13_gram8_left.bind (run row27696Orientation.signs 37 0xb387b39673966375976595737563975375ba73b8b587b396b5769576537663758563975375ba73b8b398b58795b6b576987563758563985385ba75ba86b7b58797b695b6b57653766375) = box27696_13_gram9_run32 :=
  run_from_eq row27696Orientation.signs 32 5 0xb387b39673966375976595737563975375ba73b8b587b396b5769576537663758563975375ba73b8b398b58795b6b576987563758563985385ba75ba86b7b58797b695b6b57653766375 box27696_13_gram9_run0_eq (box27696_13_gram9_run32_eq)

def box27696_13_gram9 : Tree 12 := .close 37 0xb387b39673966375976595737563975375ba73b8b587b396b5769576537663758563975375ba73b8b398b58795b6b576987563758563985385ba75ba86b7b58797b695b6b57653766375
private theorem box27696_13_gram9_checked : box27696_13_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram9_run (by decide +kernel)

private def box27696_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram8_right.bind (run row27696Orientation.signs 32 0x7352325153215230213075ba32b932b75397b387b596b396b296957692765276739563759573975375ba73b863975397b596b3969576b37663759573975350315021213075ba32a973b8b3a763975397b5969576b376a39563759573975373b8b3a8b3a7a386a395a9b2a287827686b982b7b2969276987575ba82a9a3975297a68797b695b6b5769276))).map Grid.toRows)
private def box27696_13_gram10_run0 : Option (Grid 12) := box27696_13_gram10_run0Rows.map Grid.ofRows
private theorem box27696_13_gram10_run0_eq : (box27696_13_gram8_right.bind (run row27696Orientation.signs 32 0x7352325153215230213075ba32b932b75397b387b596b396b296957692765276739563759573975375ba73b863975397b596b3969576b37663759573975350315021213075ba32a973b8b3a763975397b5969576b376a39563759573975373b8b3a8b3a7a386a395a9b2a287827686b982b7b2969276987575ba82a9a3975297a68797b695b6b5769276)) = box27696_13_gram10_run0 := by decide +kernel

private def box27696_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram10_run0.bind (run row27696Orientation.signs 32 0x7352325153215230213075ba32b932b75397b387b596b396b296957692765276739563759573975375ba73b863975397b596b3969576b37663759573975350315021213075ba32a973b8))).map Grid.toRows)
private def box27696_13_gram10_run32 : Option (Grid 12) := box27696_13_gram10_run32Rows.map Grid.ofRows
private theorem box27696_13_gram10_run32_eq : (box27696_13_gram10_run0.bind (run row27696Orientation.signs 32 0x7352325153215230213075ba32b932b75397b387b596b396b296957692765276739563759573975375ba73b863975397b596b3969576b37663759573975350315021213075ba32a973b8)) = box27696_13_gram10_run32 := by decide +kernel

private def box27696_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram10_run32.bind (run row27696Orientation.signs 5 0x73523251532152302130))).map Grid.toRows)
private def box27696_13_gram10_run64 : Option (Grid 12) := box27696_13_gram10_run64Rows.map Grid.ofRows
private theorem box27696_13_gram10_run64_eq : (box27696_13_gram10_run32.bind (run row27696Orientation.signs 5 0x73523251532152302130)) = box27696_13_gram10_run64 := by decide +kernel

private theorem box27696_13_gram10_run : box27696_13_gram8_right.bind (run row27696Orientation.signs 69 0x7352325153215230213075ba32b932b75397b387b596b396b296957692765276739563759573975375ba73b863975397b596b3969576b37663759573975350315021213075ba32a973b8b3a763975397b5969576b376a39563759573975373b8b3a8b3a7a386a395a9b2a287827686b982b7b2969276987575ba82a9a3975297a68797b695b6b5769276) = box27696_13_gram10_run64 :=
  run_from_eq row27696Orientation.signs 32 37 0x7352325153215230213075ba32b932b75397b387b596b396b296957692765276739563759573975375ba73b863975397b596b3969576b37663759573975350315021213075ba32a973b8b3a763975397b5969576b376a39563759573975373b8b3a8b3a7a386a395a9b2a287827686b982b7b2969276987575ba82a9a3975297a68797b695b6b5769276 box27696_13_gram10_run0_eq (run_from_eq row27696Orientation.signs 32 5 0x7352325153215230213075ba32b932b75397b387b596b396b296957692765276739563759573975375ba73b863975397b596b3969576b37663759573975350315021213075ba32a973b8 box27696_13_gram10_run32_eq (box27696_13_gram10_run64_eq))

def box27696_13_gram10 : Tree 12 := .close 69 0x7352325153215230213075ba32b932b75397b387b596b396b296957692765276739563759573975375ba73b863975397b596b3969576b37663759573975350315021213075ba32a973b8b3a763975397b5969576b376a39563759573975373b8b3a8b3a7a386a395a9b2a287827686b982b7b2969276987575ba82a9a3975297a68797b695b6b5769276
private theorem box27696_13_gram10_checked : box27696_13_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram10_run (by decide +kernel)

def box27696_13_gram8 : Tree 12 := .split 7 0x75bab58775bab587985385baa8b7 6 7 (69216387935799) box27696_13_gram9 box27696_13_gram10
private theorem box27696_13_gram8_checked : box27696_13_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram8_run box27696_13_gram8_left_eq box27696_13_gram8_right_eq box27696_13_gram9_checked box27696_13_gram10_checked

def box27696_13_gram6 : Tree 12 := .split 1 0x97b6 7 11 (-122659350143996) box27696_13_gram7 box27696_13_gram8
private theorem box27696_13_gram6_checked : box27696_13_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram6_run box27696_13_gram6_left_eq box27696_13_gram6_right_eq box27696_13_gram7_checked box27696_13_gram8_checked

def box27696_13_gram4 : Tree 12 := .split 10 0x75bab58775bab58785ba75bab58785ba75baa8b7 6 7 (55737046043436) box27696_13_gram5 box27696_13_gram6
private theorem box27696_13_gram4_checked : box27696_13_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram4_run box27696_13_gram4_left_eq box27696_13_gram4_right_eq box27696_13_gram5_checked box27696_13_gram6_checked

def box27696_13_gram2 : Tree 12 := .split 1 0xb576 7 11 (-136297551406056) box27696_13_gram3 box27696_13_gram4
private theorem box27696_13_gram2_checked : box27696_13_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram2_run box27696_13_gram2_left_eq box27696_13_gram2_right_eq box27696_13_gram3_checked box27696_13_gram4_checked

private def box27696_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram1_right.bind (run row27696Orientation.signs 32 0x96b7975375ba73b8b3a75397b38797b6b796a3867395975375ba76b973b8b3a7a68797b6b796a39576b1a3b8a8b7a39797b695b6b7967186b576b17676b461846472))).map Grid.toRows)
private def box27696_13_gram11_run0 : Option (Grid 12) := box27696_13_gram11_run0Rows.map Grid.ofRows
private theorem box27696_13_gram11_run0_eq : (box27696_13_gram1_right.bind (run row27696Orientation.signs 32 0x96b7975375ba73b8b3a75397b38797b6b796a3867395975375ba76b973b8b3a7a68797b6b796a39576b1a3b8a8b7a39797b695b6b7967186b576b17676b461846472)) = box27696_13_gram11_run0 := by decide +kernel

private def box27696_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram11_run0.bind (run row27696Orientation.signs 1 0x96b7))).map Grid.toRows)
private def box27696_13_gram11_run32 : Option (Grid 12) := box27696_13_gram11_run32Rows.map Grid.ofRows
private theorem box27696_13_gram11_run32_eq : (box27696_13_gram11_run0.bind (run row27696Orientation.signs 1 0x96b7)) = box27696_13_gram11_run32 := by decide +kernel

private theorem box27696_13_gram11_run : box27696_13_gram1_right.bind (run row27696Orientation.signs 33 0x96b7975375ba73b8b3a75397b38797b6b796a3867395975375ba76b973b8b3a7a68797b6b796a39576b1a3b8a8b7a39797b695b6b7967186b576b17676b461846472) = box27696_13_gram11_run32 :=
  run_from_eq row27696Orientation.signs 32 1 0x96b7975375ba73b8b3a75397b38797b6b796a3867395975375ba76b973b8b3a7a68797b6b796a39576b1a3b8a8b7a39797b695b6b7967186b576b17676b461846472 box27696_13_gram11_run0_eq (box27696_13_gram11_run32_eq)

def box27696_13_gram11 : Tree 12 := .close 33 0x96b7975375ba73b8b3a75397b38797b6b796a3867395975375ba76b973b8b3a7a68797b6b796a39576b1a3b8a8b7a39797b695b6b7967186b576b17676b461846472
private theorem box27696_13_gram11_checked : box27696_13_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram11_run (by decide +kernel)

def box27696_13_gram1 : Tree 12 := .split 5 0x73b842b7b397b79676b4 6 7 (82695729828163) box27696_13_gram2 box27696_13_gram11
theorem box27696_13_gram1_checked : box27696_13_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram1_run box27696_13_gram1_left_eq box27696_13_gram1_right_eq box27696_13_gram2_checked box27696_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
