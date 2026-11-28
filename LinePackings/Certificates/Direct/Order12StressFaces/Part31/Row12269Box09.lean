module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12269_9_start : Option (Grid 12) := box12269_9_startRows.map Grid.ofRows
private theorem box12269_9_start_eq : (some (angleStart row12269Pattern row12269Cuts (207112806300908, 207482242207841))) = box12269_9_start := by decide +kernel

private def box12269_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_start.bind (run row12269Orientation.signs 3 0x40313210b1a4))).map Grid.toRows)
private def box12269_9_gram0_run0 : Option (Grid 12) := box12269_9_gram0_run0Rows.map Grid.ofRows
private theorem box12269_9_gram0_run0_eq : (box12269_9_start.bind (run row12269Orientation.signs 3 0x40313210b1a4)) = box12269_9_gram0_run0 := by decide +kernel

private theorem box12269_9_gram0_run : box12269_9_start.bind (run row12269Orientation.signs 3 0x40313210b1a4) = box12269_9_gram0_run0 :=
  box12269_9_gram0_run0_eq

private def box12269_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram0_run0 0 0 3 6 (115399824534877) false).map Grid.toRows)
private def box12269_9_gram0_left : Option (Grid 12) := box12269_9_gram0_leftRows.map Grid.ofRows
private theorem box12269_9_gram0_left_eq : splitChild? row12269Orientation.signs box12269_9_gram0_run0 0 0 3 6 (115399824534877) false = box12269_9_gram0_left := by decide +kernel

private def box12269_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram0_run0 0 0 3 6 (115399824534877) true).map Grid.toRows)
private def box12269_9_gram0_right : Option (Grid 12) := box12269_9_gram0_rightRows.map Grid.ofRows
private theorem box12269_9_gram0_right_eq : splitChild? row12269Orientation.signs box12269_9_gram0_run0 0 0 3 6 (115399824534877) true = box12269_9_gram0_right := by decide +kernel

private theorem box12269_9_gram1_run : box12269_9_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_9_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_9_gram0_left

private def box12269_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram0_left 0 0 2 8 (-88332935587362) false).map Grid.toRows)
private def box12269_9_gram1_left : Option (Grid 12) := box12269_9_gram1_leftRows.map Grid.ofRows
private theorem box12269_9_gram1_left_eq : splitChild? row12269Orientation.signs box12269_9_gram0_left 0 0 2 8 (-88332935587362) false = box12269_9_gram1_left := by decide +kernel

private def box12269_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram0_left 0 0 2 8 (-88332935587362) true).map Grid.toRows)
private def box12269_9_gram1_right : Option (Grid 12) := box12269_9_gram1_rightRows.map Grid.ofRows
private theorem box12269_9_gram1_right_eq : splitChild? row12269Orientation.signs box12269_9_gram0_left 0 0 2 8 (-88332935587362) true = box12269_9_gram1_right := by decide +kernel

private def box12269_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram1_left.bind (run row12269Orientation.signs 15 0x32b8a2b582b5b285b65282b5b28582b5b285b682658282b5b28582b5b285))).map Grid.toRows)
private def box12269_9_gram2_run0 : Option (Grid 12) := box12269_9_gram2_run0Rows.map Grid.ofRows
private theorem box12269_9_gram2_run0_eq : (box12269_9_gram1_left.bind (run row12269Orientation.signs 15 0x32b8a2b582b5b285b65282b5b28582b5b285b682658282b5b28582b5b285)) = box12269_9_gram2_run0 := by decide +kernel

private theorem box12269_9_gram2_run : box12269_9_gram1_left.bind (run row12269Orientation.signs 15 0x32b8a2b582b5b285b65282b5b28582b5b285b682658282b5b28582b5b285) = box12269_9_gram2_run0 :=
  box12269_9_gram2_run0_eq

private def box12269_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram2_run0 0 0 2 3 (79689209403705) false).map Grid.toRows)
private def box12269_9_gram2_left : Option (Grid 12) := box12269_9_gram2_leftRows.map Grid.ofRows
private theorem box12269_9_gram2_left_eq : splitChild? row12269Orientation.signs box12269_9_gram2_run0 0 0 2 3 (79689209403705) false = box12269_9_gram2_left := by decide +kernel

private def box12269_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram2_run0 0 0 2 3 (79689209403705) true).map Grid.toRows)
private def box12269_9_gram2_right : Option (Grid 12) := box12269_9_gram2_rightRows.map Grid.ofRows
private theorem box12269_9_gram2_right_eq : splitChild? row12269Orientation.signs box12269_9_gram2_run0 0 0 2 3 (79689209403705) true = box12269_9_gram2_right := by decide +kernel

private def box12269_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram2_left.bind (run row12269Orientation.signs 5 0x86b2b632b083b3822130))).map Grid.toRows)
private def box12269_9_gram3_run0 : Option (Grid 12) := box12269_9_gram3_run0Rows.map Grid.ofRows
private theorem box12269_9_gram3_run0_eq : (box12269_9_gram2_left.bind (run row12269Orientation.signs 5 0x86b2b632b083b3822130)) = box12269_9_gram3_run0 := by decide +kernel

private theorem box12269_9_gram3_run : box12269_9_gram2_left.bind (run row12269Orientation.signs 5 0x86b2b632b083b3822130) = box12269_9_gram3_run0 :=
  box12269_9_gram3_run0_eq

private def box12269_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram3_run0 0 0 3 6 (69358615698395) false).map Grid.toRows)
private def box12269_9_gram3_left : Option (Grid 12) := box12269_9_gram3_leftRows.map Grid.ofRows
private theorem box12269_9_gram3_left_eq : splitChild? row12269Orientation.signs box12269_9_gram3_run0 0 0 3 6 (69358615698395) false = box12269_9_gram3_left := by decide +kernel

private def box12269_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram3_run0 0 0 3 6 (69358615698395) true).map Grid.toRows)
private def box12269_9_gram3_right : Option (Grid 12) := box12269_9_gram3_rightRows.map Grid.ofRows
private theorem box12269_9_gram3_right_eq : splitChild? row12269Orientation.signs box12269_9_gram3_run0 0 0 3 6 (69358615698395) true = box12269_9_gram3_right := by decide +kernel

private def box12269_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram3_left.bind (run row12269Orientation.signs 10 0x81b2b132a6716130b120b06386b26082b6326032))).map Grid.toRows)
private def box12269_9_gram4_run0 : Option (Grid 12) := box12269_9_gram4_run0Rows.map Grid.ofRows
private theorem box12269_9_gram4_run0_eq : (box12269_9_gram3_left.bind (run row12269Orientation.signs 10 0x81b2b132a6716130b120b06386b26082b6326032)) = box12269_9_gram4_run0 := by decide +kernel

private theorem box12269_9_gram4_run : box12269_9_gram3_left.bind (run row12269Orientation.signs 10 0x81b2b132a6716130b120b06386b26082b6326032) = box12269_9_gram4_run0 :=
  box12269_9_gram4_run0_eq

private def box12269_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram4_run0 0 0 2 3 (51503308132809) false).map Grid.toRows)
private def box12269_9_gram4_left : Option (Grid 12) := box12269_9_gram4_leftRows.map Grid.ofRows
private theorem box12269_9_gram4_left_eq : splitChild? row12269Orientation.signs box12269_9_gram4_run0 0 0 2 3 (51503308132809) false = box12269_9_gram4_left := by decide +kernel

private def box12269_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram4_run0 0 0 2 3 (51503308132809) true).map Grid.toRows)
private def box12269_9_gram4_right : Option (Grid 12) := box12269_9_gram4_rightRows.map Grid.ofRows
private theorem box12269_9_gram4_right_eq : splitChild? row12269Orientation.signs box12269_9_gram4_run0 0 0 2 3 (51503308132809) true = box12269_9_gram4_right := by decide +kernel

private def box12269_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram4_left.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_9_gram5_run0 : Option (Grid 12) := box12269_9_gram5_run0Rows.map Grid.ofRows
private theorem box12269_9_gram5_run0_eq : (box12269_9_gram4_left.bind (run row12269Orientation.signs 1 0x8632)) = box12269_9_gram5_run0 := by decide +kernel

private theorem box12269_9_gram5_run : box12269_9_gram4_left.bind (run row12269Orientation.signs 1 0x8632) = box12269_9_gram5_run0 :=
  box12269_9_gram5_run0_eq

def box12269_9_gram5 : Tree 12 := .close 1 0x8632
private theorem box12269_9_gram5_checked : box12269_9_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram5_run (by decide +kernel)

private def box12269_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram4_right.bind (run row12269Orientation.signs 30 0xa273a2637263a3b263b2b362a2b0a3b7b6a7b386a276a076a0b2b082b732b632b032a6717296b3869286a27672637063b38263826182863281322130))).map Grid.toRows)
private def box12269_9_gram6_run0 : Option (Grid 12) := box12269_9_gram6_run0Rows.map Grid.ofRows
private theorem box12269_9_gram6_run0_eq : (box12269_9_gram4_right.bind (run row12269Orientation.signs 30 0xa273a2637263a3b263b2b362a2b0a3b7b6a7b386a276a076a0b2b082b732b632b032a6717296b3869286a27672637063b38263826182863281322130)) = box12269_9_gram6_run0 := by decide +kernel

private theorem box12269_9_gram6_run : box12269_9_gram4_right.bind (run row12269Orientation.signs 30 0xa273a2637263a3b263b2b362a2b0a3b7b6a7b386a276a076a0b2b082b732b632b032a6717296b3869286a27672637063b38263826182863281322130) = box12269_9_gram6_run0 :=
  box12269_9_gram6_run0_eq

def box12269_9_gram6 : Tree 12 := .close 30 0xa273a2637263a3b263b2b362a2b0a3b7b6a7b386a276a076a0b2b082b732b632b032a6717296b3869286a27672637063b38263826182863281322130
private theorem box12269_9_gram6_checked : box12269_9_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram6_run (by decide +kernel)

def box12269_9_gram4 : Tree 12 := .split 10 0x81b2b132a6716130b120b06386b26082b6326032 2 3 (51503308132809) box12269_9_gram5 box12269_9_gram6
private theorem box12269_9_gram4_checked : box12269_9_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram4_run box12269_9_gram4_left_eq box12269_9_gram4_right_eq box12269_9_gram5_checked box12269_9_gram6_checked

private def box12269_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram3_right.bind (run row12269Orientation.signs 8 0x86528632653263b853b832b8b386b632))).map Grid.toRows)
private def box12269_9_gram7_run0 : Option (Grid 12) := box12269_9_gram7_run0Rows.map Grid.ofRows
private theorem box12269_9_gram7_run0_eq : (box12269_9_gram3_right.bind (run row12269Orientation.signs 8 0x86528632653263b853b832b8b386b632)) = box12269_9_gram7_run0 := by decide +kernel

private theorem box12269_9_gram7_run : box12269_9_gram3_right.bind (run row12269Orientation.signs 8 0x86528632653263b853b832b8b386b632) = box12269_9_gram7_run0 :=
  box12269_9_gram7_run0_eq

def box12269_9_gram7 : Tree 12 := .close 8 0x86528632653263b853b832b8b386b632
private theorem box12269_9_gram7_checked : box12269_9_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram7_run (by decide +kernel)

def box12269_9_gram3 : Tree 12 := .split 5 0x86b2b632b083b3822130 3 6 (69358615698395) box12269_9_gram4 box12269_9_gram7
private theorem box12269_9_gram3_checked : box12269_9_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram3_run box12269_9_gram3_left_eq box12269_9_gram3_right_eq box12269_9_gram4_checked box12269_9_gram7_checked

private def box12269_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram2_right.bind (run row12269Orientation.signs 20 0xa67172613210b18221303210813261322130321021303210613021303210b183b382813260322130))).map Grid.toRows)
private def box12269_9_gram8_run0 : Option (Grid 12) := box12269_9_gram8_run0Rows.map Grid.ofRows
private theorem box12269_9_gram8_run0_eq : (box12269_9_gram2_right.bind (run row12269Orientation.signs 20 0xa67172613210b18221303210813261322130321021303210613021303210b183b382813260322130)) = box12269_9_gram8_run0 := by decide +kernel

private theorem box12269_9_gram8_run : box12269_9_gram2_right.bind (run row12269Orientation.signs 20 0xa67172613210b18221303210813261322130321021303210613021303210b183b382813260322130) = box12269_9_gram8_run0 :=
  box12269_9_gram8_run0_eq

private def box12269_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram8_run0 0 0 3 6 (69358615698395) false).map Grid.toRows)
private def box12269_9_gram8_left : Option (Grid 12) := box12269_9_gram8_leftRows.map Grid.ofRows
private theorem box12269_9_gram8_left_eq : splitChild? row12269Orientation.signs box12269_9_gram8_run0 0 0 3 6 (69358615698395) false = box12269_9_gram8_left := by decide +kernel

private def box12269_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram8_run0 0 0 3 6 (69358615698395) true).map Grid.toRows)
private def box12269_9_gram8_right : Option (Grid 12) := box12269_9_gram8_rightRows.map Grid.ofRows
private theorem box12269_9_gram8_right_eq : splitChild? row12269Orientation.signs box12269_9_gram8_run0 0 0 3 6 (69358615698395) true = box12269_9_gram8_right := by decide +kernel

private def box12269_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram8_left.bind (run row12269Orientation.signs 8 0xb120b082b052a6715063653261326032))).map Grid.toRows)
private def box12269_9_gram9_run0 : Option (Grid 12) := box12269_9_gram9_run0Rows.map Grid.ofRows
private theorem box12269_9_gram9_run0_eq : (box12269_9_gram8_left.bind (run row12269Orientation.signs 8 0xb120b082b052a6715063653261326032)) = box12269_9_gram9_run0 := by decide +kernel

private theorem box12269_9_gram9_run : box12269_9_gram8_left.bind (run row12269Orientation.signs 8 0xb120b082b052a6715063653261326032) = box12269_9_gram9_run0 :=
  box12269_9_gram9_run0_eq

private def box12269_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram9_run0 0 0 3 6 (46338011280154) false).map Grid.toRows)
private def box12269_9_gram9_left : Option (Grid 12) := box12269_9_gram9_leftRows.map Grid.ofRows
private theorem box12269_9_gram9_left_eq : splitChild? row12269Orientation.signs box12269_9_gram9_run0 0 0 3 6 (46338011280154) false = box12269_9_gram9_left := by decide +kernel

private def box12269_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram9_run0 0 0 3 6 (46338011280154) true).map Grid.toRows)
private def box12269_9_gram9_right : Option (Grid 12) := box12269_9_gram9_rightRows.map Grid.ofRows
private theorem box12269_9_gram9_right_eq : splitChild? row12269Orientation.signs box12269_9_gram9_run0 0 0 3 6 (46338011280154) true = box12269_9_gram9_right := by decide +kernel

private def box12269_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram9_left.bind (run row12269Orientation.signs 6 0xb6a7a276a671b72172636132))).map Grid.toRows)
private def box12269_9_gram10_run0 : Option (Grid 12) := box12269_9_gram10_run0Rows.map Grid.ofRows
private theorem box12269_9_gram10_run0_eq : (box12269_9_gram9_left.bind (run row12269Orientation.signs 6 0xb6a7a276a671b72172636132)) = box12269_9_gram10_run0 := by decide +kernel

private theorem box12269_9_gram10_run : box12269_9_gram9_left.bind (run row12269Orientation.signs 6 0xb6a7a276a671b72172636132) = box12269_9_gram10_run0 :=
  box12269_9_gram10_run0_eq

private def box12269_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram10_run0 0 0 2 3 (92308022391903) false).map Grid.toRows)
private def box12269_9_gram10_left : Option (Grid 12) := box12269_9_gram10_leftRows.map Grid.ofRows
private theorem box12269_9_gram10_left_eq : splitChild? row12269Orientation.signs box12269_9_gram10_run0 0 0 2 3 (92308022391903) false = box12269_9_gram10_left := by decide +kernel

private def box12269_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram10_run0 0 0 2 3 (92308022391903) true).map Grid.toRows)
private def box12269_9_gram10_right : Option (Grid 12) := box12269_9_gram10_rightRows.map Grid.ofRows
private theorem box12269_9_gram10_right_eq : splitChild? row12269Orientation.signs box12269_9_gram10_run0 0 0 2 3 (92308022391903) true = box12269_9_gram10_right := by decide +kernel

private def box12269_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram10_left.bind (run row12269Orientation.signs 26 0xb6a3a3b263b2b362b632a321b6a7a276a6b3a1b2b382b182b362b652653281328130b320b6a75382b082b762b652653280322130))).map Grid.toRows)
private def box12269_9_gram11_run0 : Option (Grid 12) := box12269_9_gram11_run0Rows.map Grid.ofRows
private theorem box12269_9_gram11_run0_eq : (box12269_9_gram10_left.bind (run row12269Orientation.signs 26 0xb6a3a3b263b2b362b632a321b6a7a276a6b3a1b2b382b182b362b652653281328130b320b6a75382b082b762b652653280322130)) = box12269_9_gram11_run0 := by decide +kernel

private theorem box12269_9_gram11_run : box12269_9_gram10_left.bind (run row12269Orientation.signs 26 0xb6a3a3b263b2b362b632a321b6a7a276a6b3a1b2b382b182b362b652653281328130b320b6a75382b082b762b652653280322130) = box12269_9_gram11_run0 :=
  box12269_9_gram11_run0_eq

def box12269_9_gram11 : Tree 12 := .close 26 0xb6a3a3b263b2b362b632a321b6a7a276a6b3a1b2b382b182b362b652653281328130b320b6a75382b082b762b652653280322130
private theorem box12269_9_gram11_checked : box12269_9_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram11_run (by decide +kernel)

private def box12269_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram10_right.bind (run row12269Orientation.signs 30 0x6194643061324031432121304296603292b14391321064b992769763726391b2b1829362b63292b1213042103210927697637263b13281322130b320))).map Grid.toRows)
private def box12269_9_gram12_run0 : Option (Grid 12) := box12269_9_gram12_run0Rows.map Grid.ofRows
private theorem box12269_9_gram12_run0_eq : (box12269_9_gram10_right.bind (run row12269Orientation.signs 30 0x6194643061324031432121304296603292b14391321064b992769763726391b2b1829362b63292b1213042103210927697637263b13281322130b320)) = box12269_9_gram12_run0 := by decide +kernel

private theorem box12269_9_gram12_run : box12269_9_gram10_right.bind (run row12269Orientation.signs 30 0x6194643061324031432121304296603292b14391321064b992769763726391b2b1829362b63292b1213042103210927697637263b13281322130b320) = box12269_9_gram12_run0 :=
  box12269_9_gram12_run0_eq

def box12269_9_gram12 : Tree 12 := .close 30 0x6194643061324031432121304296603292b14391321064b992769763726391b2b1829362b63292b1213042103210927697637263b13281322130b320
private theorem box12269_9_gram12_checked : box12269_9_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram12_run (by decide +kernel)

def box12269_9_gram10 : Tree 12 := .split 6 0xb6a7a276a671b72172636132 2 3 (92308022391903) box12269_9_gram11 box12269_9_gram12
private theorem box12269_9_gram10_checked : box12269_9_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram10_run box12269_9_gram10_left_eq box12269_9_gram10_right_eq box12269_9_gram11_checked box12269_9_gram12_checked

private def box12269_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram9_right.bind (run row12269Orientation.signs 32 0x21b992b6b19691b2b982b13292b1b6a792b6b18381b2b982b36292b1a671b721b6a792b6928686b2a1b2b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276b183a1b2b362a671a271b6a7a276a1b2a671b721a27672638652b63265326132))).map Grid.toRows)
private def box12269_9_gram13_run0 : Option (Grid 12) := box12269_9_gram13_run0Rows.map Grid.ofRows
private theorem box12269_9_gram13_run0_eq : (box12269_9_gram9_right.bind (run row12269Orientation.signs 32 0x21b992b6b19691b2b982b13292b1b6a792b6b18381b2b982b36292b1a671b721b6a792b6928686b2a1b2b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276b183a1b2b362a671a271b6a7a276a1b2a671b721a27672638652b63265326132)) = box12269_9_gram13_run0 := by decide +kernel

private def box12269_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram13_run0.bind (run row12269Orientation.signs 22 0x21b992b6b19691b2b982b13292b1b6a792b6b18381b2b982b36292b1a671b721b6a792b6928686b2a1b2b132))).map Grid.toRows)
private def box12269_9_gram13_run32 : Option (Grid 12) := box12269_9_gram13_run32Rows.map Grid.ofRows
private theorem box12269_9_gram13_run32_eq : (box12269_9_gram13_run0.bind (run row12269Orientation.signs 22 0x21b992b6b19691b2b982b13292b1b6a792b6b18381b2b982b36292b1a671b721b6a792b6928686b2a1b2b132)) = box12269_9_gram13_run32 := by decide +kernel

private theorem box12269_9_gram13_run : box12269_9_gram9_right.bind (run row12269Orientation.signs 54 0x21b992b6b19691b2b982b13292b1b6a792b6b18381b2b982b36292b1a671b721b6a792b6928686b2a1b2b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276b183a1b2b362a671a271b6a7a276a1b2a671b721a27672638652b63265326132) = box12269_9_gram13_run32 :=
  run_from_eq row12269Orientation.signs 32 22 0x21b992b6b19691b2b982b13292b1b6a792b6b18381b2b982b36292b1a671b721b6a792b6928686b2a1b2b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276b183a1b2b362a671a271b6a7a276a1b2a671b721a27672638652b63265326132 box12269_9_gram13_run0_eq (box12269_9_gram13_run32_eq)

def box12269_9_gram13 : Tree 12 := .close 54 0x21b992b6b19691b2b982b13292b1b6a792b6b18381b2b982b36292b1a671b721b6a792b6928686b2a1b2b132a671a271b721b6a7a276a194a1b291b2b362b13292b1a671a271b721b6a7a276b183a1b2b362a671a271b6a7a276a1b2a671b721a27672638652b63265326132
private theorem box12269_9_gram13_checked : box12269_9_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram13_run (by decide +kernel)

def box12269_9_gram9 : Tree 12 := .split 8 0xb120b082b052a6715063653261326032 3 6 (46338011280154) box12269_9_gram10 box12269_9_gram13
private theorem box12269_9_gram9_checked : box12269_9_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram9_run box12269_9_gram9_left_eq box12269_9_gram9_right_eq box12269_9_gram10_checked box12269_9_gram13_checked

private def box12269_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram8_right.bind (run row12269Orientation.signs 32 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2b372b36272b1b72163b7b6a7b362b132713272b1a671b721b6a7a1b2b362b13272b1a671b721b6a7a276a1b2b362b13272b1a671b721b6a7a276a1b2b362b132a671b6a7a276a1b2b362a671b721b6a7a276a1b272b1a671b721b120a1b2b082b132b063b362b052b632b6a75063b6526532b721a27672636582863261326032))).map Grid.toRows)
private def box12269_9_gram14_run0 : Option (Grid 12) := box12269_9_gram14_run0Rows.map Grid.ofRows
private theorem box12269_9_gram14_run0_eq : (box12269_9_gram8_right.bind (run row12269Orientation.signs 32 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2b372b36272b1b72163b7b6a7b362b132713272b1a671b721b6a7a1b2b362b13272b1a671b721b6a7a276a1b2b362b13272b1a671b721b6a7a276a1b2b362b132a671b6a7a276a1b2b362a671b721b6a7a276a1b272b1a671b721b120a1b2b082b132b063b362b052b632b6a75063b6526532b721a27672636582863261326032)) = box12269_9_gram14_run0 := by decide +kernel

private def box12269_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram14_run0.bind (run row12269Orientation.signs 32 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2b372b36272b1b72163b7b6a7b362b132713272b1a671b721b6a7a1b2b362b13272b1a671b721b6a7a276a1b2b362b13272b1a671b721b6a7a276a1b2b362b132))).map Grid.toRows)
private def box12269_9_gram14_run32 : Option (Grid 12) := box12269_9_gram14_run32Rows.map Grid.ofRows
private theorem box12269_9_gram14_run32_eq : (box12269_9_gram14_run0.bind (run row12269Orientation.signs 32 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2b372b36272b1b72163b7b6a7b362b132713272b1a671b721b6a7a1b2b362b13272b1a671b721b6a7a276a1b2b362b13272b1a671b721b6a7a276a1b2b362b132)) = box12269_9_gram14_run32 := by decide +kernel

private def box12269_9_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram14_run32.bind (run row12269Orientation.signs 13 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2))).map Grid.toRows)
private def box12269_9_gram14_run64 : Option (Grid 12) := box12269_9_gram14_run64Rows.map Grid.ofRows
private theorem box12269_9_gram14_run64_eq : (box12269_9_gram14_run32.bind (run row12269Orientation.signs 13 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2)) = box12269_9_gram14_run64 := by decide +kernel

private theorem box12269_9_gram14_run : box12269_9_gram8_right.bind (run row12269Orientation.signs 77 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2b372b36272b1b72163b7b6a7b362b132713272b1a671b721b6a7a1b2b362b13272b1a671b721b6a7a276a1b2b362b13272b1a671b721b6a7a276a1b2b362b132a671b6a7a276a1b2b362a671b721b6a7a276a1b272b1a671b721b120a1b2b082b132b063b362b052b632b6a75063b6526532b721a27672636582863261326032) = box12269_9_gram14_run64 :=
  run_from_eq row12269Orientation.signs 32 45 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2b372b36272b1b72163b7b6a7b362b132713272b1a671b721b6a7a1b2b362b13272b1a671b721b6a7a276a1b2b362b13272b1a671b721b6a7a276a1b2b362b132a671b6a7a276a1b2b362a671b721b6a7a276a1b272b1a671b721b120a1b2b082b132b063b362b052b632b6a75063b6526532b721a27672636582863261326032 box12269_9_gram14_run0_eq (run_from_eq row12269Orientation.signs 32 13 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2b372b36272b1b72163b7b6a7b362b132713272b1a671b721b6a7a1b2b362b13272b1a671b721b6a7a276a1b2b362b13272b1a671b721b6a7a276a1b2b362b132 box12269_9_gram14_run32_eq (box12269_9_gram14_run64_eq))

def box12269_9_gram14 : Tree 12 := .close 77 0x1073706371b260b2b1327132703272b163b7b6a7b183726381b2b372b36272b1b72163b7b6a7b362b132713272b1a671b721b6a7a1b2b362b13272b1a671b721b6a7a276a1b2b362b13272b1a671b721b6a7a276a1b2b362b132a671b6a7a276a1b2b362a671b721b6a7a276a1b272b1a671b721b120a1b2b082b132b063b362b052b632b6a75063b6526532b721a27672636582863261326032
private theorem box12269_9_gram14_checked : box12269_9_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram14_run (by decide +kernel)

def box12269_9_gram8 : Tree 12 := .split 20 0xa67172613210b18221303210813261322130321021303210613021303210b183b382813260322130 3 6 (69358615698395) box12269_9_gram9 box12269_9_gram14
private theorem box12269_9_gram8_checked : box12269_9_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram8_run box12269_9_gram8_left_eq box12269_9_gram8_right_eq box12269_9_gram9_checked box12269_9_gram14_checked

def box12269_9_gram2 : Tree 12 := .split 15 0x32b8a2b582b5b285b65282b5b28582b5b285b682658282b5b28582b5b285 2 3 (79689209403705) box12269_9_gram3 box12269_9_gram8
private theorem box12269_9_gram2_checked : box12269_9_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram2_run box12269_9_gram2_left_eq box12269_9_gram2_right_eq box12269_9_gram3_checked box12269_9_gram8_checked

private def box12269_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram1_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_9_gram15_run0 : Option (Grid 12) := box12269_9_gram15_run0Rows.map Grid.ofRows
private theorem box12269_9_gram15_run0_eq : (box12269_9_gram1_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_9_gram15_run0 := by decide +kernel

private theorem box12269_9_gram15_run : box12269_9_gram1_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_9_gram15_run0 :=
  box12269_9_gram15_run0_eq

private def box12269_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram15_run0 0 0 2 3 (88332934911542) false).map Grid.toRows)
private def box12269_9_gram15_left : Option (Grid 12) := box12269_9_gram15_leftRows.map Grid.ofRows
private theorem box12269_9_gram15_left_eq : splitChild? row12269Orientation.signs box12269_9_gram15_run0 0 0 2 3 (88332934911542) false = box12269_9_gram15_left := by decide +kernel

private def box12269_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram15_run0 0 0 2 3 (88332934911542) true).map Grid.toRows)
private def box12269_9_gram15_right : Option (Grid 12) := box12269_9_gram15_rightRows.map Grid.ofRows
private theorem box12269_9_gram15_right_eq : splitChild? row12269Orientation.signs box12269_9_gram15_run0 0 0 2 3 (88332934911542) true = box12269_9_gram15_right := by decide +kernel

private theorem box12269_9_gram16_run : box12269_9_gram15_left.bind (run row12269Orientation.signs 0 0x0) = box12269_9_gram15_left :=
  run_from_zero row12269Orientation.signs 0 box12269_9_gram15_left

private def box12269_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram15_left 0 0 3 6 (69358615698395) false).map Grid.toRows)
private def box12269_9_gram16_left : Option (Grid 12) := box12269_9_gram16_leftRows.map Grid.ofRows
private theorem box12269_9_gram16_left_eq : splitChild? row12269Orientation.signs box12269_9_gram15_left 0 0 3 6 (69358615698395) false = box12269_9_gram16_left := by decide +kernel

private def box12269_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram15_left 0 0 3 6 (69358615698395) true).map Grid.toRows)
private def box12269_9_gram16_right : Option (Grid 12) := box12269_9_gram16_rightRows.map Grid.ofRows
private theorem box12269_9_gram16_right_eq : splitChild? row12269Orientation.signs box12269_9_gram15_left 0 0 3 6 (69358615698395) true = box12269_9_gram16_right := by decide +kernel

private theorem box12269_9_gram17_run : box12269_9_gram16_left.bind (run row12269Orientation.signs 0 0x0) = box12269_9_gram16_left :=
  run_from_zero row12269Orientation.signs 0 box12269_9_gram16_left

private def box12269_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram16_left 0 0 2 8 (-55825171224638) false).map Grid.toRows)
private def box12269_9_gram17_left : Option (Grid 12) := box12269_9_gram17_leftRows.map Grid.ofRows
private theorem box12269_9_gram17_left_eq : splitChild? row12269Orientation.signs box12269_9_gram16_left 0 0 2 8 (-55825171224638) false = box12269_9_gram17_left := by decide +kernel

private def box12269_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram16_left 0 0 2 8 (-55825171224638) true).map Grid.toRows)
private def box12269_9_gram17_right : Option (Grid 12) := box12269_9_gram17_rightRows.map Grid.ofRows
private theorem box12269_9_gram17_right_eq : splitChild? row12269Orientation.signs box12269_9_gram16_left 0 0 2 8 (-55825171224638) true = box12269_9_gram17_right := by decide +kernel

private def box12269_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram17_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_9_gram18_run0 : Option (Grid 12) := box12269_9_gram18_run0Rows.map Grid.ofRows
private theorem box12269_9_gram18_run0_eq : (box12269_9_gram17_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_9_gram18_run0 := by decide +kernel

private theorem box12269_9_gram18_run : box12269_9_gram17_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_9_gram18_run0 :=
  box12269_9_gram18_run0_eq

private def box12269_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram18_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box12269_9_gram18_left : Option (Grid 12) := box12269_9_gram18_leftRows.map Grid.ofRows
private theorem box12269_9_gram18_left_eq : splitChild? row12269Orientation.signs box12269_9_gram18_run0 0 0 2 3 (55825170886728) false = box12269_9_gram18_left := by decide +kernel

private def box12269_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram18_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box12269_9_gram18_right : Option (Grid 12) := box12269_9_gram18_rightRows.map Grid.ofRows
private theorem box12269_9_gram18_right_eq : splitChild? row12269Orientation.signs box12269_9_gram18_run0 0 0 2 3 (55825170886728) true = box12269_9_gram18_right := by decide +kernel

private def box12269_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram18_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_9_gram19_run0 : Option (Grid 12) := box12269_9_gram19_run0Rows.map Grid.ofRows
private theorem box12269_9_gram19_run0_eq : (box12269_9_gram18_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_9_gram19_run0 := by decide +kernel

private theorem box12269_9_gram19_run : box12269_9_gram18_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_9_gram19_run0 :=
  box12269_9_gram19_run0_eq

def box12269_9_gram19 : Tree 12 := .close 3 0x865286326532
private theorem box12269_9_gram19_checked : box12269_9_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram19_run (by decide +kernel)

private def box12269_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram18_right.bind (run row12269Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12269_9_gram20_run0 : Option (Grid 12) := box12269_9_gram20_run0Rows.map Grid.ofRows
private theorem box12269_9_gram20_run0_eq : (box12269_9_gram18_right.bind (run row12269Orientation.signs 2 0x86526532)) = box12269_9_gram20_run0 := by decide +kernel

private theorem box12269_9_gram20_run : box12269_9_gram18_right.bind (run row12269Orientation.signs 2 0x86526532) = box12269_9_gram20_run0 :=
  box12269_9_gram20_run0_eq

private def box12269_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram20_run0 0 0 3 6 (46338011280154) false).map Grid.toRows)
private def box12269_9_gram20_left : Option (Grid 12) := box12269_9_gram20_leftRows.map Grid.ofRows
private theorem box12269_9_gram20_left_eq : splitChild? row12269Orientation.signs box12269_9_gram20_run0 0 0 3 6 (46338011280154) false = box12269_9_gram20_left := by decide +kernel

private def box12269_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram20_run0 0 0 3 6 (46338011280154) true).map Grid.toRows)
private def box12269_9_gram20_right : Option (Grid 12) := box12269_9_gram20_rightRows.map Grid.ofRows
private theorem box12269_9_gram20_right_eq : splitChild? row12269Orientation.signs box12269_9_gram20_run0 0 0 3 6 (46338011280154) true = box12269_9_gram20_right := by decide +kernel

private theorem box12269_9_gram21_run : box12269_9_gram20_left.bind (run row12269Orientation.signs 0 0x0) = box12269_9_gram20_left :=
  run_from_zero row12269Orientation.signs 0 box12269_9_gram20_left

private def box12269_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram20_left 0 0 2 8 (-72079053406000) false).map Grid.toRows)
private def box12269_9_gram21_left : Option (Grid 12) := box12269_9_gram21_leftRows.map Grid.ofRows
private theorem box12269_9_gram21_left_eq : splitChild? row12269Orientation.signs box12269_9_gram20_left 0 0 2 8 (-72079053406000) false = box12269_9_gram21_left := by decide +kernel

private def box12269_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram20_left 0 0 2 8 (-72079053406000) true).map Grid.toRows)
private def box12269_9_gram21_right : Option (Grid 12) := box12269_9_gram21_rightRows.map Grid.ofRows
private theorem box12269_9_gram21_right_eq : splitChild? row12269Orientation.signs box12269_9_gram20_left 0 0 2 8 (-72079053406000) true = box12269_9_gram21_right := by decide +kernel

private def box12269_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram21_left.bind (run row12269Orientation.signs 17 0xb3a7a3b6b386b682b3826382b732b632a6716130b3863286b685b285b38260828632))).map Grid.toRows)
private def box12269_9_gram22_run0 : Option (Grid 12) := box12269_9_gram22_run0Rows.map Grid.ofRows
private theorem box12269_9_gram22_run0_eq : (box12269_9_gram21_left.bind (run row12269Orientation.signs 17 0xb3a7a3b6b386b682b3826382b732b632a6716130b3863286b685b285b38260828632)) = box12269_9_gram22_run0 := by decide +kernel

private theorem box12269_9_gram22_run : box12269_9_gram21_left.bind (run row12269Orientation.signs 17 0xb3a7a3b6b386b682b3826382b732b632a6716130b3863286b685b285b38260828632) = box12269_9_gram22_run0 :=
  box12269_9_gram22_run0_eq

def box12269_9_gram22 : Tree 12 := .close 17 0xb3a7a3b6b386b682b3826382b732b632a6716130b3863286b685b285b38260828632
private theorem box12269_9_gram22_checked : box12269_9_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram22_run (by decide +kernel)

private def box12269_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram21_right.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_9_gram23_run0 : Option (Grid 12) := box12269_9_gram23_run0Rows.map Grid.ofRows
private theorem box12269_9_gram23_run0_eq : (box12269_9_gram21_right.bind (run row12269Orientation.signs 1 0x8632)) = box12269_9_gram23_run0 := by decide +kernel

private theorem box12269_9_gram23_run : box12269_9_gram21_right.bind (run row12269Orientation.signs 1 0x8632) = box12269_9_gram23_run0 :=
  box12269_9_gram23_run0_eq

def box12269_9_gram23 : Tree 12 := .close 1 0x8632
private theorem box12269_9_gram23_checked : box12269_9_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram23_run (by decide +kernel)

def box12269_9_gram21 : Tree 12 := .split 0 0x0 2 8 (-72079053406000) box12269_9_gram22 box12269_9_gram23
private theorem box12269_9_gram21_checked : box12269_9_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram21_run box12269_9_gram21_left_eq box12269_9_gram21_right_eq box12269_9_gram22_checked box12269_9_gram23_checked

private def box12269_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram20_right.bind (run row12269Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12269_9_gram24_run0 : Option (Grid 12) := box12269_9_gram24_run0Rows.map Grid.ofRows
private theorem box12269_9_gram24_run0_eq : (box12269_9_gram20_right.bind (run row12269Orientation.signs 4 0x8362865286326532)) = box12269_9_gram24_run0 := by decide +kernel

private theorem box12269_9_gram24_run : box12269_9_gram20_right.bind (run row12269Orientation.signs 4 0x8362865286326532) = box12269_9_gram24_run0 :=
  box12269_9_gram24_run0_eq

def box12269_9_gram24 : Tree 12 := .close 4 0x8362865286326532
private theorem box12269_9_gram24_checked : box12269_9_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram24_run (by decide +kernel)

def box12269_9_gram20 : Tree 12 := .split 2 0x86526532 3 6 (46338011280154) box12269_9_gram21 box12269_9_gram24
private theorem box12269_9_gram20_checked : box12269_9_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram20_run box12269_9_gram20_left_eq box12269_9_gram20_right_eq box12269_9_gram21_checked box12269_9_gram24_checked

def box12269_9_gram18 : Tree 12 := .split 1 0xb285 2 3 (55825170886728) box12269_9_gram19 box12269_9_gram20
private theorem box12269_9_gram18_checked : box12269_9_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram18_run box12269_9_gram18_left_eq box12269_9_gram18_right_eq box12269_9_gram19_checked box12269_9_gram20_checked

private def box12269_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram17_right.bind (run row12269Orientation.signs 4 0x5362635265828632))).map Grid.toRows)
private def box12269_9_gram25_run0 : Option (Grid 12) := box12269_9_gram25_run0Rows.map Grid.ofRows
private theorem box12269_9_gram25_run0_eq : (box12269_9_gram17_right.bind (run row12269Orientation.signs 4 0x5362635265828632)) = box12269_9_gram25_run0 := by decide +kernel

private theorem box12269_9_gram25_run : box12269_9_gram17_right.bind (run row12269Orientation.signs 4 0x5362635265828632) = box12269_9_gram25_run0 :=
  box12269_9_gram25_run0_eq

def box12269_9_gram25 : Tree 12 := .close 4 0x5362635265828632
private theorem box12269_9_gram25_checked : box12269_9_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram25_run (by decide +kernel)

def box12269_9_gram17 : Tree 12 := .split 0 0x0 2 8 (-55825171224638) box12269_9_gram18 box12269_9_gram25
private theorem box12269_9_gram17_checked : box12269_9_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram17_run box12269_9_gram17_left_eq box12269_9_gram17_right_eq box12269_9_gram18_checked box12269_9_gram25_checked

private def box12269_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram16_right.bind (run row12269Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12269_9_gram26_run0 : Option (Grid 12) := box12269_9_gram26_run0Rows.map Grid.ofRows
private theorem box12269_9_gram26_run0_eq : (box12269_9_gram16_right.bind (run row12269Orientation.signs 2 0x61306032)) = box12269_9_gram26_run0 := by decide +kernel

private theorem box12269_9_gram26_run : box12269_9_gram16_right.bind (run row12269Orientation.signs 2 0x61306032) = box12269_9_gram26_run0 :=
  box12269_9_gram26_run0_eq

private def box12269_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram26_run0 0 0 2 8 (-55825171224638) false).map Grid.toRows)
private def box12269_9_gram26_left : Option (Grid 12) := box12269_9_gram26_leftRows.map Grid.ofRows
private theorem box12269_9_gram26_left_eq : splitChild? row12269Orientation.signs box12269_9_gram26_run0 0 0 2 8 (-55825171224638) false = box12269_9_gram26_left := by decide +kernel

private def box12269_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram26_run0 0 0 2 8 (-55825171224638) true).map Grid.toRows)
private def box12269_9_gram26_right : Option (Grid 12) := box12269_9_gram26_rightRows.map Grid.ofRows
private theorem box12269_9_gram26_right_eq : splitChild? row12269Orientation.signs box12269_9_gram26_run0 0 0 2 8 (-55825171224638) true = box12269_9_gram26_right := by decide +kernel

private def box12269_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram26_left.bind (run row12269Orientation.signs 2 0xb652b285))).map Grid.toRows)
private def box12269_9_gram27_run0 : Option (Grid 12) := box12269_9_gram27_run0Rows.map Grid.ofRows
private theorem box12269_9_gram27_run0_eq : (box12269_9_gram26_left.bind (run row12269Orientation.signs 2 0xb652b285)) = box12269_9_gram27_run0 := by decide +kernel

private theorem box12269_9_gram27_run : box12269_9_gram26_left.bind (run row12269Orientation.signs 2 0xb652b285) = box12269_9_gram27_run0 :=
  box12269_9_gram27_run0_eq

private def box12269_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram27_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box12269_9_gram27_left : Option (Grid 12) := box12269_9_gram27_leftRows.map Grid.ofRows
private theorem box12269_9_gram27_left_eq : splitChild? row12269Orientation.signs box12269_9_gram27_run0 0 0 2 3 (55825170886728) false = box12269_9_gram27_left := by decide +kernel

private def box12269_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram27_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box12269_9_gram27_right : Option (Grid 12) := box12269_9_gram27_rightRows.map Grid.ofRows
private theorem box12269_9_gram27_right_eq : splitChild? row12269Orientation.signs box12269_9_gram27_run0 0 0 2 3 (55825170886728) true = box12269_9_gram27_right := by decide +kernel

private def box12269_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram27_left.bind (run row12269Orientation.signs 4 0x32b6b683b3828632))).map Grid.toRows)
private def box12269_9_gram28_run0 : Option (Grid 12) := box12269_9_gram28_run0Rows.map Grid.ofRows
private theorem box12269_9_gram28_run0_eq : (box12269_9_gram27_left.bind (run row12269Orientation.signs 4 0x32b6b683b3828632)) = box12269_9_gram28_run0 := by decide +kernel

private theorem box12269_9_gram28_run : box12269_9_gram27_left.bind (run row12269Orientation.signs 4 0x32b6b683b3828632) = box12269_9_gram28_run0 :=
  box12269_9_gram28_run0_eq

def box12269_9_gram28 : Tree 12 := .close 4 0x32b6b683b3828632
private theorem box12269_9_gram28_checked : box12269_9_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram28_run (by decide +kernel)

private def box12269_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram27_right.bind (run row12269Orientation.signs 2 0xb1822130))).map Grid.toRows)
private def box12269_9_gram29_run0 : Option (Grid 12) := box12269_9_gram29_run0Rows.map Grid.ofRows
private theorem box12269_9_gram29_run0_eq : (box12269_9_gram27_right.bind (run row12269Orientation.signs 2 0xb1822130)) = box12269_9_gram29_run0 := by decide +kernel

private theorem box12269_9_gram29_run : box12269_9_gram27_right.bind (run row12269Orientation.signs 2 0xb1822130) = box12269_9_gram29_run0 :=
  box12269_9_gram29_run0_eq

private def box12269_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram29_run0 0 0 3 6 (92379220116636) false).map Grid.toRows)
private def box12269_9_gram29_left : Option (Grid 12) := box12269_9_gram29_leftRows.map Grid.ofRows
private theorem box12269_9_gram29_left_eq : splitChild? row12269Orientation.signs box12269_9_gram29_run0 0 0 3 6 (92379220116636) false = box12269_9_gram29_left := by decide +kernel

private def box12269_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram29_run0 0 0 3 6 (92379220116636) true).map Grid.toRows)
private def box12269_9_gram29_right : Option (Grid 12) := box12269_9_gram29_rightRows.map Grid.ofRows
private theorem box12269_9_gram29_right_eq : splitChild? row12269Orientation.signs box12269_9_gram29_run0 0 0 3 6 (92379220116636) true = box12269_9_gram29_right := by decide +kernel

private def box12269_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram29_left.bind (run row12269Orientation.signs 20 0x813282318130218381728062713272b821838673b7828172b7218721876372638163863261326032))).map Grid.toRows)
private def box12269_9_gram30_run0 : Option (Grid 12) := box12269_9_gram30_run0Rows.map Grid.ofRows
private theorem box12269_9_gram30_run0_eq : (box12269_9_gram29_left.bind (run row12269Orientation.signs 20 0x813282318130218381728062713272b821838673b7828172b7218721876372638163863261326032)) = box12269_9_gram30_run0 := by decide +kernel

private theorem box12269_9_gram30_run : box12269_9_gram29_left.bind (run row12269Orientation.signs 20 0x813282318130218381728062713272b821838673b7828172b7218721876372638163863261326032) = box12269_9_gram30_run0 :=
  box12269_9_gram30_run0_eq

def box12269_9_gram30 : Tree 12 := .close 20 0x813282318130218381728062713272b821838673b7828172b7218721876372638163863261326032
private theorem box12269_9_gram30_checked : box12269_9_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram30_run (by decide +kernel)

private def box12269_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram29_right.bind (run row12269Orientation.signs 8 0x31828132813081628062863261326032))).map Grid.toRows)
private def box12269_9_gram31_run0 : Option (Grid 12) := box12269_9_gram31_run0Rows.map Grid.ofRows
private theorem box12269_9_gram31_run0_eq : (box12269_9_gram29_right.bind (run row12269Orientation.signs 8 0x31828132813081628062863261326032)) = box12269_9_gram31_run0 := by decide +kernel

private theorem box12269_9_gram31_run : box12269_9_gram29_right.bind (run row12269Orientation.signs 8 0x31828132813081628062863261326032) = box12269_9_gram31_run0 :=
  box12269_9_gram31_run0_eq

def box12269_9_gram31 : Tree 12 := .close 8 0x31828132813081628062863261326032
private theorem box12269_9_gram31_checked : box12269_9_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram31_run (by decide +kernel)

def box12269_9_gram29 : Tree 12 := .split 2 0xb1822130 3 6 (92379220116636) box12269_9_gram30 box12269_9_gram31
private theorem box12269_9_gram29_checked : box12269_9_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram29_run box12269_9_gram29_left_eq box12269_9_gram29_right_eq box12269_9_gram30_checked box12269_9_gram31_checked

def box12269_9_gram27 : Tree 12 := .split 2 0xb652b285 2 3 (55825170886728) box12269_9_gram28 box12269_9_gram29
private theorem box12269_9_gram27_checked : box12269_9_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram27_run box12269_9_gram27_left_eq box12269_9_gram27_right_eq box12269_9_gram28_checked box12269_9_gram29_checked

private def box12269_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram26_right.bind (run row12269Orientation.signs 2 0x50626582))).map Grid.toRows)
private def box12269_9_gram32_run0 : Option (Grid 12) := box12269_9_gram32_run0Rows.map Grid.ofRows
private theorem box12269_9_gram32_run0_eq : (box12269_9_gram26_right.bind (run row12269Orientation.signs 2 0x50626582)) = box12269_9_gram32_run0 := by decide +kernel

private theorem box12269_9_gram32_run : box12269_9_gram26_right.bind (run row12269Orientation.signs 2 0x50626582) = box12269_9_gram32_run0 :=
  box12269_9_gram32_run0_eq

private def box12269_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram32_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box12269_9_gram32_left : Option (Grid 12) := box12269_9_gram32_leftRows.map Grid.ofRows
private theorem box12269_9_gram32_left_eq : splitChild? row12269Orientation.signs box12269_9_gram32_run0 0 0 2 3 (55825170886728) false = box12269_9_gram32_left := by decide +kernel

private def box12269_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram32_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box12269_9_gram32_right : Option (Grid 12) := box12269_9_gram32_rightRows.map Grid.ofRows
private theorem box12269_9_gram32_right_eq : splitChild? row12269Orientation.signs box12269_9_gram32_run0 0 0 2 3 (55825170886728) true = box12269_9_gram32_right := by decide +kernel

private def box12269_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram32_left.bind (run row12269Orientation.signs 5 0x80626052863265326032))).map Grid.toRows)
private def box12269_9_gram33_run0 : Option (Grid 12) := box12269_9_gram33_run0Rows.map Grid.ofRows
private theorem box12269_9_gram33_run0_eq : (box12269_9_gram32_left.bind (run row12269Orientation.signs 5 0x80626052863265326032)) = box12269_9_gram33_run0 := by decide +kernel

private theorem box12269_9_gram33_run : box12269_9_gram32_left.bind (run row12269Orientation.signs 5 0x80626052863265326032) = box12269_9_gram33_run0 :=
  box12269_9_gram33_run0_eq

def box12269_9_gram33 : Tree 12 := .close 5 0x80626052863265326032
private theorem box12269_9_gram33_checked : box12269_9_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram33_run (by decide +kernel)

private def box12269_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram32_right.bind (run row12269Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12269_9_gram34_run0 : Option (Grid 12) := box12269_9_gram34_run0Rows.map Grid.ofRows
private theorem box12269_9_gram34_run0_eq : (box12269_9_gram32_right.bind (run row12269Orientation.signs 6 0x816361828632813261322130)) = box12269_9_gram34_run0 := by decide +kernel

private theorem box12269_9_gram34_run : box12269_9_gram32_right.bind (run row12269Orientation.signs 6 0x816361828632813261322130) = box12269_9_gram34_run0 :=
  box12269_9_gram34_run0_eq

def box12269_9_gram34 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12269_9_gram34_checked : box12269_9_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram34_run (by decide +kernel)

def box12269_9_gram32 : Tree 12 := .split 2 0x50626582 2 3 (55825170886728) box12269_9_gram33 box12269_9_gram34
private theorem box12269_9_gram32_checked : box12269_9_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram32_run box12269_9_gram32_left_eq box12269_9_gram32_right_eq box12269_9_gram33_checked box12269_9_gram34_checked

def box12269_9_gram26 : Tree 12 := .split 2 0x61306032 2 8 (-55825171224638) box12269_9_gram27 box12269_9_gram32
private theorem box12269_9_gram26_checked : box12269_9_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram26_run box12269_9_gram26_left_eq box12269_9_gram26_right_eq box12269_9_gram27_checked box12269_9_gram32_checked

def box12269_9_gram16 : Tree 12 := .split 0 0x0 3 6 (69358615698395) box12269_9_gram17 box12269_9_gram26
private theorem box12269_9_gram16_checked : box12269_9_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram16_run box12269_9_gram16_left_eq box12269_9_gram16_right_eq box12269_9_gram17_checked box12269_9_gram26_checked

private def box12269_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram15_right.bind (run row12269Orientation.signs 12 0x213042103210213032102130321061302130321060322130))).map Grid.toRows)
private def box12269_9_gram35_run0 : Option (Grid 12) := box12269_9_gram35_run0Rows.map Grid.ofRows
private theorem box12269_9_gram35_run0_eq : (box12269_9_gram15_right.bind (run row12269Orientation.signs 12 0x213042103210213032102130321061302130321060322130)) = box12269_9_gram35_run0 := by decide +kernel

private theorem box12269_9_gram35_run : box12269_9_gram15_right.bind (run row12269Orientation.signs 12 0x213042103210213032102130321061302130321060322130) = box12269_9_gram35_run0 :=
  box12269_9_gram35_run0_eq

private def box12269_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram35_run0 0 0 3 6 (69358615698395) false).map Grid.toRows)
private def box12269_9_gram35_left : Option (Grid 12) := box12269_9_gram35_leftRows.map Grid.ofRows
private theorem box12269_9_gram35_left_eq : splitChild? row12269Orientation.signs box12269_9_gram35_run0 0 0 3 6 (69358615698395) false = box12269_9_gram35_left := by decide +kernel

private def box12269_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram35_run0 0 0 3 6 (69358615698395) true).map Grid.toRows)
private def box12269_9_gram35_right : Option (Grid 12) := box12269_9_gram35_rightRows.map Grid.ofRows
private theorem box12269_9_gram35_right_eq : splitChild? row12269Orientation.signs box12269_9_gram35_run0 0 0 3 6 (69358615698395) true = box12269_9_gram35_right := by decide +kernel

private def box12269_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram35_left.bind (run row12269Orientation.signs 6 0xb1525132a671516265326132))).map Grid.toRows)
private def box12269_9_gram36_run0 : Option (Grid 12) := box12269_9_gram36_run0Rows.map Grid.ofRows
private theorem box12269_9_gram36_run0_eq : (box12269_9_gram35_left.bind (run row12269Orientation.signs 6 0xb1525132a671516265326132)) = box12269_9_gram36_run0 := by decide +kernel

private theorem box12269_9_gram36_run : box12269_9_gram35_left.bind (run row12269Orientation.signs 6 0xb1525132a671516265326132) = box12269_9_gram36_run0 :=
  box12269_9_gram36_run0_eq

private def box12269_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram36_run0 0 0 2 8 (-55825171224638) false).map Grid.toRows)
private def box12269_9_gram36_left : Option (Grid 12) := box12269_9_gram36_leftRows.map Grid.ofRows
private theorem box12269_9_gram36_left_eq : splitChild? row12269Orientation.signs box12269_9_gram36_run0 0 0 2 8 (-55825171224638) false = box12269_9_gram36_left := by decide +kernel

private def box12269_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram36_run0 0 0 2 8 (-55825171224638) true).map Grid.toRows)
private def box12269_9_gram36_right : Option (Grid 12) := box12269_9_gram36_rightRows.map Grid.ofRows
private theorem box12269_9_gram36_right_eq : splitChild? row12269Orientation.signs box12269_9_gram36_run0 0 0 2 8 (-55825171224638) true = box12269_9_gram36_right := by decide +kernel

private def box12269_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram36_left.bind (run row12269Orientation.signs 8 0x64b9b632b382b321b685b285b1828132))).map Grid.toRows)
private def box12269_9_gram37_run0 : Option (Grid 12) := box12269_9_gram37_run0Rows.map Grid.ofRows
private theorem box12269_9_gram37_run0_eq : (box12269_9_gram36_left.bind (run row12269Orientation.signs 8 0x64b9b632b382b321b685b285b1828132)) = box12269_9_gram37_run0 := by decide +kernel

private theorem box12269_9_gram37_run : box12269_9_gram36_left.bind (run row12269Orientation.signs 8 0x64b9b632b382b321b685b285b1828132) = box12269_9_gram37_run0 :=
  box12269_9_gram37_run0_eq

private def box12269_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram37_run0 0 0 3 6 (46338011280154) false).map Grid.toRows)
private def box12269_9_gram37_left : Option (Grid 12) := box12269_9_gram37_leftRows.map Grid.ofRows
private theorem box12269_9_gram37_left_eq : splitChild? row12269Orientation.signs box12269_9_gram37_run0 0 0 3 6 (46338011280154) false = box12269_9_gram37_left := by decide +kernel

private def box12269_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram37_run0 0 0 3 6 (46338011280154) true).map Grid.toRows)
private def box12269_9_gram37_right : Option (Grid 12) := box12269_9_gram37_rightRows.map Grid.ofRows
private theorem box12269_9_gram37_right_eq : splitChild? row12269Orientation.signs box12269_9_gram37_run0 0 0 3 6 (46338011280154) true = box12269_9_gram37_right := by decide +kernel

private def box12269_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram37_left.bind (run row12269Orientation.signs 11 0x92b691b2b6a7b721a276a67192769763726381636132))).map Grid.toRows)
private def box12269_9_gram38_run0 : Option (Grid 12) := box12269_9_gram38_run0Rows.map Grid.ofRows
private theorem box12269_9_gram38_run0_eq : (box12269_9_gram37_left.bind (run row12269Orientation.signs 11 0x92b691b2b6a7b721a276a67192769763726381636132)) = box12269_9_gram38_run0 := by decide +kernel

private theorem box12269_9_gram38_run : box12269_9_gram37_left.bind (run row12269Orientation.signs 11 0x92b691b2b6a7b721a276a67192769763726381636132) = box12269_9_gram38_run0 :=
  box12269_9_gram38_run0_eq

private def box12269_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram38_run0 0 0 2 8 (-72079053406000) false).map Grid.toRows)
private def box12269_9_gram38_left : Option (Grid 12) := box12269_9_gram38_leftRows.map Grid.ofRows
private theorem box12269_9_gram38_left_eq : splitChild? row12269Orientation.signs box12269_9_gram38_run0 0 0 2 8 (-72079053406000) false = box12269_9_gram38_left := by decide +kernel

private def box12269_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram38_run0 0 0 2 8 (-72079053406000) true).map Grid.toRows)
private def box12269_9_gram38_right : Option (Grid 12) := box12269_9_gram38_rightRows.map Grid.ofRows
private theorem box12269_9_gram38_right_eq : splitChild? row12269Orientation.signs box12269_9_gram38_run0 0 0 2 8 (-72079053406000) true = box12269_9_gram38_right := by decide +kernel

private def box12269_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram38_left.bind (run row12269Orientation.signs 13 0x80418431403184214321402142bab4214296b285b18281329281))).map Grid.toRows)
private def box12269_9_gram39_run0 : Option (Grid 12) := box12269_9_gram39_run0Rows.map Grid.ofRows
private theorem box12269_9_gram39_run0_eq : (box12269_9_gram38_left.bind (run row12269Orientation.signs 13 0x80418431403184214321402142bab4214296b285b18281329281)) = box12269_9_gram39_run0 := by decide +kernel

private theorem box12269_9_gram39_run : box12269_9_gram38_left.bind (run row12269Orientation.signs 13 0x80418431403184214321402142bab4214296b285b18281329281) = box12269_9_gram39_run0 :=
  box12269_9_gram39_run0_eq

def box12269_9_gram39 : Tree 12 := .close 13 0x80418431403184214321402142bab4214296b285b18281329281
private theorem box12269_9_gram39_checked : box12269_9_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram39_run (by decide +kernel)

private def box12269_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram38_right.bind (run row12269Orientation.signs 14 0xb841b42184214296927692839763726393b2b3826382b18286528132))).map Grid.toRows)
private def box12269_9_gram40_run0 : Option (Grid 12) := box12269_9_gram40_run0Rows.map Grid.ofRows
private theorem box12269_9_gram40_run0_eq : (box12269_9_gram38_right.bind (run row12269Orientation.signs 14 0xb841b42184214296927692839763726393b2b3826382b18286528132)) = box12269_9_gram40_run0 := by decide +kernel

private theorem box12269_9_gram40_run : box12269_9_gram38_right.bind (run row12269Orientation.signs 14 0xb841b42184214296927692839763726393b2b3826382b18286528132) = box12269_9_gram40_run0 :=
  box12269_9_gram40_run0_eq

def box12269_9_gram40 : Tree 12 := .close 14 0xb841b42184214296927692839763726393b2b3826382b18286528132
private theorem box12269_9_gram40_checked : box12269_9_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram40_run (by decide +kernel)

def box12269_9_gram38 : Tree 12 := .split 11 0x92b691b2b6a7b721a276a67192769763726381636132 2 8 (-72079053406000) box12269_9_gram39 box12269_9_gram40
private theorem box12269_9_gram38_checked : box12269_9_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram38_run box12269_9_gram38_left_eq box12269_9_gram38_right_eq box12269_9_gram39_checked box12269_9_gram40_checked

private def box12269_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram37_right.bind (run row12269Orientation.signs 18 0xa3b2a271a241a32142969286a1b28632b132a271862164b9b386a27672638652b6326132))).map Grid.toRows)
private def box12269_9_gram41_run0 : Option (Grid 12) := box12269_9_gram41_run0Rows.map Grid.ofRows
private theorem box12269_9_gram41_run0_eq : (box12269_9_gram37_right.bind (run row12269Orientation.signs 18 0xa3b2a271a241a32142969286a1b28632b132a271862164b9b386a27672638652b6326132)) = box12269_9_gram41_run0 := by decide +kernel

private theorem box12269_9_gram41_run : box12269_9_gram37_right.bind (run row12269Orientation.signs 18 0xa3b2a271a241a32142969286a1b28632b132a271862164b9b386a27672638652b6326132) = box12269_9_gram41_run0 :=
  box12269_9_gram41_run0_eq

def box12269_9_gram41 : Tree 12 := .close 18 0xa3b2a271a241a32142969286a1b28632b132a271862164b9b386a27672638652b6326132
private theorem box12269_9_gram41_checked : box12269_9_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram41_run (by decide +kernel)

def box12269_9_gram37 : Tree 12 := .split 8 0x64b9b632b382b321b685b285b1828132 3 6 (46338011280154) box12269_9_gram38 box12269_9_gram41
private theorem box12269_9_gram37_checked : box12269_9_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram37_run box12269_9_gram37_left_eq box12269_9_gram37_right_eq box12269_9_gram38_checked box12269_9_gram41_checked

private def box12269_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram36_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_9_gram42_run0 : Option (Grid 12) := box12269_9_gram42_run0Rows.map Grid.ofRows
private theorem box12269_9_gram42_run0_eq : (box12269_9_gram36_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_9_gram42_run0 := by decide +kernel

private theorem box12269_9_gram42_run : box12269_9_gram36_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_9_gram42_run0 :=
  box12269_9_gram42_run0_eq

def box12269_9_gram42 : Tree 12 := .close 2 0x86528632
private theorem box12269_9_gram42_checked : box12269_9_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram42_run (by decide +kernel)

def box12269_9_gram36 : Tree 12 := .split 6 0xb1525132a671516265326132 2 8 (-55825171224638) box12269_9_gram37 box12269_9_gram42
private theorem box12269_9_gram36_checked : box12269_9_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram36_run box12269_9_gram36_left_eq box12269_9_gram36_right_eq box12269_9_gram37_checked box12269_9_gram42_checked

private def box12269_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram35_right.bind (run row12269Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12269_9_gram43_run0 : Option (Grid 12) := box12269_9_gram43_run0Rows.map Grid.ofRows
private theorem box12269_9_gram43_run0_eq : (box12269_9_gram35_right.bind (run row12269Orientation.signs 2 0x61326032)) = box12269_9_gram43_run0 := by decide +kernel

private theorem box12269_9_gram43_run : box12269_9_gram35_right.bind (run row12269Orientation.signs 2 0x61326032) = box12269_9_gram43_run0 :=
  box12269_9_gram43_run0_eq

private def box12269_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram43_run0 0 0 2 8 (-55825171224638) false).map Grid.toRows)
private def box12269_9_gram43_left : Option (Grid 12) := box12269_9_gram43_leftRows.map Grid.ofRows
private theorem box12269_9_gram43_left_eq : splitChild? row12269Orientation.signs box12269_9_gram43_run0 0 0 2 8 (-55825171224638) false = box12269_9_gram43_left := by decide +kernel

private def box12269_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram43_run0 0 0 2 8 (-55825171224638) true).map Grid.toRows)
private def box12269_9_gram43_right : Option (Grid 12) := box12269_9_gram43_rightRows.map Grid.ofRows
private theorem box12269_9_gram43_right_eq : splitChild? row12269Orientation.signs box12269_9_gram43_run0 0 0 2 8 (-55825171224638) true = box12269_9_gram43_right := by decide +kernel

private def box12269_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram43_left.bind (run row12269Orientation.signs 7 0x1063638261828621863061838132))).map Grid.toRows)
private def box12269_9_gram44_run0 : Option (Grid 12) := box12269_9_gram44_run0Rows.map Grid.ofRows
private theorem box12269_9_gram44_run0_eq : (box12269_9_gram43_left.bind (run row12269Orientation.signs 7 0x1063638261828621863061838132)) = box12269_9_gram44_run0 := by decide +kernel

private theorem box12269_9_gram44_run : box12269_9_gram43_left.bind (run row12269Orientation.signs 7 0x1063638261828621863061838132) = box12269_9_gram44_run0 :=
  box12269_9_gram44_run0_eq

def box12269_9_gram44 : Tree 12 := .close 7 0x1063638261828621863061838132
private theorem box12269_9_gram44_checked : box12269_9_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram44_run (by decide +kernel)

private def box12269_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram43_right.bind (run row12269Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12269_9_gram45_run0 : Option (Grid 12) := box12269_9_gram45_run0Rows.map Grid.ofRows
private theorem box12269_9_gram45_run0_eq : (box12269_9_gram43_right.bind (run row12269Orientation.signs 3 0x816286328132)) = box12269_9_gram45_run0 := by decide +kernel

private theorem box12269_9_gram45_run : box12269_9_gram43_right.bind (run row12269Orientation.signs 3 0x816286328132) = box12269_9_gram45_run0 :=
  box12269_9_gram45_run0_eq

def box12269_9_gram45 : Tree 12 := .close 3 0x816286328132
private theorem box12269_9_gram45_checked : box12269_9_gram45.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram45_run (by decide +kernel)

def box12269_9_gram43 : Tree 12 := .split 2 0x61326032 2 8 (-55825171224638) box12269_9_gram44 box12269_9_gram45
private theorem box12269_9_gram43_checked : box12269_9_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram43_run box12269_9_gram43_left_eq box12269_9_gram43_right_eq box12269_9_gram44_checked box12269_9_gram45_checked

def box12269_9_gram35 : Tree 12 := .split 12 0x213042103210213032102130321061302130321060322130 3 6 (69358615698395) box12269_9_gram36 box12269_9_gram43
private theorem box12269_9_gram35_checked : box12269_9_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram35_run box12269_9_gram35_left_eq box12269_9_gram35_right_eq box12269_9_gram36_checked box12269_9_gram43_checked

def box12269_9_gram15 : Tree 12 := .split 1 0xb285 2 3 (88332934911542) box12269_9_gram16 box12269_9_gram35
private theorem box12269_9_gram15_checked : box12269_9_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram15_run box12269_9_gram15_left_eq box12269_9_gram15_right_eq box12269_9_gram16_checked box12269_9_gram35_checked

def box12269_9_gram1 : Tree 12 := .split 0 0x0 2 8 (-88332935587362) box12269_9_gram2 box12269_9_gram15
private theorem box12269_9_gram1_checked : box12269_9_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram1_run box12269_9_gram1_left_eq box12269_9_gram1_right_eq box12269_9_gram2_checked box12269_9_gram15_checked

private def box12269_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram0_right.bind (run row12269Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12269_9_gram46_run0 : Option (Grid 12) := box12269_9_gram46_run0Rows.map Grid.ofRows
private theorem box12269_9_gram46_run0_eq : (box12269_9_gram0_right.bind (run row12269Orientation.signs 1 0x8673)) = box12269_9_gram46_run0 := by decide +kernel

private theorem box12269_9_gram46_run : box12269_9_gram0_right.bind (run row12269Orientation.signs 1 0x8673) = box12269_9_gram46_run0 :=
  box12269_9_gram46_run0_eq

private def box12269_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram46_run0 0 0 2 8 (-88332935587362) false).map Grid.toRows)
private def box12269_9_gram46_left : Option (Grid 12) := box12269_9_gram46_leftRows.map Grid.ofRows
private theorem box12269_9_gram46_left_eq : splitChild? row12269Orientation.signs box12269_9_gram46_run0 0 0 2 8 (-88332935587362) false = box12269_9_gram46_left := by decide +kernel

private def box12269_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram46_run0 0 0 2 8 (-88332935587362) true).map Grid.toRows)
private def box12269_9_gram46_right : Option (Grid 12) := box12269_9_gram46_rightRows.map Grid.ofRows
private theorem box12269_9_gram46_right_eq : splitChild? row12269Orientation.signs box12269_9_gram46_run0 0 0 2 8 (-88332935587362) true = box12269_9_gram46_right := by decide +kernel

private def box12269_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram46_left.bind (run row12269Orientation.signs 11 0x32b882b5b28582b5b285b65282b5b285658282b5b285))).map Grid.toRows)
private def box12269_9_gram47_run0 : Option (Grid 12) := box12269_9_gram47_run0Rows.map Grid.ofRows
private theorem box12269_9_gram47_run0_eq : (box12269_9_gram46_left.bind (run row12269Orientation.signs 11 0x32b882b5b28582b5b285b65282b5b285658282b5b285)) = box12269_9_gram47_run0 := by decide +kernel

private theorem box12269_9_gram47_run : box12269_9_gram46_left.bind (run row12269Orientation.signs 11 0x32b882b5b28582b5b285b65282b5b285658282b5b285) = box12269_9_gram47_run0 :=
  box12269_9_gram47_run0_eq

private def box12269_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram47_run0 0 0 2 3 (79689209403705) false).map Grid.toRows)
private def box12269_9_gram47_left : Option (Grid 12) := box12269_9_gram47_leftRows.map Grid.ofRows
private theorem box12269_9_gram47_left_eq : splitChild? row12269Orientation.signs box12269_9_gram47_run0 0 0 2 3 (79689209403705) false = box12269_9_gram47_left := by decide +kernel

private def box12269_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram47_run0 0 0 2 3 (79689209403705) true).map Grid.toRows)
private def box12269_9_gram47_right : Option (Grid 12) := box12269_9_gram47_rightRows.map Grid.ofRows
private theorem box12269_9_gram47_right_eq : splitChild? row12269Orientation.signs box12269_9_gram47_run0 0 0 2 3 (79689209403705) true = box12269_9_gram47_right := by decide +kernel

private def box12269_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram47_left.bind (run row12269Orientation.signs 9 0xb362b63263b832b8b386b683b682b3828632))).map Grid.toRows)
private def box12269_9_gram48_run0 : Option (Grid 12) := box12269_9_gram48_run0Rows.map Grid.ofRows
private theorem box12269_9_gram48_run0_eq : (box12269_9_gram47_left.bind (run row12269Orientation.signs 9 0xb362b63263b832b8b386b683b682b3828632)) = box12269_9_gram48_run0 := by decide +kernel

private theorem box12269_9_gram48_run : box12269_9_gram47_left.bind (run row12269Orientation.signs 9 0xb362b63263b832b8b386b683b682b3828632) = box12269_9_gram48_run0 :=
  box12269_9_gram48_run0_eq

def box12269_9_gram48 : Tree 12 := .close 9 0xb362b63263b832b8b386b683b682b3828632
private theorem box12269_9_gram48_checked : box12269_9_gram48.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram48_run (by decide +kernel)

private def box12269_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram47_right.bind (run row12269Orientation.signs 10 0x327672b1b1828162863261322130612032102130))).map Grid.toRows)
private def box12269_9_gram49_run0 : Option (Grid 12) := box12269_9_gram49_run0Rows.map Grid.ofRows
private theorem box12269_9_gram49_run0_eq : (box12269_9_gram47_right.bind (run row12269Orientation.signs 10 0x327672b1b1828162863261322130612032102130)) = box12269_9_gram49_run0 := by decide +kernel

private theorem box12269_9_gram49_run : box12269_9_gram47_right.bind (run row12269Orientation.signs 10 0x327672b1b1828162863261322130612032102130) = box12269_9_gram49_run0 :=
  box12269_9_gram49_run0_eq

def box12269_9_gram49 : Tree 12 := .close 10 0x327672b1b1828162863261322130612032102130
private theorem box12269_9_gram49_checked : box12269_9_gram49.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram49_run (by decide +kernel)

def box12269_9_gram47 : Tree 12 := .split 11 0x32b882b5b28582b5b285b65282b5b285658282b5b285 2 3 (79689209403705) box12269_9_gram48 box12269_9_gram49
private theorem box12269_9_gram47_checked : box12269_9_gram47.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram47_run box12269_9_gram47_left_eq box12269_9_gram47_right_eq box12269_9_gram48_checked box12269_9_gram49_checked

private theorem box12269_9_gram50_run : box12269_9_gram46_right.bind (run row12269Orientation.signs 0 0x0) = box12269_9_gram46_right :=
  run_from_zero row12269Orientation.signs 0 box12269_9_gram46_right

private def box12269_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram46_right 0 0 2 3 (88332934911542) false).map Grid.toRows)
private def box12269_9_gram50_left : Option (Grid 12) := box12269_9_gram50_leftRows.map Grid.ofRows
private theorem box12269_9_gram50_left_eq : splitChild? row12269Orientation.signs box12269_9_gram46_right 0 0 2 3 (88332934911542) false = box12269_9_gram50_left := by decide +kernel

private def box12269_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram46_right 0 0 2 3 (88332934911542) true).map Grid.toRows)
private def box12269_9_gram50_right : Option (Grid 12) := box12269_9_gram50_rightRows.map Grid.ofRows
private theorem box12269_9_gram50_right_eq : splitChild? row12269Orientation.signs box12269_9_gram46_right 0 0 2 3 (88332934911542) true = box12269_9_gram50_right := by decide +kernel

private def box12269_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram50_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_9_gram51_run0 : Option (Grid 12) := box12269_9_gram51_run0Rows.map Grid.ofRows
private theorem box12269_9_gram51_run0_eq : (box12269_9_gram50_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_9_gram51_run0 := by decide +kernel

private theorem box12269_9_gram51_run : box12269_9_gram50_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_9_gram51_run0 :=
  box12269_9_gram51_run0_eq

private def box12269_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram51_run0 0 0 3 6 (161441033371359) false).map Grid.toRows)
private def box12269_9_gram51_left : Option (Grid 12) := box12269_9_gram51_leftRows.map Grid.ofRows
private theorem box12269_9_gram51_left_eq : splitChild? row12269Orientation.signs box12269_9_gram51_run0 0 0 3 6 (161441033371359) false = box12269_9_gram51_left := by decide +kernel

private def box12269_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram51_run0 0 0 3 6 (161441033371359) true).map Grid.toRows)
private def box12269_9_gram51_right : Option (Grid 12) := box12269_9_gram51_rightRows.map Grid.ofRows
private theorem box12269_9_gram51_right_eq : splitChild? row12269Orientation.signs box12269_9_gram51_run0 0 0 3 6 (161441033371359) true = box12269_9_gram51_right := by decide +kernel

private def box12269_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram51_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_9_gram52_run0 : Option (Grid 12) := box12269_9_gram52_run0Rows.map Grid.ofRows
private theorem box12269_9_gram52_run0_eq : (box12269_9_gram51_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_9_gram52_run0 := by decide +kernel

private theorem box12269_9_gram52_run : box12269_9_gram51_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_9_gram52_run0 :=
  box12269_9_gram52_run0_eq

private def box12269_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram52_run0 0 0 2 8 (-55825171224638) false).map Grid.toRows)
private def box12269_9_gram52_left : Option (Grid 12) := box12269_9_gram52_leftRows.map Grid.ofRows
private theorem box12269_9_gram52_left_eq : splitChild? row12269Orientation.signs box12269_9_gram52_run0 0 0 2 8 (-55825171224638) false = box12269_9_gram52_left := by decide +kernel

private def box12269_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram52_run0 0 0 2 8 (-55825171224638) true).map Grid.toRows)
private def box12269_9_gram52_right : Option (Grid 12) := box12269_9_gram52_rightRows.map Grid.ofRows
private theorem box12269_9_gram52_right_eq : splitChild? row12269Orientation.signs box12269_9_gram52_run0 0 0 2 8 (-55825171224638) true = box12269_9_gram52_right := by decide +kernel

private def box12269_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram52_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_9_gram53_run0 : Option (Grid 12) := box12269_9_gram53_run0Rows.map Grid.ofRows
private theorem box12269_9_gram53_run0_eq : (box12269_9_gram52_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_9_gram53_run0 := by decide +kernel

private theorem box12269_9_gram53_run : box12269_9_gram52_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_9_gram53_run0 :=
  box12269_9_gram53_run0_eq

private def box12269_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram53_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box12269_9_gram53_left : Option (Grid 12) := box12269_9_gram53_leftRows.map Grid.ofRows
private theorem box12269_9_gram53_left_eq : splitChild? row12269Orientation.signs box12269_9_gram53_run0 0 0 2 3 (55825170886728) false = box12269_9_gram53_left := by decide +kernel

private def box12269_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_9_gram53_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box12269_9_gram53_right : Option (Grid 12) := box12269_9_gram53_rightRows.map Grid.ofRows
private theorem box12269_9_gram53_right_eq : splitChild? row12269Orientation.signs box12269_9_gram53_run0 0 0 2 3 (55825170886728) true = box12269_9_gram53_right := by decide +kernel

private def box12269_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram53_left.bind (run row12269Orientation.signs 3 0x906393b2b382))).map Grid.toRows)
private def box12269_9_gram54_run0 : Option (Grid 12) := box12269_9_gram54_run0Rows.map Grid.ofRows
private theorem box12269_9_gram54_run0_eq : (box12269_9_gram53_left.bind (run row12269Orientation.signs 3 0x906393b2b382)) = box12269_9_gram54_run0 := by decide +kernel

private theorem box12269_9_gram54_run : box12269_9_gram53_left.bind (run row12269Orientation.signs 3 0x906393b2b382) = box12269_9_gram54_run0 :=
  box12269_9_gram54_run0_eq

def box12269_9_gram54 : Tree 12 := .close 3 0x906393b2b382
private theorem box12269_9_gram54_checked : box12269_9_gram54.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box12269_9_gram54_run (by decide +kernel)

private def box12269_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram53_right.bind (run row12269Orientation.signs 5 0x21838162863261322130))).map Grid.toRows)
private def box12269_9_gram55_run0 : Option (Grid 12) := box12269_9_gram55_run0Rows.map Grid.ofRows
private theorem box12269_9_gram55_run0_eq : (box12269_9_gram53_right.bind (run row12269Orientation.signs 5 0x21838162863261322130)) = box12269_9_gram55_run0 := by decide +kernel

private theorem box12269_9_gram55_run : box12269_9_gram53_right.bind (run row12269Orientation.signs 5 0x21838162863261322130) = box12269_9_gram55_run0 :=
  box12269_9_gram55_run0_eq

def box12269_9_gram55 : Tree 12 := .close 5 0x21838162863261322130
private theorem box12269_9_gram55_checked : box12269_9_gram55.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram55_run (by decide +kernel)

def box12269_9_gram53 : Tree 12 := .split 1 0xb285 2 3 (55825170886728) box12269_9_gram54 box12269_9_gram55
private theorem box12269_9_gram53_checked : box12269_9_gram53.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram53_run box12269_9_gram53_left_eq box12269_9_gram53_right_eq box12269_9_gram54_checked box12269_9_gram55_checked

private def box12269_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram52_right.bind (run row12269Orientation.signs 2 0x80638620))).map Grid.toRows)
private def box12269_9_gram56_run0 : Option (Grid 12) := box12269_9_gram56_run0Rows.map Grid.ofRows
private theorem box12269_9_gram56_run0_eq : (box12269_9_gram52_right.bind (run row12269Orientation.signs 2 0x80638620)) = box12269_9_gram56_run0 := by decide +kernel

private theorem box12269_9_gram56_run : box12269_9_gram52_right.bind (run row12269Orientation.signs 2 0x80638620) = box12269_9_gram56_run0 :=
  box12269_9_gram56_run0_eq

def box12269_9_gram56 : Tree 12 := .close 2 0x80638620
private theorem box12269_9_gram56_checked : box12269_9_gram56.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram56_run (by decide +kernel)

def box12269_9_gram52 : Tree 12 := .split 1 0x6130 2 8 (-55825171224638) box12269_9_gram53 box12269_9_gram56
private theorem box12269_9_gram52_checked : box12269_9_gram52.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram52_run box12269_9_gram52_left_eq box12269_9_gram52_right_eq box12269_9_gram53_checked box12269_9_gram56_checked

private def box12269_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram51_right.bind (run row12269Orientation.signs 6 0x863086206082806260328630))).map Grid.toRows)
private def box12269_9_gram57_run0 : Option (Grid 12) := box12269_9_gram57_run0Rows.map Grid.ofRows
private theorem box12269_9_gram57_run0_eq : (box12269_9_gram51_right.bind (run row12269Orientation.signs 6 0x863086206082806260328630)) = box12269_9_gram57_run0 := by decide +kernel

private theorem box12269_9_gram57_run : box12269_9_gram51_right.bind (run row12269Orientation.signs 6 0x863086206082806260328630) = box12269_9_gram57_run0 :=
  box12269_9_gram57_run0_eq

def box12269_9_gram57 : Tree 12 := .close 6 0x863086206082806260328630
private theorem box12269_9_gram57_checked : box12269_9_gram57.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram57_run (by decide +kernel)

def box12269_9_gram51 : Tree 12 := .split 1 0x6032 3 6 (161441033371359) box12269_9_gram52 box12269_9_gram57
private theorem box12269_9_gram51_checked : box12269_9_gram51.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box12269_9_gram51_run box12269_9_gram51_left_eq box12269_9_gram51_right_eq box12269_9_gram52_checked box12269_9_gram57_checked

private def box12269_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_9_gram50_right.bind (run row12269Orientation.signs 19 0x8162863281328231321081628632823121303210816286326132213061203210213032102130))).map Grid.toRows)
private def box12269_9_gram58_run0 : Option (Grid 12) := box12269_9_gram58_run0Rows.map Grid.ofRows
private theorem box12269_9_gram58_run0_eq : (box12269_9_gram50_right.bind (run row12269Orientation.signs 19 0x8162863281328231321081628632823121303210816286326132213061203210213032102130)) = box12269_9_gram58_run0 := by decide +kernel

private theorem box12269_9_gram58_run : box12269_9_gram50_right.bind (run row12269Orientation.signs 19 0x8162863281328231321081628632823121303210816286326132213061203210213032102130) = box12269_9_gram58_run0 :=
  box12269_9_gram58_run0_eq

def box12269_9_gram58 : Tree 12 := .close 19 0x8162863281328231321081628632823121303210816286326132213061203210213032102130
private theorem box12269_9_gram58_checked : box12269_9_gram58.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box12269_9_gram58_run (by decide +kernel)

def box12269_9_gram50 : Tree 12 := .split 0 0x0 2 3 (88332934911542) box12269_9_gram51 box12269_9_gram58
private theorem box12269_9_gram50_checked : box12269_9_gram50.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram50_run box12269_9_gram50_left_eq box12269_9_gram50_right_eq box12269_9_gram51_checked box12269_9_gram58_checked

def box12269_9_gram46 : Tree 12 := .split 1 0x8673 2 8 (-88332935587362) box12269_9_gram47 box12269_9_gram50
private theorem box12269_9_gram46_checked : box12269_9_gram46.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_9_gram46_run box12269_9_gram46_left_eq box12269_9_gram46_right_eq box12269_9_gram47_checked box12269_9_gram50_checked

def box12269_9_gram0 : Tree 12 := .split 3 0x40313210b1a4 3 6 (115399824534877) box12269_9_gram1 box12269_9_gram46
private theorem box12269_9_gram0_checked : box12269_9_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_9_start = true :=
  Tree.checkToFrom_split_eq box12269_9_gram0_run box12269_9_gram0_left_eq box12269_9_gram0_right_eq box12269_9_gram1_checked box12269_9_gram46_checked

def box12269_9 : CoherenceTree 12 := .box box12269_9_gram0

theorem box12269_9_checked : box12269_9.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12269_9_gram0)
    box12269_9_start_eq box12269_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
