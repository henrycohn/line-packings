module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26277 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26277_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26277Pattern row26277Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box26277_1_start : Option (Grid 12) := box26277_1_startRows.map Grid.ofRows
private theorem box26277_1_start_eq : (some (angleStart row26277Pattern row26277Cuts (204157319045446, 204526754952379))) = box26277_1_start := by decide +kernel

private def box26277_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_start.bind (run row26277Orientation.signs 5 0x54737153853150212150))).map Grid.toRows)
private def box26277_1_gram0_run0 : Option (Grid 12) := box26277_1_gram0_run0Rows.map Grid.ofRows
private theorem box26277_1_gram0_run0_eq : (box26277_1_start.bind (run row26277Orientation.signs 5 0x54737153853150212150)) = box26277_1_gram0_run0 := by decide +kernel

private theorem box26277_1_gram0_run : box26277_1_start.bind (run row26277Orientation.signs 5 0x54737153853150212150) = box26277_1_gram0_run0 :=
  box26277_1_gram0_run0_eq

private def box26277_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram0_run0 0 0 0 11 (61494168619686) false).map Grid.toRows)
private def box26277_1_gram0_left : Option (Grid 12) := box26277_1_gram0_leftRows.map Grid.ofRows
private theorem box26277_1_gram0_left_eq : splitChild? row26277Orientation.signs box26277_1_gram0_run0 0 0 0 11 (61494168619686) false = box26277_1_gram0_left := by decide +kernel

private def box26277_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram0_run0 0 0 0 11 (61494168619686) true).map Grid.toRows)
private def box26277_1_gram0_right : Option (Grid 12) := box26277_1_gram0_rightRows.map Grid.ofRows
private theorem box26277_1_gram0_right_eq : splitChild? row26277Orientation.signs box26277_1_gram0_run0 0 0 0 11 (61494168619686) true = box26277_1_gram0_right := by decide +kernel

private def box26277_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b340b043b375b540b043714070b4))).map Grid.toRows)
private def box26277_1_gram1_run0 : Option (Grid 12) := box26277_1_gram1_run0Rows.map Grid.ofRows
private theorem box26277_1_gram1_run0_eq : (box26277_1_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b340b043b375b540b043714070b4)) = box26277_1_gram1_run0 := by decide +kernel

private theorem box26277_1_gram1_run : box26277_1_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b340b043b375b540b043714070b4) = box26277_1_gram1_run0 :=
  box26277_1_gram1_run0_eq

private def box26277_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram1_run0 0 0 0 11 (6279068881573) false).map Grid.toRows)
private def box26277_1_gram1_left : Option (Grid 12) := box26277_1_gram1_leftRows.map Grid.ofRows
private theorem box26277_1_gram1_left_eq : splitChild? row26277Orientation.signs box26277_1_gram1_run0 0 0 0 11 (6279068881573) false = box26277_1_gram1_left := by decide +kernel

private def box26277_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram1_run0 0 0 0 11 (6279068881573) true).map Grid.toRows)
private def box26277_1_gram1_right : Option (Grid 12) := box26277_1_gram1_rightRows.map Grid.ofRows
private theorem box26277_1_gram1_right_eq : splitChild? row26277Orientation.signs box26277_1_gram1_run0 0 0 0 11 (6279068881573) true = box26277_1_gram1_right := by decide +kernel

private def box26277_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram1_left.bind (run row26277Orientation.signs 9 0xb054504354b1b451b04154b0b470b140b120))).map Grid.toRows)
private def box26277_1_gram2_run0 : Option (Grid 12) := box26277_1_gram2_run0Rows.map Grid.ofRows
private theorem box26277_1_gram2_run0_eq : (box26277_1_gram1_left.bind (run row26277Orientation.signs 9 0xb054504354b1b451b04154b0b470b140b120)) = box26277_1_gram2_run0 := by decide +kernel

private theorem box26277_1_gram2_run : box26277_1_gram1_left.bind (run row26277Orientation.signs 9 0xb054504354b1b451b04154b0b470b140b120) = box26277_1_gram2_run0 :=
  box26277_1_gram2_run0_eq

def box26277_1_gram2 : Tree 12 := .close 9 0xb054504354b1b451b04154b0b470b140b120
private theorem box26277_1_gram2_checked : box26277_1_gram2.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box26277_1_gram2_run (by decide +kernel)

private def box26277_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram1_right.bind (run row26277Orientation.signs 27 0xb07570b450b1504154b0b140b510b41050b7b17571b470b4b541b04150212150b140b41050b7b175b541b041b17571b4b541b140b130))).map Grid.toRows)
private def box26277_1_gram3_run0 : Option (Grid 12) := box26277_1_gram3_run0Rows.map Grid.ofRows
private theorem box26277_1_gram3_run0_eq : (box26277_1_gram1_right.bind (run row26277Orientation.signs 27 0xb07570b450b1504154b0b140b510b41050b7b17571b470b4b541b04150212150b140b41050b7b175b541b041b17571b4b541b140b130)) = box26277_1_gram3_run0 := by decide +kernel

private theorem box26277_1_gram3_run : box26277_1_gram1_right.bind (run row26277Orientation.signs 27 0xb07570b450b1504154b0b140b510b41050b7b17571b470b4b541b04150212150b140b41050b7b175b541b041b17571b4b541b140b130) = box26277_1_gram3_run0 :=
  box26277_1_gram3_run0_eq

def box26277_1_gram3 : Tree 12 := .close 27 0xb07570b450b1504154b0b140b510b41050b7b17571b470b4b541b04150212150b140b41050b7b175b541b041b17571b4b541b140b130
private theorem box26277_1_gram3_checked : box26277_1_gram3.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box26277_1_gram3_run (by decide +kernel)

def box26277_1_gram1 : Tree 12 := .split 9 0xb175b540b340b043b375b540b043714070b4 0 11 (6279068881573) box26277_1_gram2 box26277_1_gram3
private theorem box26277_1_gram1_checked : box26277_1_gram1.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box26277_1_gram1_run box26277_1_gram1_left_eq box26277_1_gram1_right_eq box26277_1_gram2_checked box26277_1_gram3_checked

private theorem box26277_1_gram4_run : box26277_1_gram0_right.bind (run row26277Orientation.signs 0 0x0) = box26277_1_gram0_right :=
  run_from_zero row26277Orientation.signs 0 box26277_1_gram0_right

private def box26277_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram0_right 0 0 0 11 (133010461786032) false).map Grid.toRows)
private def box26277_1_gram4_left : Option (Grid 12) := box26277_1_gram4_leftRows.map Grid.ofRows
private theorem box26277_1_gram4_left_eq : splitChild? row26277Orientation.signs box26277_1_gram0_right 0 0 0 11 (133010461786032) false = box26277_1_gram4_left := by decide +kernel

private def box26277_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram0_right 0 0 0 11 (133010461786032) true).map Grid.toRows)
private def box26277_1_gram4_right : Option (Grid 12) := box26277_1_gram4_rightRows.map Grid.ofRows
private theorem box26277_1_gram4_right_eq : splitChild? row26277Orientation.signs box26277_1_gram0_right 0 0 0 11 (133010461786032) true = box26277_1_gram4_right := by decide +kernel

private def box26277_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram4_left.bind (run row26277Orientation.signs 2 0xb130b340))).map Grid.toRows)
private def box26277_1_gram5_run0 : Option (Grid 12) := box26277_1_gram5_run0Rows.map Grid.ofRows
private theorem box26277_1_gram5_run0_eq : (box26277_1_gram4_left.bind (run row26277Orientation.signs 2 0xb130b340)) = box26277_1_gram5_run0 := by decide +kernel

private theorem box26277_1_gram5_run : box26277_1_gram4_left.bind (run row26277Orientation.signs 2 0xb130b340) = box26277_1_gram5_run0 :=
  box26277_1_gram5_run0_eq

private def box26277_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram5_run0 0 0 0 7 (77004252111439) false).map Grid.toRows)
private def box26277_1_gram5_left : Option (Grid 12) := box26277_1_gram5_leftRows.map Grid.ofRows
private theorem box26277_1_gram5_left_eq : splitChild? row26277Orientation.signs box26277_1_gram5_run0 0 0 0 7 (77004252111439) false = box26277_1_gram5_left := by decide +kernel

private def box26277_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram5_run0 0 0 0 7 (77004252111439) true).map Grid.toRows)
private def box26277_1_gram5_right : Option (Grid 12) := box26277_1_gram5_rightRows.map Grid.ofRows
private theorem box26277_1_gram5_right_eq : splitChild? row26277Orientation.signs box26277_1_gram5_run0 0 0 0 7 (77004252111439) true = box26277_1_gram5_right := by decide +kernel

private def box26277_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram5_left.bind (run row26277Orientation.signs 2 0x71407130))).map Grid.toRows)
private def box26277_1_gram6_run0 : Option (Grid 12) := box26277_1_gram6_run0Rows.map Grid.ofRows
private theorem box26277_1_gram6_run0_eq : (box26277_1_gram5_left.bind (run row26277Orientation.signs 2 0x71407130)) = box26277_1_gram6_run0 := by decide +kernel

private theorem box26277_1_gram6_run : box26277_1_gram5_left.bind (run row26277Orientation.signs 2 0x71407130) = box26277_1_gram6_run0 :=
  box26277_1_gram6_run0_eq

private def box26277_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram6_run0 0 0 0 11 (97252315202859) false).map Grid.toRows)
private def box26277_1_gram6_left : Option (Grid 12) := box26277_1_gram6_leftRows.map Grid.ofRows
private theorem box26277_1_gram6_left_eq : splitChild? row26277Orientation.signs box26277_1_gram6_run0 0 0 0 11 (97252315202859) false = box26277_1_gram6_left := by decide +kernel

private def box26277_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram6_run0 0 0 0 11 (97252315202859) true).map Grid.toRows)
private def box26277_1_gram6_right : Option (Grid 12) := box26277_1_gram6_rightRows.map Grid.ofRows
private theorem box26277_1_gram6_right_eq : splitChild? row26277Orientation.signs box26277_1_gram6_run0 0 0 0 11 (97252315202859) true = box26277_1_gram6_right := by decide +kernel

private def box26277_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram6_left.bind (run row26277Orientation.signs 32 0x503153b885b750b7b3878573b341534187b0b4705470b540b14073b870b8804354b15081b341b0418431803187b084b0b17581758573b041b54085b7b1758043502187b084b02150b540804354b184b05470541050b7b17580b3b541b540b340b140))).map Grid.toRows)
private def box26277_1_gram7_run0 : Option (Grid 12) := box26277_1_gram7_run0Rows.map Grid.ofRows
private theorem box26277_1_gram7_run0_eq : (box26277_1_gram6_left.bind (run row26277Orientation.signs 32 0x503153b885b750b7b3878573b341534187b0b4705470b540b14073b870b8804354b15081b341b0418431803187b084b0b17581758573b041b54085b7b1758043502187b084b02150b540804354b184b05470541050b7b17580b3b541b540b340b140)) = box26277_1_gram7_run0 := by decide +kernel

private def box26277_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram7_run0.bind (run row26277Orientation.signs 17 0x503153b885b750b7b3878573b341534187b0b4705470b540b14073b870b8804354b1))).map Grid.toRows)
private def box26277_1_gram7_run32 : Option (Grid 12) := box26277_1_gram7_run32Rows.map Grid.ofRows
private theorem box26277_1_gram7_run32_eq : (box26277_1_gram7_run0.bind (run row26277Orientation.signs 17 0x503153b885b750b7b3878573b341534187b0b4705470b540b14073b870b8804354b1)) = box26277_1_gram7_run32 := by decide +kernel

private theorem box26277_1_gram7_run : box26277_1_gram6_left.bind (run row26277Orientation.signs 49 0x503153b885b750b7b3878573b341534187b0b4705470b540b14073b870b8804354b15081b341b0418431803187b084b0b17581758573b041b54085b7b1758043502187b084b02150b540804354b184b05470541050b7b17580b3b541b540b340b140) = box26277_1_gram7_run32 :=
  run_from_eq row26277Orientation.signs 32 17 0x503153b885b750b7b3878573b341534187b0b4705470b540b14073b870b8804354b15081b341b0418431803187b084b0b17581758573b041b54085b7b1758043502187b084b02150b540804354b184b05470541050b7b17580b3b541b540b340b140 box26277_1_gram7_run0_eq (box26277_1_gram7_run32_eq)

def box26277_1_gram7 : Tree 12 := .close 49 0x503153b885b750b7b3878573b341534187b0b4705470b540b14073b870b8804354b15081b341b0418431803187b084b0b17581758573b041b54085b7b1758043502187b084b02150b540804354b184b05470541050b7b17580b3b541b540b340b140
private theorem box26277_1_gram7_checked : box26277_1_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box26277_1_gram7_run (by decide +kernel)

private def box26277_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram6_right.bind (run row26277Orientation.signs 32 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175638481438043508154718751843180317140843070b885b780b781758573547381438043875184b0b47073407140843070b885b780b7817585738143804387b084b073407140843070b885b780b7804387b084b070b880b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340))).map Grid.toRows)
private def box26277_1_gram8_run0 : Option (Grid 12) := box26277_1_gram8_run0Rows.map Grid.ofRows
private theorem box26277_1_gram8_run0_eq : (box26277_1_gram6_right.bind (run row26277Orientation.signs 32 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175638481438043508154718751843180317140843070b885b780b781758573547381438043875184b0b47073407140843070b885b780b7817585738143804387b084b073407140843070b885b780b7804387b084b070b880b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340)) = box26277_1_gram8_run0 := by decide +kernel

private def box26277_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram8_run0.bind (run row26277Orientation.signs 32 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175638481438043508154718751843180317140843070b885b780b781758573547381438043875184b0b47073407140843070b885b780b7817585738143804387b0))).map Grid.toRows)
private def box26277_1_gram8_run32 : Option (Grid 12) := box26277_1_gram8_run32Rows.map Grid.ofRows
private theorem box26277_1_gram8_run32_eq : (box26277_1_gram8_run0.bind (run row26277Orientation.signs 32 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175638481438043508154718751843180317140843070b885b780b781758573547381438043875184b0b47073407140843070b885b780b7817585738143804387b0)) = box26277_1_gram8_run32 := by decide +kernel

private def box26277_1_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram8_run32.bind (run row26277Orientation.signs 32 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175))).map Grid.toRows)
private def box26277_1_gram8_run64 : Option (Grid 12) := box26277_1_gram8_run64Rows.map Grid.ofRows
private theorem box26277_1_gram8_run64_eq : (box26277_1_gram8_run32.bind (run row26277Orientation.signs 32 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175)) = box26277_1_gram8_run64 := by decide +kernel

private theorem box26277_1_gram8_run : box26277_1_gram6_right.bind (run row26277Orientation.signs 96 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175638481438043508154718751843180317140843070b885b780b781758573547381438043875184b0b47073407140843070b885b780b7817585738143804387b084b073407140843070b885b780b7804387b084b070b880b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340) = box26277_1_gram8_run64 :=
  run_from_eq row26277Orientation.signs 32 64 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175638481438043508154718751843180317140843070b885b780b781758573547381438043875184b0b47073407140843070b885b780b7817585738143804387b084b073407140843070b885b780b7804387b084b070b880b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340 box26277_1_gram8_run0_eq (run_from_eq row26277Orientation.signs 32 32 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175638481438043508154718751843180317140843070b885b780b781758573547381438043875184b0b47073407140843070b885b780b7817585738143804387b0 box26277_1_gram8_run32_eq (box26277_1_gram8_run64_eq))

def box26277_1_gram8 : Tree 12 := .close 96 0x5064658385736573507386436372607276427681548186715471875173415341704184315480547042703270425073407140843070b885b780b7508771858175638481438043508154718751843180317140843070b885b780b781758573547381438043875184b0b47073407140843070b885b780b7817585738143804387b084b073407140843070b885b780b7804387b084b070b880b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340
private theorem box26277_1_gram8_checked : box26277_1_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box26277_1_gram8_run (by decide +kernel)

def box26277_1_gram6 : Tree 12 := .split 2 0x71407130 0 11 (97252315202859) box26277_1_gram7 box26277_1_gram8
private theorem box26277_1_gram6_checked : box26277_1_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box26277_1_gram6_run box26277_1_gram6_left_eq box26277_1_gram6_right_eq box26277_1_gram7_checked box26277_1_gram8_checked

private def box26277_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram5_right.bind (run row26277Orientation.signs 11 0xb672b273b27071407032325060725041547032707640))).map Grid.toRows)
private def box26277_1_gram9_run0 : Option (Grid 12) := box26277_1_gram9_run0Rows.map Grid.ofRows
private theorem box26277_1_gram9_run0_eq : (box26277_1_gram5_right.bind (run row26277Orientation.signs 11 0xb672b273b27071407032325060725041547032707640)) = box26277_1_gram9_run0 := by decide +kernel

private theorem box26277_1_gram9_run : box26277_1_gram5_right.bind (run row26277Orientation.signs 11 0xb672b273b27071407032325060725041547032707640) = box26277_1_gram9_run0 :=
  box26277_1_gram9_run0_eq

private def box26277_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram9_run0 0 0 0 11 (97252315202859) false).map Grid.toRows)
private def box26277_1_gram9_left : Option (Grid 12) := box26277_1_gram9_leftRows.map Grid.ofRows
private theorem box26277_1_gram9_left_eq : splitChild? row26277Orientation.signs box26277_1_gram9_run0 0 0 0 11 (97252315202859) false = box26277_1_gram9_left := by decide +kernel

private def box26277_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram9_run0 0 0 0 11 (97252315202859) true).map Grid.toRows)
private def box26277_1_gram9_right : Option (Grid 12) := box26277_1_gram9_rightRows.map Grid.ofRows
private theorem box26277_1_gram9_right_eq : splitChild? row26277Orientation.signs box26277_1_gram9_run0 0 0 0 11 (97252315202859) true = box26277_1_gram9_right := by decide +kernel

private def box26277_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram9_left.bind (run row26277Orientation.signs 14 0xb07570b450b1b541b04150415470b140b41050b7b17571b4b541b140))).map Grid.toRows)
private def box26277_1_gram10_run0 : Option (Grid 12) := box26277_1_gram10_run0Rows.map Grid.ofRows
private theorem box26277_1_gram10_run0_eq : (box26277_1_gram9_left.bind (run row26277Orientation.signs 14 0xb07570b450b1b541b04150415470b140b41050b7b17571b4b541b140)) = box26277_1_gram10_run0 := by decide +kernel

private theorem box26277_1_gram10_run : box26277_1_gram9_left.bind (run row26277Orientation.signs 14 0xb07570b450b1b541b04150415470b140b41050b7b17571b4b541b140) = box26277_1_gram10_run0 :=
  box26277_1_gram10_run0_eq

def box26277_1_gram10 : Tree 12 := .close 14 0xb07570b450b1b541b04150415470b140b41050b7b17571b4b541b140
private theorem box26277_1_gram10_checked : box26277_1_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_1_gram10_run (by decide +kernel)

private def box26277_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram9_right.bind (run row26277Orientation.signs 9 0x86b1b5418610804384b080b3b640b340b140))).map Grid.toRows)
private def box26277_1_gram11_run0 : Option (Grid 12) := box26277_1_gram11_run0Rows.map Grid.ofRows
private theorem box26277_1_gram11_run0_eq : (box26277_1_gram9_right.bind (run row26277Orientation.signs 9 0x86b1b5418610804384b080b3b640b340b140)) = box26277_1_gram11_run0 := by decide +kernel

private theorem box26277_1_gram11_run : box26277_1_gram9_right.bind (run row26277Orientation.signs 9 0x86b1b5418610804384b080b3b640b340b140) = box26277_1_gram11_run0 :=
  box26277_1_gram11_run0_eq

private def box26277_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram11_run0 0 0 0 7 (106962717855102) false).map Grid.toRows)
private def box26277_1_gram11_left : Option (Grid 12) := box26277_1_gram11_leftRows.map Grid.ofRows
private theorem box26277_1_gram11_left_eq : splitChild? row26277Orientation.signs box26277_1_gram11_run0 0 0 0 7 (106962717855102) false = box26277_1_gram11_left := by decide +kernel

private def box26277_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram11_run0 0 0 0 7 (106962717855102) true).map Grid.toRows)
private def box26277_1_gram11_right : Option (Grid 12) := box26277_1_gram11_rightRows.map Grid.ofRows
private theorem box26277_1_gram11_right_eq : splitChild? row26277Orientation.signs box26277_1_gram11_run0 0 0 0 7 (106962717855102) true = box26277_1_gram11_right := by decide +kernel

private def box26277_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram11_left.bind (run row26277Orientation.signs 28 0xb4515431b460b130b410541053b885b750b7b3878573607287b176b1b681b541b3415341b041504187b05470b410541050b7b17573407140))).map Grid.toRows)
private def box26277_1_gram12_run0 : Option (Grid 12) := box26277_1_gram12_run0Rows.map Grid.ofRows
private theorem box26277_1_gram12_run0_eq : (box26277_1_gram11_left.bind (run row26277Orientation.signs 28 0xb4515431b460b130b410541053b885b750b7b3878573607287b176b1b681b541b3415341b041504187b05470b410541050b7b17573407140)) = box26277_1_gram12_run0 := by decide +kernel

private theorem box26277_1_gram12_run : box26277_1_gram11_left.bind (run row26277Orientation.signs 28 0xb4515431b460b130b410541053b885b750b7b3878573607287b176b1b681b541b3415341b041504187b05470b410541050b7b17573407140) = box26277_1_gram12_run0 :=
  box26277_1_gram12_run0_eq

def box26277_1_gram12 : Tree 12 := .close 28 0xb4515431b460b130b410541053b885b750b7b3878573607287b176b1b681b541b3415341b041504187b05470b410541050b7b17573407140
private theorem box26277_1_gram12_checked : box26277_1_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box26277_1_gram12_run (by decide +kernel)

private def box26277_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram11_right.bind (run row26277Orientation.signs 18 0xb08660b480648043607286b1b68184b0b640764061408430b17580736072764071407320))).map Grid.toRows)
private def box26277_1_gram13_run0 : Option (Grid 12) := box26277_1_gram13_run0Rows.map Grid.ofRows
private theorem box26277_1_gram13_run0_eq : (box26277_1_gram11_right.bind (run row26277Orientation.signs 18 0xb08660b480648043607286b1b68184b0b640764061408430b17580736072764071407320)) = box26277_1_gram13_run0 := by decide +kernel

private theorem box26277_1_gram13_run : box26277_1_gram11_right.bind (run row26277Orientation.signs 18 0xb08660b480648043607286b1b68184b0b640764061408430b17580736072764071407320) = box26277_1_gram13_run0 :=
  box26277_1_gram13_run0_eq

def box26277_1_gram13 : Tree 12 := .close 18 0xb08660b480648043607286b1b68184b0b640764061408430b17580736072764071407320
private theorem box26277_1_gram13_checked : box26277_1_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box26277_1_gram13_run (by decide +kernel)

def box26277_1_gram11 : Tree 12 := .split 9 0x86b1b5418610804384b080b3b640b340b140 0 7 (106962717855102) box26277_1_gram12 box26277_1_gram13
private theorem box26277_1_gram11_checked : box26277_1_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box26277_1_gram11_run box26277_1_gram11_left_eq box26277_1_gram11_right_eq box26277_1_gram12_checked box26277_1_gram13_checked

def box26277_1_gram9 : Tree 12 := .split 11 0xb672b273b27071407032325060725041547032707640 0 11 (97252315202859) box26277_1_gram10 box26277_1_gram11
private theorem box26277_1_gram9_checked : box26277_1_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box26277_1_gram9_run box26277_1_gram9_left_eq box26277_1_gram9_right_eq box26277_1_gram10_checked box26277_1_gram11_checked

def box26277_1_gram5 : Tree 12 := .split 2 0xb130b340 0 7 (77004252111439) box26277_1_gram6 box26277_1_gram9
private theorem box26277_1_gram5_checked : box26277_1_gram5.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box26277_1_gram5_run box26277_1_gram5_left_eq box26277_1_gram5_right_eq box26277_1_gram6_checked box26277_1_gram9_checked

private theorem box26277_1_gram14_run : box26277_1_gram4_right.bind (run row26277Orientation.signs 0 0x0) = box26277_1_gram4_right :=
  run_from_zero row26277Orientation.signs 0 box26277_1_gram4_right

private def box26277_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram4_right 0 0 0 7 (77004252111439) false).map Grid.toRows)
private def box26277_1_gram14_left : Option (Grid 12) := box26277_1_gram14_leftRows.map Grid.ofRows
private theorem box26277_1_gram14_left_eq : splitChild? row26277Orientation.signs box26277_1_gram4_right 0 0 0 7 (77004252111439) false = box26277_1_gram14_left := by decide +kernel

private def box26277_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram4_right 0 0 0 7 (77004252111439) true).map Grid.toRows)
private def box26277_1_gram14_right : Option (Grid 12) := box26277_1_gram14_rightRows.map Grid.ofRows
private theorem box26277_1_gram14_right_eq : splitChild? row26277Orientation.signs box26277_1_gram4_right 0 0 0 7 (77004252111439) true = box26277_1_gram14_right := by decide +kernel

private theorem box26277_1_gram15_run : box26277_1_gram14_left.bind (run row26277Orientation.signs 0 0x0) = box26277_1_gram14_left :=
  run_from_zero row26277Orientation.signs 0 box26277_1_gram14_left

private def box26277_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram14_left 0 0 0 11 (168768608369205) false).map Grid.toRows)
private def box26277_1_gram15_left : Option (Grid 12) := box26277_1_gram15_leftRows.map Grid.ofRows
private theorem box26277_1_gram15_left_eq : splitChild? row26277Orientation.signs box26277_1_gram14_left 0 0 0 11 (168768608369205) false = box26277_1_gram15_left := by decide +kernel

private def box26277_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram14_left 0 0 0 11 (168768608369205) true).map Grid.toRows)
private def box26277_1_gram15_right : Option (Grid 12) := box26277_1_gram15_rightRows.map Grid.ofRows
private theorem box26277_1_gram15_right_eq : splitChild? row26277Orientation.signs box26277_1_gram14_left 0 0 0 11 (168768608369205) true = box26277_1_gram15_right := by decide +kernel

private def box26277_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram15_left.bind (run row26277Orientation.signs 32 0x70b88740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b080b780b38741b34084b1b341b140b130))).map Grid.toRows)
private def box26277_1_gram16_run0 : Option (Grid 12) := box26277_1_gram16_run0Rows.map Grid.ofRows
private theorem box26277_1_gram16_run0_eq : (box26277_1_gram15_left.bind (run row26277Orientation.signs 32 0x70b88740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b080b780b38741b34084b1b341b140b130)) = box26277_1_gram16_run0 := by decide +kernel

private def box26277_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram16_run0.bind (run row26277Orientation.signs 3 0x70b887408430))).map Grid.toRows)
private def box26277_1_gram16_run32 : Option (Grid 12) := box26277_1_gram16_run32Rows.map Grid.ofRows
private theorem box26277_1_gram16_run32_eq : (box26277_1_gram16_run0.bind (run row26277Orientation.signs 3 0x70b887408430)) = box26277_1_gram16_run32 := by decide +kernel

private theorem box26277_1_gram16_run : box26277_1_gram15_left.bind (run row26277Orientation.signs 35 0x70b88740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b080b780b38741b34084b1b341b140b130) = box26277_1_gram16_run32 :=
  run_from_eq row26277Orientation.signs 32 3 0x70b88740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b080b780b38741b34084b1b341b140b130 box26277_1_gram16_run0_eq (box26277_1_gram16_run32_eq)

def box26277_1_gram16 : Tree 12 := .close 35 0x70b88740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b080b780b38741b34084b1b341b140b130
private theorem box26277_1_gram16_checked : box26277_1_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box26277_1_gram16_run (by decide +kernel)

private def box26277_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram15_right.bind (run row26277Orientation.signs 11 0x80b787b373b882b0b34080b7b341b270b140b130b320))).map Grid.toRows)
private def box26277_1_gram17_run0 : Option (Grid 12) := box26277_1_gram17_run0Rows.map Grid.ofRows
private theorem box26277_1_gram17_run0_eq : (box26277_1_gram15_right.bind (run row26277Orientation.signs 11 0x80b787b373b882b0b34080b7b341b270b140b130b320)) = box26277_1_gram17_run0 := by decide +kernel

private theorem box26277_1_gram17_run : box26277_1_gram15_right.bind (run row26277Orientation.signs 11 0x80b787b373b882b0b34080b7b341b270b140b130b320) = box26277_1_gram17_run0 :=
  box26277_1_gram17_run0_eq

private def box26277_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram17_run0 0 0 0 7 (52374753457957) false).map Grid.toRows)
private def box26277_1_gram17_left : Option (Grid 12) := box26277_1_gram17_leftRows.map Grid.ofRows
private theorem box26277_1_gram17_left_eq : splitChild? row26277Orientation.signs box26277_1_gram17_run0 0 0 0 7 (52374753457957) false = box26277_1_gram17_left := by decide +kernel

private def box26277_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram17_run0 0 0 0 7 (52374753457957) true).map Grid.toRows)
private def box26277_1_gram17_right : Option (Grid 12) := box26277_1_gram17_rightRows.map Grid.ofRows
private theorem box26277_1_gram17_right_eq : splitChild? row26277Orientation.signs box26277_1_gram17_run0 0 0 0 7 (52374753457957) true = box26277_1_gram17_right := by decide +kernel

private def box26277_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram17_left.bind (run row26277Orientation.signs 7 0x82b782b1b2702170714087307130))).map Grid.toRows)
private def box26277_1_gram18_run0 : Option (Grid 12) := box26277_1_gram18_run0Rows.map Grid.ofRows
private theorem box26277_1_gram18_run0_eq : (box26277_1_gram17_left.bind (run row26277Orientation.signs 7 0x82b782b1b2702170714087307130)) = box26277_1_gram18_run0 := by decide +kernel

private theorem box26277_1_gram18_run : box26277_1_gram17_left.bind (run row26277Orientation.signs 7 0x82b782b1b2702170714087307130) = box26277_1_gram18_run0 :=
  box26277_1_gram18_run0_eq

def box26277_1_gram18 : Tree 12 := .close 7 0x82b782b1b2702170714087307130
private theorem box26277_1_gram18_checked : box26277_1_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box26277_1_gram18_run (by decide +kernel)

private def box26277_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram17_right.bind (run row26277Orientation.signs 13 0x32b882b7873282b1217482b0427082b742535471b27032707140))).map Grid.toRows)
private def box26277_1_gram19_run0 : Option (Grid 12) := box26277_1_gram19_run0Rows.map Grid.ofRows
private theorem box26277_1_gram19_run0_eq : (box26277_1_gram17_right.bind (run row26277Orientation.signs 13 0x32b882b7873282b1217482b0427082b742535471b27032707140)) = box26277_1_gram19_run0 := by decide +kernel

private theorem box26277_1_gram19_run : box26277_1_gram17_right.bind (run row26277Orientation.signs 13 0x32b882b7873282b1217482b0427082b742535471b27032707140) = box26277_1_gram19_run0 :=
  box26277_1_gram19_run0_eq

def box26277_1_gram19 : Tree 12 := .close 13 0x32b882b7873282b1217482b0427082b742535471b27032707140
private theorem box26277_1_gram19_checked : box26277_1_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box26277_1_gram19_run (by decide +kernel)

def box26277_1_gram17 : Tree 12 := .split 11 0x80b787b373b882b0b34080b7b341b270b140b130b320 0 7 (52374753457957) box26277_1_gram18 box26277_1_gram19
private theorem box26277_1_gram17_checked : box26277_1_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box26277_1_gram17_run box26277_1_gram17_left_eq box26277_1_gram17_right_eq box26277_1_gram18_checked box26277_1_gram19_checked

def box26277_1_gram15 : Tree 12 := .split 0 0x0 0 11 (168768608369205) box26277_1_gram16 box26277_1_gram17
private theorem box26277_1_gram15_checked : box26277_1_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box26277_1_gram15_run box26277_1_gram15_left_eq box26277_1_gram15_right_eq box26277_1_gram16_checked box26277_1_gram17_checked

private def box26277_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram14_right.bind (run row26277Orientation.signs 4 0x6072703254707640))).map Grid.toRows)
private def box26277_1_gram20_run0 : Option (Grid 12) := box26277_1_gram20_run0Rows.map Grid.ofRows
private theorem box26277_1_gram20_run0_eq : (box26277_1_gram14_right.bind (run row26277Orientation.signs 4 0x6072703254707640)) = box26277_1_gram20_run0 := by decide +kernel

private theorem box26277_1_gram20_run : box26277_1_gram14_right.bind (run row26277Orientation.signs 4 0x6072703254707640) = box26277_1_gram20_run0 :=
  box26277_1_gram20_run0_eq

private def box26277_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram20_run0 0 0 0 11 (168768608369205) false).map Grid.toRows)
private def box26277_1_gram20_left : Option (Grid 12) := box26277_1_gram20_leftRows.map Grid.ofRows
private theorem box26277_1_gram20_left_eq : splitChild? row26277Orientation.signs box26277_1_gram20_run0 0 0 0 11 (168768608369205) false = box26277_1_gram20_left := by decide +kernel

private def box26277_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram20_run0 0 0 0 11 (168768608369205) true).map Grid.toRows)
private def box26277_1_gram20_right : Option (Grid 12) := box26277_1_gram20_rightRows.map Grid.ofRows
private theorem box26277_1_gram20_right_eq : splitChild? row26277Orientation.signs box26277_1_gram20_run0 0 0 0 11 (168768608369205) true = box26277_1_gram20_right := by decide +kernel

private def box26277_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram20_left.bind (run row26277Orientation.signs 16 0x703286b187b03270b6408073b67273b880b3b273b340b541b341b270b140b130))).map Grid.toRows)
private def box26277_1_gram21_run0 : Option (Grid 12) := box26277_1_gram21_run0Rows.map Grid.ofRows
private theorem box26277_1_gram21_run0_eq : (box26277_1_gram20_left.bind (run row26277Orientation.signs 16 0x703286b187b03270b6408073b67273b880b3b273b340b541b341b270b140b130)) = box26277_1_gram21_run0 := by decide +kernel

private theorem box26277_1_gram21_run : box26277_1_gram20_left.bind (run row26277Orientation.signs 16 0x703286b187b03270b6408073b67273b880b3b273b340b541b341b270b140b130) = box26277_1_gram21_run0 :=
  box26277_1_gram21_run0_eq

private def box26277_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram21_run0 0 0 0 7 (106656135349790) false).map Grid.toRows)
private def box26277_1_gram21_left : Option (Grid 12) := box26277_1_gram21_leftRows.map Grid.ofRows
private theorem box26277_1_gram21_left_eq : splitChild? row26277Orientation.signs box26277_1_gram21_run0 0 0 0 7 (106656135349790) false = box26277_1_gram21_left := by decide +kernel

private def box26277_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram21_run0 0 0 0 7 (106656135349790) true).map Grid.toRows)
private def box26277_1_gram21_right : Option (Grid 12) := box26277_1_gram21_rightRows.map Grid.ofRows
private theorem box26277_1_gram21_right_eq : splitChild? row26277Orientation.signs box26277_1_gram21_run0 0 0 0 7 (106656135349790) true = box26277_1_gram21_right := by decide +kernel

private def box26277_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram21_left.bind (run row26277Orientation.signs 32 0x73a993b7a387a7959753a76287b176b1b6817640b130a3b893b893b7b3879785a285b375b573857382538143607287b176b184b1b681826198708430b130a5b985b790b780b7b38797b5b573827380738143b53287b186b184b08430b13080b7b387814387b184b021408430b13080b7b3875273807387b1905153414270b175547142b0b270327073407140))).map Grid.toRows)
private def box26277_1_gram22_run0 : Option (Grid 12) := box26277_1_gram22_run0Rows.map Grid.ofRows
private theorem box26277_1_gram22_run0_eq : (box26277_1_gram21_left.bind (run row26277Orientation.signs 32 0x73a993b7a387a7959753a76287b176b1b6817640b130a3b893b893b7b3879785a285b375b573857382538143607287b176b184b1b681826198708430b130a5b985b790b780b7b38797b5b573827380738143b53287b186b184b08430b13080b7b387814387b184b021408430b13080b7b3875273807387b1905153414270b175547142b0b270327073407140)) = box26277_1_gram22_run0 := by decide +kernel

private def box26277_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram22_run0.bind (run row26277Orientation.signs 32 0x73a993b7a387a7959753a76287b176b1b6817640b130a3b893b893b7b3879785a285b375b573857382538143607287b176b184b1b681826198708430b130a5b985b790b780b7b38797b5b573))).map Grid.toRows)
private def box26277_1_gram22_run32 : Option (Grid 12) := box26277_1_gram22_run32Rows.map Grid.ofRows
private theorem box26277_1_gram22_run32_eq : (box26277_1_gram22_run0.bind (run row26277Orientation.signs 32 0x73a993b7a387a7959753a76287b176b1b6817640b130a3b893b893b7b3879785a285b375b573857382538143607287b176b184b1b681826198708430b130a5b985b790b780b7b38797b5b573)) = box26277_1_gram22_run32 := by decide +kernel

private def box26277_1_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram22_run32.bind (run row26277Orientation.signs 6 0x73a993b7a387a7959753a762))).map Grid.toRows)
private def box26277_1_gram22_run64 : Option (Grid 12) := box26277_1_gram22_run64Rows.map Grid.ofRows
private theorem box26277_1_gram22_run64_eq : (box26277_1_gram22_run32.bind (run row26277Orientation.signs 6 0x73a993b7a387a7959753a762)) = box26277_1_gram22_run64 := by decide +kernel

private theorem box26277_1_gram22_run : box26277_1_gram21_left.bind (run row26277Orientation.signs 70 0x73a993b7a387a7959753a76287b176b1b6817640b130a3b893b893b7b3879785a285b375b573857382538143607287b176b184b1b681826198708430b130a5b985b790b780b7b38797b5b573827380738143b53287b186b184b08430b13080b7b387814387b184b021408430b13080b7b3875273807387b1905153414270b175547142b0b270327073407140) = box26277_1_gram22_run64 :=
  run_from_eq row26277Orientation.signs 32 38 0x73a993b7a387a7959753a76287b176b1b6817640b130a3b893b893b7b3879785a285b375b573857382538143607287b176b184b1b681826198708430b130a5b985b790b780b7b38797b5b573827380738143b53287b186b184b08430b13080b7b387814387b184b021408430b13080b7b3875273807387b1905153414270b175547142b0b270327073407140 box26277_1_gram22_run0_eq (run_from_eq row26277Orientation.signs 32 6 0x73a993b7a387a7959753a76287b176b1b6817640b130a3b893b893b7b3879785a285b375b573857382538143607287b176b184b1b681826198708430b130a5b985b790b780b7b38797b5b573 box26277_1_gram22_run32_eq (box26277_1_gram22_run64_eq))

def box26277_1_gram22 : Tree 12 := .close 70 0x73a993b7a387a7959753a76287b176b1b6817640b130a3b893b893b7b3879785a285b375b573857382538143607287b176b184b1b681826198708430b130a5b985b790b780b7b38797b5b573827380738143b53287b186b184b08430b13080b7b387814387b184b021408430b13080b7b3875273807387b1905153414270b175547142b0b270327073407140
private theorem box26277_1_gram22_checked : box26277_1_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box26277_1_gram22_run (by decide +kernel)

private def box26277_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram21_right.bind (run row26277Orientation.signs 32 0x50a990b690a6a084a083846380436072a56296b176b184b1b681a0618061a160b640654063406140b130b387a486a285b175a265a16591657364a083857382735273817384638043607287b186b184b1b68182613250b640764065407340634071406140b13021306310a5b985b7b3876574827352738173217371536072703287b1b5415341504154703270764073407140))).map Grid.toRows)
private def box26277_1_gram23_run0 : Option (Grid 12) := box26277_1_gram23_run0Rows.map Grid.ofRows
private theorem box26277_1_gram23_run0_eq : (box26277_1_gram21_right.bind (run row26277Orientation.signs 32 0x50a990b690a6a084a083846380436072a56296b176b184b1b681a0618061a160b640654063406140b130b387a486a285b175a265a16591657364a083857382735273817384638043607287b186b184b1b68182613250b640764065407340634071406140b13021306310a5b985b7b3876574827352738173217371536072703287b1b5415341504154703270764073407140)) = box26277_1_gram23_run0 := by decide +kernel

private def box26277_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram23_run0.bind (run row26277Orientation.signs 32 0x50a990b690a6a084a083846380436072a56296b176b184b1b681a0618061a160b640654063406140b130b387a486a285b175a265a16591657364a083857382735273817384638043607287b186b184b1b681))).map Grid.toRows)
private def box26277_1_gram23_run32 : Option (Grid 12) := box26277_1_gram23_run32Rows.map Grid.ofRows
private theorem box26277_1_gram23_run32_eq : (box26277_1_gram23_run0.bind (run row26277Orientation.signs 32 0x50a990b690a6a084a083846380436072a56296b176b184b1b681a0618061a160b640654063406140b130b387a486a285b175a265a16591657364a083857382735273817384638043607287b186b184b1b681)) = box26277_1_gram23_run32 := by decide +kernel

private def box26277_1_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram23_run32.bind (run row26277Orientation.signs 9 0x50a990b690a6a084a083846380436072a562))).map Grid.toRows)
private def box26277_1_gram23_run64 : Option (Grid 12) := box26277_1_gram23_run64Rows.map Grid.ofRows
private theorem box26277_1_gram23_run64_eq : (box26277_1_gram23_run32.bind (run row26277Orientation.signs 9 0x50a990b690a6a084a083846380436072a562)) = box26277_1_gram23_run64 := by decide +kernel

private theorem box26277_1_gram23_run : box26277_1_gram21_right.bind (run row26277Orientation.signs 73 0x50a990b690a6a084a083846380436072a56296b176b184b1b681a0618061a160b640654063406140b130b387a486a285b175a265a16591657364a083857382735273817384638043607287b186b184b1b68182613250b640764065407340634071406140b13021306310a5b985b7b3876574827352738173217371536072703287b1b5415341504154703270764073407140) = box26277_1_gram23_run64 :=
  run_from_eq row26277Orientation.signs 32 41 0x50a990b690a6a084a083846380436072a56296b176b184b1b681a0618061a160b640654063406140b130b387a486a285b175a265a16591657364a083857382735273817384638043607287b186b184b1b68182613250b640764065407340634071406140b13021306310a5b985b7b3876574827352738173217371536072703287b1b5415341504154703270764073407140 box26277_1_gram23_run0_eq (run_from_eq row26277Orientation.signs 32 9 0x50a990b690a6a084a083846380436072a56296b176b184b1b681a0618061a160b640654063406140b130b387a486a285b175a265a16591657364a083857382735273817384638043607287b186b184b1b681 box26277_1_gram23_run32_eq (box26277_1_gram23_run64_eq))

def box26277_1_gram23 : Tree 12 := .close 73 0x50a990b690a6a084a083846380436072a56296b176b184b1b681a0618061a160b640654063406140b130b387a486a285b175a265a16591657364a083857382735273817384638043607287b186b184b1b68182613250b640764065407340634071406140b13021306310a5b985b7b3876574827352738173217371536072703287b1b5415341504154703270764073407140
private theorem box26277_1_gram23_checked : box26277_1_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_1_gram23_run (by decide +kernel)

def box26277_1_gram21 : Tree 12 := .split 16 0x703286b187b03270b6408073b67273b880b3b273b340b541b341b270b140b130 0 7 (106656135349790) box26277_1_gram22 box26277_1_gram23
private theorem box26277_1_gram21_checked : box26277_1_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box26277_1_gram21_run box26277_1_gram21_left_eq box26277_1_gram21_right_eq box26277_1_gram22_checked box26277_1_gram23_checked

private def box26277_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram20_right.bind (run row26277Orientation.signs 6 0x73b8b340b341b140b130b320))).map Grid.toRows)
private def box26277_1_gram24_run0 : Option (Grid 12) := box26277_1_gram24_run0Rows.map Grid.ofRows
private theorem box26277_1_gram24_run0_eq : (box26277_1_gram20_right.bind (run row26277Orientation.signs 6 0x73b8b340b341b140b130b320)) = box26277_1_gram24_run0 := by decide +kernel

private theorem box26277_1_gram24_run : box26277_1_gram20_right.bind (run row26277Orientation.signs 6 0x73b8b340b341b140b130b320) = box26277_1_gram24_run0 :=
  box26277_1_gram24_run0_eq

private def box26277_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram24_run0 0 0 0 7 (106516214468979) false).map Grid.toRows)
private def box26277_1_gram24_left : Option (Grid 12) := box26277_1_gram24_leftRows.map Grid.ofRows
private theorem box26277_1_gram24_left_eq : splitChild? row26277Orientation.signs box26277_1_gram24_run0 0 0 0 7 (106516214468979) false = box26277_1_gram24_left := by decide +kernel

private def box26277_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram24_run0 0 0 0 7 (106516214468979) true).map Grid.toRows)
private def box26277_1_gram24_right : Option (Grid 12) := box26277_1_gram24_rightRows.map Grid.ofRows
private theorem box26277_1_gram24_right_eq : splitChild? row26277Orientation.signs box26277_1_gram24_run0 0 0 0 7 (106516214468979) true = box26277_1_gram24_right := by decide +kernel

private def box26277_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram24_left.bind (run row26277Orientation.signs 2 0x80b77140))).map Grid.toRows)
private def box26277_1_gram25_run0 : Option (Grid 12) := box26277_1_gram25_run0Rows.map Grid.ofRows
private theorem box26277_1_gram25_run0_eq : (box26277_1_gram24_left.bind (run row26277Orientation.signs 2 0x80b77140)) = box26277_1_gram25_run0 := by decide +kernel

private theorem box26277_1_gram25_run : box26277_1_gram24_left.bind (run row26277Orientation.signs 2 0x80b77140) = box26277_1_gram25_run0 :=
  box26277_1_gram25_run0_eq

private def box26277_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram25_run0 0 0 0 11 (186647681660792) false).map Grid.toRows)
private def box26277_1_gram25_left : Option (Grid 12) := box26277_1_gram25_leftRows.map Grid.ofRows
private theorem box26277_1_gram25_left_eq : splitChild? row26277Orientation.signs box26277_1_gram25_run0 0 0 0 11 (186647681660792) false = box26277_1_gram25_left := by decide +kernel

private def box26277_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_1_gram25_run0 0 0 0 11 (186647681660792) true).map Grid.toRows)
private def box26277_1_gram25_right : Option (Grid 12) := box26277_1_gram25_rightRows.map Grid.ofRows
private theorem box26277_1_gram25_right_eq : splitChild? row26277Orientation.signs box26277_1_gram25_run0 0 0 0 11 (186647681660792) true = box26277_1_gram25_right := by decide +kernel

private def box26277_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram25_left.bind (run row26277Orientation.signs 15 0xb08787b37083b073807387b18730b13073b880b7b38787b187b0b340b140))).map Grid.toRows)
private def box26277_1_gram26_run0 : Option (Grid 12) := box26277_1_gram26_run0Rows.map Grid.ofRows
private theorem box26277_1_gram26_run0_eq : (box26277_1_gram25_left.bind (run row26277Orientation.signs 15 0xb08787b37083b073807387b18730b13073b880b7b38787b187b0b340b140)) = box26277_1_gram26_run0 := by decide +kernel

private theorem box26277_1_gram26_run : box26277_1_gram25_left.bind (run row26277Orientation.signs 15 0xb08787b37083b073807387b18730b13073b880b7b38787b187b0b340b140) = box26277_1_gram26_run0 :=
  box26277_1_gram26_run0_eq

def box26277_1_gram26 : Tree 12 := .close 15 0xb08787b37083b073807387b18730b13073b880b7b38787b187b0b340b140
private theorem box26277_1_gram26_checked : box26277_1_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box26277_1_gram26_run (by decide +kernel)

private def box26277_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram25_right.bind (run row26277Orientation.signs 9 0x30b880b7b38787b3873073b880b787b3b340))).map Grid.toRows)
private def box26277_1_gram27_run0 : Option (Grid 12) := box26277_1_gram27_run0Rows.map Grid.ofRows
private theorem box26277_1_gram27_run0_eq : (box26277_1_gram25_right.bind (run row26277Orientation.signs 9 0x30b880b7b38787b3873073b880b787b3b340)) = box26277_1_gram27_run0 := by decide +kernel

private theorem box26277_1_gram27_run : box26277_1_gram25_right.bind (run row26277Orientation.signs 9 0x30b880b7b38787b3873073b880b787b3b340) = box26277_1_gram27_run0 :=
  box26277_1_gram27_run0_eq

def box26277_1_gram27 : Tree 12 := .close 9 0x30b880b7b38787b3873073b880b787b3b340
private theorem box26277_1_gram27_checked : box26277_1_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box26277_1_gram27_run (by decide +kernel)

def box26277_1_gram25 : Tree 12 := .split 2 0x80b77140 0 11 (186647681660792) box26277_1_gram26 box26277_1_gram27
private theorem box26277_1_gram25_checked : box26277_1_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box26277_1_gram25_run box26277_1_gram25_left_eq box26277_1_gram25_right_eq box26277_1_gram26_checked box26277_1_gram27_checked

private def box26277_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram24_right.bind (run row26277Orientation.signs 32 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062b532703287b184b1b6818430b130a5b980b7b387a486a386a265527381738073b53287b186b184b1b2703250764065407140b230b130b38752738173703287b13250736452738463873282b1b6818261b640764063407140614021306072703286b13250b640764065745273b672637260727032534150415470b27032707640))).map Grid.toRows)
private def box26277_1_gram28_run0 : Option (Grid 12) := box26277_1_gram28_run0Rows.map Grid.ofRows
private theorem box26277_1_gram28_run0_eq : (box26277_1_gram24_right.bind (run row26277Orientation.signs 32 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062b532703287b184b1b6818430b130a5b980b7b387a486a386a265527381738073b53287b186b184b1b2703250764065407140b230b130b38752738173703287b13250736452738463873282b1b6818261b640764063407140614021306072703286b13250b640764065745273b672637260727032534150415470b27032707640)) = box26277_1_gram28_run0 := by decide +kernel

private def box26277_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram28_run0.bind (run row26277Orientation.signs 32 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062b532703287b184b1b6818430b130a5b980b7b387a486a386a265527381738073b53287b186b184b1b2703250764065407140b230b130b38752738173703287b1))).map Grid.toRows)
private def box26277_1_gram28_run32 : Option (Grid 12) := box26277_1_gram28_run32Rows.map Grid.ofRows
private theorem box26277_1_gram28_run32_eq : (box26277_1_gram28_run0.bind (run row26277Orientation.signs 32 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062b532703287b184b1b6818430b130a5b980b7b387a486a386a265527381738073b53287b186b184b1b2703250764065407140b230b130b38752738173703287b1)) = box26277_1_gram28_run32 := by decide +kernel

private def box26277_1_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_1_gram28_run32.bind (run row26277Orientation.signs 31 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062))).map Grid.toRows)
private def box26277_1_gram28_run64 : Option (Grid 12) := box26277_1_gram28_run64Rows.map Grid.ofRows
private theorem box26277_1_gram28_run64_eq : (box26277_1_gram28_run32.bind (run row26277Orientation.signs 31 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062)) = box26277_1_gram28_run64 := by decide +kernel

private theorem box26277_1_gram28_run : box26277_1_gram24_right.bind (run row26277Orientation.signs 95 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062b532703287b184b1b6818430b130a5b980b7b387a486a386a265527381738073b53287b186b184b1b2703250764065407140b230b130b38752738173703287b13250736452738463873282b1b6818261b640764063407140614021306072703286b13250b640764065745273b672637260727032534150415470b27032707640) = box26277_1_gram28_run64 :=
  run_from_eq row26277Orientation.signs 32 63 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062b532703287b184b1b6818430b130a5b980b7b387a486a386a265527381738073b53287b186b184b1b2703250764065407140b230b130b38752738173703287b13250736452738463873282b1b6818261b640764063407140614021306072703286b13250b640764065745273b672637260727032534150415470b27032707640 box26277_1_gram28_run0_eq (run_from_eq row26277Orientation.signs 32 31 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062b532703287b184b1b6818430b130a5b980b7b387a486a386a265527381738073b53287b186b184b1b2703250764065407140b230b130b38752738173703287b1 box26277_1_gram28_run32_eq (box26277_1_gram28_run64_eq))

def box26277_1_gram28 : Tree 12 := .close 95 0x50a990a690b4a084807387b184b1a0619451a560a460a16096508430b13080b7b387918790b690a697b596b5a1659165a0847364a083b57381738073a062b532703287b184b1b6818430b130a5b980b7b387a486a386a265527381738073b53287b186b184b1b2703250764065407140b230b130b38752738173703287b13250736452738463873282b1b6818261b640764063407140614021306072703286b13250b640764065745273b672637260727032534150415470b27032707640
private theorem box26277_1_gram28_checked : box26277_1_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box26277_1_gram28_run (by decide +kernel)

def box26277_1_gram24 : Tree 12 := .split 6 0x73b8b340b341b140b130b320 0 7 (106516214468979) box26277_1_gram25 box26277_1_gram28
private theorem box26277_1_gram24_checked : box26277_1_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box26277_1_gram24_run box26277_1_gram24_left_eq box26277_1_gram24_right_eq box26277_1_gram25_checked box26277_1_gram28_checked

def box26277_1_gram20 : Tree 12 := .split 4 0x6072703254707640 0 11 (168768608369205) box26277_1_gram21 box26277_1_gram24
private theorem box26277_1_gram20_checked : box26277_1_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box26277_1_gram20_run box26277_1_gram20_left_eq box26277_1_gram20_right_eq box26277_1_gram21_checked box26277_1_gram24_checked

def box26277_1_gram14 : Tree 12 := .split 0 0x0 0 7 (77004252111439) box26277_1_gram15 box26277_1_gram20
private theorem box26277_1_gram14_checked : box26277_1_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box26277_1_gram14_run box26277_1_gram14_left_eq box26277_1_gram14_right_eq box26277_1_gram15_checked box26277_1_gram20_checked

def box26277_1_gram4 : Tree 12 := .split 0 0x0 0 11 (133010461786032) box26277_1_gram5 box26277_1_gram14
private theorem box26277_1_gram4_checked : box26277_1_gram4.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_1_gram4_run box26277_1_gram4_left_eq box26277_1_gram4_right_eq box26277_1_gram5_checked box26277_1_gram14_checked

def box26277_1_gram0 : Tree 12 := .split 5 0x54737153853150212150 0 11 (61494168619686) box26277_1_gram1 box26277_1_gram4
private theorem box26277_1_gram0_checked : box26277_1_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_1_start = true :=
  Tree.checkToFrom_split_eq box26277_1_gram0_run box26277_1_gram0_left_eq box26277_1_gram0_right_eq box26277_1_gram1_checked box26277_1_gram4_checked

def box26277_1 : CoherenceTree 12 := .box box26277_1_gram0

theorem box26277_1_checked : box26277_1.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box26277_1_gram0)
    box26277_1_start_eq box26277_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
