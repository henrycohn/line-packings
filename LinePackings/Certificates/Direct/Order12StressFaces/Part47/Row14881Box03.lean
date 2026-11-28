module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14881_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box14881_3_start : Option (Grid 12) := box14881_3_startRows.map Grid.ofRows
private theorem box14881_3_start_eq : (some (angleStart row14881Pattern row14881Cuts (204896190859312, 205265626766245))) = box14881_3_start := by decide +kernel

private def box14881_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_start.bind (run row14881Orientation.signs 14 0xb28532102130321082b5b28521303210b09782b55183b08140812130))).map Grid.toRows)
private def box14881_3_gram0_run0 : Option (Grid 12) := box14881_3_gram0_run0Rows.map Grid.ofRows
private theorem box14881_3_gram0_run0_eq : (box14881_3_start.bind (run row14881Orientation.signs 14 0xb28532102130321082b5b28521303210b09782b55183b08140812130)) = box14881_3_gram0_run0 := by decide +kernel

private theorem box14881_3_gram0_run : box14881_3_start.bind (run row14881Orientation.signs 14 0xb28532102130321082b5b28521303210b09782b55183b08140812130) = box14881_3_gram0_run0 :=
  box14881_3_gram0_run0_eq

private def box14881_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram0_run0 0 0 1 11 (110605577625670) false).map Grid.toRows)
private def box14881_3_gram0_left : Option (Grid 12) := box14881_3_gram0_leftRows.map Grid.ofRows
private theorem box14881_3_gram0_left_eq : splitChild? row14881Orientation.signs box14881_3_gram0_run0 0 0 1 11 (110605577625670) false = box14881_3_gram0_left := by decide +kernel

private def box14881_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram0_run0 0 0 1 11 (110605577625670) true).map Grid.toRows)
private def box14881_3_gram0_right : Option (Grid 12) := box14881_3_gram0_rightRows.map Grid.ofRows
private theorem box14881_3_gram0_right_eq : splitChild? row14881Orientation.signs box14881_3_gram0_run0 0 0 1 11 (110605577625670) true = box14881_3_gram0_right := by decide +kernel

private theorem box14881_3_gram1_run : box14881_3_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_3_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_3_gram0_left

private def box14881_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram0_left 0 0 3 11 (-120872877845750) false).map Grid.toRows)
private def box14881_3_gram1_left : Option (Grid 12) := box14881_3_gram1_leftRows.map Grid.ofRows
private theorem box14881_3_gram1_left_eq : splitChild? row14881Orientation.signs box14881_3_gram0_left 0 0 3 11 (-120872877845750) false = box14881_3_gram1_left := by decide +kernel

private def box14881_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram0_left 0 0 3 11 (-120872877845750) true).map Grid.toRows)
private def box14881_3_gram1_right : Option (Grid 12) := box14881_3_gram1_rightRows.map Grid.ofRows
private theorem box14881_3_gram1_right_eq : splitChild? row14881Orientation.signs box14881_3_gram0_left 0 0 3 11 (-120872877845750) true = box14881_3_gram1_right := by decide +kernel

private def box14881_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram1_left.bind (run row14881Orientation.signs 32 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408184b082b042b0b980b250324070b950b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b25070b950b8b09787b3b0939783807350b2408184b0b390b98070b9b09787b3b09397838073408184b0b390b980b09787b3b093b390b98070b9b093))).map Grid.toRows)
private def box14881_3_gram2_run0 : Option (Grid 12) := box14881_3_gram2_run0Rows.map Grid.ofRows
private theorem box14881_3_gram2_run0_eq : (box14881_3_gram1_left.bind (run row14881Orientation.signs 32 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408184b082b042b0b980b250324070b950b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b25070b950b8b09787b3b0939783807350b2408184b0b390b98070b9b09787b3b09397838073408184b0b390b980b09787b3b093b390b98070b9b093)) = box14881_3_gram2_run0 := by decide +kernel

private def box14881_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram2_run0.bind (run row14881Orientation.signs 32 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408184b082b042b0b980b250324070b950b8b097b38782b587b3b0939783807350b2408184b043b042b0))).map Grid.toRows)
private def box14881_3_gram2_run32 : Option (Grid 12) := box14881_3_gram2_run32Rows.map Grid.ofRows
private theorem box14881_3_gram2_run32_eq : (box14881_3_gram2_run0.bind (run row14881Orientation.signs 32 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408184b082b042b0b980b250324070b950b8b097b38782b587b3b0939783807350b2408184b043b042b0)) = box14881_3_gram2_run32 := by decide +kernel

private def box14881_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram2_run32.bind (run row14881Orientation.signs 24 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8))).map Grid.toRows)
private def box14881_3_gram2_run64 : Option (Grid 12) := box14881_3_gram2_run64Rows.map Grid.ofRows
private theorem box14881_3_gram2_run64_eq : (box14881_3_gram2_run32.bind (run row14881Orientation.signs 24 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8)) = box14881_3_gram2_run64 := by decide +kernel

private theorem box14881_3_gram2_run : box14881_3_gram1_left.bind (run row14881Orientation.signs 88 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408184b082b042b0b980b250324070b950b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b25070b950b8b09787b3b0939783807350b2408184b0b390b98070b9b09787b3b09397838073408184b0b390b980b09787b3b093b390b98070b9b093) = box14881_3_gram2_run64 :=
  run_from_eq row14881Orientation.signs 32 56 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408184b082b042b0b980b250324070b950b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b25070b950b8b09787b3b0939783807350b2408184b0b390b98070b9b09787b3b09397838073408184b0b390b980b09787b3b093b390b98070b9b093 box14881_3_gram2_run0_eq (run_from_eq row14881Orientation.signs 32 24 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408184b082b042b0b980b250324070b950b8b097b38782b587b3b0939783807350b2408184b043b042b0 box14881_3_gram2_run32_eq (box14881_3_gram2_run64_eq))

def box14881_3_gram2 : Tree 12 := .close 88 0xb083b053804343b250b2b05280525032b2814081b32184b082b021b0b280b1803250324042302130432053b832b850b8b097b38782b5b28587b38193b09397839173807350b2408184b082b042b0b980b250324070b950b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b25070b950b8b09787b3b0939783807350b2408184b0b390b98070b9b09787b3b09397838073408184b0b390b980b09787b3b093b390b98070b9b093
private theorem box14881_3_gram2_checked : box14881_3_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram2_run (by decide +kernel)

private theorem box14881_3_gram3_run : box14881_3_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_3_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_3_gram1_right

private def box14881_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram1_right 0 0 3 11 (-84372452218221) false).map Grid.toRows)
private def box14881_3_gram3_left : Option (Grid 12) := box14881_3_gram3_leftRows.map Grid.ofRows
private theorem box14881_3_gram3_left_eq : splitChild? row14881Orientation.signs box14881_3_gram1_right 0 0 3 11 (-84372452218221) false = box14881_3_gram3_left := by decide +kernel

private def box14881_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram1_right 0 0 3 11 (-84372452218221) true).map Grid.toRows)
private def box14881_3_gram3_right : Option (Grid 12) := box14881_3_gram3_rightRows.map Grid.ofRows
private theorem box14881_3_gram3_right_eq : splitChild? row14881Orientation.signs box14881_3_gram1_right 0 0 3 11 (-84372452218221) true = box14881_3_gram3_right := by decide +kernel

private def box14881_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram3_left.bind (run row14881Orientation.signs 11 0x6120b05260528073507387b153b8b19787b3b093b983))).map Grid.toRows)
private def box14881_3_gram4_run0 : Option (Grid 12) := box14881_3_gram4_run0Rows.map Grid.ofRows
private theorem box14881_3_gram4_run0_eq : (box14881_3_gram3_left.bind (run row14881Orientation.signs 11 0x6120b05260528073507387b153b8b19787b3b093b983)) = box14881_3_gram4_run0 := by decide +kernel

private theorem box14881_3_gram4_run : box14881_3_gram3_left.bind (run row14881Orientation.signs 11 0x6120b05260528073507387b153b8b19787b3b093b983) = box14881_3_gram4_run0 :=
  box14881_3_gram4_run0_eq

private def box14881_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram4_run0 0 0 1 11 (80555275199875) false).map Grid.toRows)
private def box14881_3_gram4_left : Option (Grid 12) := box14881_3_gram4_leftRows.map Grid.ofRows
private theorem box14881_3_gram4_left_eq : splitChild? row14881Orientation.signs box14881_3_gram4_run0 0 0 1 11 (80555275199875) false = box14881_3_gram4_left := by decide +kernel

private def box14881_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram4_run0 0 0 1 11 (80555275199875) true).map Grid.toRows)
private def box14881_3_gram4_right : Option (Grid 12) := box14881_3_gram4_rightRows.map Grid.ofRows
private theorem box14881_3_gram4_right_eq : splitChild? row14881Orientation.signs box14881_3_gram4_run0 0 0 1 11 (80555275199875) true = box14881_3_gram4_right := by decide +kernel

private def box14881_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram4_left.bind (run row14881Orientation.signs 7 0x80b5b0858073705350b287b1b081))).map Grid.toRows)
private def box14881_3_gram5_run0 : Option (Grid 12) := box14881_3_gram5_run0Rows.map Grid.ofRows
private theorem box14881_3_gram5_run0_eq : (box14881_3_gram4_left.bind (run row14881Orientation.signs 7 0x80b5b0858073705350b287b1b081)) = box14881_3_gram5_run0 := by decide +kernel

private theorem box14881_3_gram5_run : box14881_3_gram4_left.bind (run row14881Orientation.signs 7 0x80b5b0858073705350b287b1b081) = box14881_3_gram5_run0 :=
  box14881_3_gram5_run0_eq

def box14881_3_gram5 : Tree 12 := .close 7 0x80b5b0858073705350b287b1b081
private theorem box14881_3_gram5_checked : box14881_3_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram5_run (by decide +kernel)

private def box14881_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram4_right.bind (run row14881Orientation.signs 5 0x6153408184b051b8b081))).map Grid.toRows)
private def box14881_3_gram6_run0 : Option (Grid 12) := box14881_3_gram6_run0Rows.map Grid.ofRows
private theorem box14881_3_gram6_run0_eq : (box14881_3_gram4_right.bind (run row14881Orientation.signs 5 0x6153408184b051b8b081)) = box14881_3_gram6_run0 := by decide +kernel

private theorem box14881_3_gram6_run : box14881_3_gram4_right.bind (run row14881Orientation.signs 5 0x6153408184b051b8b081) = box14881_3_gram6_run0 :=
  box14881_3_gram6_run0_eq

private def box14881_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram6_run0 0 0 3 11 (-102622665031986) false).map Grid.toRows)
private def box14881_3_gram6_left : Option (Grid 12) := box14881_3_gram6_leftRows.map Grid.ofRows
private theorem box14881_3_gram6_left_eq : splitChild? row14881Orientation.signs box14881_3_gram6_run0 0 0 3 11 (-102622665031986) false = box14881_3_gram6_left := by decide +kernel

private def box14881_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram6_run0 0 0 3 11 (-102622665031986) true).map Grid.toRows)
private def box14881_3_gram6_right : Option (Grid 12) := box14881_3_gram6_rightRows.map Grid.ofRows
private theorem box14881_3_gram6_right_eq : splitChild? row14881Orientation.signs box14881_3_gram6_run0 0 0 3 11 (-102622665031986) true = box14881_3_gram6_right := by decide +kernel

private def box14881_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram6_left.bind (run row14881Orientation.signs 32 0x9076967596a460a4a09495b3705350b26592a062965260526032a281408195b094b084b092b032b021b0b9806480b25050b882b596a4a194a18490b3819386739173b05350b2b052605240818671a04194b084b094806480b2506397b09795b397837183b083908370838673817380735073615350b24081867184b0a8b970b975b853b863b7b097928597b387b3b093b983))).map Grid.toRows)
private def box14881_3_gram7_run0 : Option (Grid 12) := box14881_3_gram7_run0Rows.map Grid.ofRows
private theorem box14881_3_gram7_run0_eq : (box14881_3_gram6_left.bind (run row14881Orientation.signs 32 0x9076967596a460a4a09495b3705350b26592a062965260526032a281408195b094b084b092b032b021b0b9806480b25050b882b596a4a194a18490b3819386739173b05350b2b052605240818671a04194b084b094806480b2506397b09795b397837183b083908370838673817380735073615350b24081867184b0a8b970b975b853b863b7b097928597b387b3b093b983)) = box14881_3_gram7_run0 := by decide +kernel

private def box14881_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram7_run0.bind (run row14881Orientation.signs 32 0x9076967596a460a4a09495b3705350b26592a062965260526032a281408195b094b084b092b032b021b0b9806480b25050b882b596a4a194a18490b3819386739173b05350b2b052605240818671a04194b0))).map Grid.toRows)
private def box14881_3_gram7_run32 : Option (Grid 12) := box14881_3_gram7_run32Rows.map Grid.ofRows
private theorem box14881_3_gram7_run32_eq : (box14881_3_gram7_run0.bind (run row14881Orientation.signs 32 0x9076967596a460a4a09495b3705350b26592a062965260526032a281408195b094b084b092b032b021b0b9806480b25050b882b596a4a194a18490b3819386739173b05350b2b052605240818671a04194b0)) = box14881_3_gram7_run32 := by decide +kernel

private def box14881_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram7_run32.bind (run row14881Orientation.signs 9 0x9076967596a460a4a09495b3705350b26592))).map Grid.toRows)
private def box14881_3_gram7_run64 : Option (Grid 12) := box14881_3_gram7_run64Rows.map Grid.ofRows
private theorem box14881_3_gram7_run64_eq : (box14881_3_gram7_run32.bind (run row14881Orientation.signs 9 0x9076967596a460a4a09495b3705350b26592)) = box14881_3_gram7_run64 := by decide +kernel

private theorem box14881_3_gram7_run : box14881_3_gram6_left.bind (run row14881Orientation.signs 73 0x9076967596a460a4a09495b3705350b26592a062965260526032a281408195b094b084b092b032b021b0b9806480b25050b882b596a4a194a18490b3819386739173b05350b2b052605240818671a04194b084b094806480b2506397b09795b397837183b083908370838673817380735073615350b24081867184b0a8b970b975b853b863b7b097928597b387b3b093b983) = box14881_3_gram7_run64 :=
  run_from_eq row14881Orientation.signs 32 41 0x9076967596a460a4a09495b3705350b26592a062965260526032a281408195b094b084b092b032b021b0b9806480b25050b882b596a4a194a18490b3819386739173b05350b2b052605240818671a04194b084b094806480b2506397b09795b397837183b083908370838673817380735073615350b24081867184b0a8b970b975b853b863b7b097928597b387b3b093b983 box14881_3_gram7_run0_eq (run_from_eq row14881Orientation.signs 32 9 0x9076967596a460a4a09495b3705350b26592a062965260526032a281408195b094b084b092b032b021b0b9806480b25050b882b596a4a194a18490b3819386739173b05350b2b052605240818671a04194b0 box14881_3_gram7_run32_eq (box14881_3_gram7_run64_eq))

def box14881_3_gram7 : Tree 12 := .close 73 0x9076967596a460a4a09495b3705350b26592a062965260526032a281408195b094b084b092b032b021b0b9806480b25050b882b596a4a194a18490b3819386739173b05350b2b052605240818671a04194b084b094806480b2506397b09795b397837183b083908370838673817380735073615350b24081867184b0a8b970b975b853b863b7b097928597b387b3b093b983
private theorem box14881_3_gram7_checked : box14881_3_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram7_run (by decide +kernel)

private def box14881_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram6_right.bind (run row14881Orientation.signs 32 0x42a994a6a2769675a7b496a492b37253ba926532b281a2814281923192b042b032b06480213032b821b8639782b5b2536592865292b082b032b0a19492b3b25374b1748194b084b09480b2503210b0526052b0814081867184b02150819351939173507350b2b052b081408195b375b397838073507384b0a8b953b8928587b395b3b983))).map Grid.toRows)
private def box14881_3_gram8_run0 : Option (Grid 12) := box14881_3_gram8_run0Rows.map Grid.ofRows
private theorem box14881_3_gram8_run0_eq : (box14881_3_gram6_right.bind (run row14881Orientation.signs 32 0x42a994a6a2769675a7b496a492b37253ba926532b281a2814281923192b042b032b06480213032b821b8639782b5b2536592865292b082b032b0a19492b3b25374b1748194b084b09480b2503210b0526052b0814081867184b02150819351939173507350b2b052b081408195b375b397838073507384b0a8b953b8928587b395b3b983)) = box14881_3_gram8_run0 := by decide +kernel

private def box14881_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram8_run0.bind (run row14881Orientation.signs 32 0x42a994a6a2769675a7b496a492b37253ba926532b281a2814281923192b042b032b06480213032b821b8639782b5b2536592865292b082b032b0a19492b3b25374b17481))).map Grid.toRows)
private def box14881_3_gram8_run32 : Option (Grid 12) := box14881_3_gram8_run32Rows.map Grid.ofRows
private theorem box14881_3_gram8_run32_eq : (box14881_3_gram8_run0.bind (run row14881Orientation.signs 32 0x42a994a6a2769675a7b496a492b37253ba926532b281a2814281923192b042b032b06480213032b821b8639782b5b2536592865292b082b032b0a19492b3b25374b17481)) = box14881_3_gram8_run32 := by decide +kernel

private def box14881_3_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram8_run32.bind (run row14881Orientation.signs 2 0x42a994a6))).map Grid.toRows)
private def box14881_3_gram8_run64 : Option (Grid 12) := box14881_3_gram8_run64Rows.map Grid.ofRows
private theorem box14881_3_gram8_run64_eq : (box14881_3_gram8_run32.bind (run row14881Orientation.signs 2 0x42a994a6)) = box14881_3_gram8_run64 := by decide +kernel

private theorem box14881_3_gram8_run : box14881_3_gram6_right.bind (run row14881Orientation.signs 66 0x42a994a6a2769675a7b496a492b37253ba926532b281a2814281923192b042b032b06480213032b821b8639782b5b2536592865292b082b032b0a19492b3b25374b1748194b084b09480b2503210b0526052b0814081867184b02150819351939173507350b2b052b081408195b375b397838073507384b0a8b953b8928587b395b3b983) = box14881_3_gram8_run64 :=
  run_from_eq row14881Orientation.signs 32 34 0x42a994a6a2769675a7b496a492b37253ba926532b281a2814281923192b042b032b06480213032b821b8639782b5b2536592865292b082b032b0a19492b3b25374b1748194b084b09480b2503210b0526052b0814081867184b02150819351939173507350b2b052b081408195b375b397838073507384b0a8b953b8928587b395b3b983 box14881_3_gram8_run0_eq (run_from_eq row14881Orientation.signs 32 2 0x42a994a6a2769675a7b496a492b37253ba926532b281a2814281923192b042b032b06480213032b821b8639782b5b2536592865292b082b032b0a19492b3b25374b17481 box14881_3_gram8_run32_eq (box14881_3_gram8_run64_eq))

def box14881_3_gram8 : Tree 12 := .close 66 0x42a994a6a2769675a7b496a492b37253ba926532b281a2814281923192b042b032b06480213032b821b8639782b5b2536592865292b082b032b0a19492b3b25374b1748194b084b09480b2503210b0526052b0814081867184b02150819351939173507350b2b052b081408195b375b397838073507384b0a8b953b8928587b395b3b983
private theorem box14881_3_gram8_checked : box14881_3_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box14881_3_gram8_run (by decide +kernel)

def box14881_3_gram6 : Tree 12 := .split 5 0x6153408184b051b8b081 3 11 (-102622665031986) box14881_3_gram7 box14881_3_gram8
private theorem box14881_3_gram6_checked : box14881_3_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_3_gram6_run box14881_3_gram6_left_eq box14881_3_gram6_right_eq box14881_3_gram7_checked box14881_3_gram8_checked

def box14881_3_gram4 : Tree 12 := .split 11 0x6120b05260528073507387b153b8b19787b3b093b983 1 11 (80555275199875) box14881_3_gram5 box14881_3_gram6
private theorem box14881_3_gram4_checked : box14881_3_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_3_gram4_run box14881_3_gram4_left_eq box14881_3_gram4_right_eq box14881_3_gram5_checked box14881_3_gram6_checked

private def box14881_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram3_right.bind (run row14881Orientation.signs 14 0xb031b09790b3b193b983b081b397b0979783807387b187b3b193b973))).map Grid.toRows)
private def box14881_3_gram9_run0 : Option (Grid 12) := box14881_3_gram9_run0Rows.map Grid.ofRows
private theorem box14881_3_gram9_run0_eq : (box14881_3_gram3_right.bind (run row14881Orientation.signs 14 0xb031b09790b3b193b983b081b397b0979783807387b187b3b193b973)) = box14881_3_gram9_run0 := by decide +kernel

private theorem box14881_3_gram9_run : box14881_3_gram3_right.bind (run row14881Orientation.signs 14 0xb031b09790b3b193b983b081b397b0979783807387b187b3b193b973) = box14881_3_gram9_run0 :=
  box14881_3_gram9_run0_eq

def box14881_3_gram9 : Tree 12 := .close 14 0xb031b09790b3b193b983b081b397b0979783807387b187b3b193b973
private theorem box14881_3_gram9_checked : box14881_3_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_3_gram9_run (by decide +kernel)

def box14881_3_gram3 : Tree 12 := .split 0 0x0 3 11 (-84372452218221) box14881_3_gram4 box14881_3_gram9
private theorem box14881_3_gram3_checked : box14881_3_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_3_gram3_run box14881_3_gram3_left_eq box14881_3_gram3_right_eq box14881_3_gram4_checked box14881_3_gram9_checked

def box14881_3_gram1 : Tree 12 := .split 0 0x0 3 11 (-120872877845750) box14881_3_gram2 box14881_3_gram3
private theorem box14881_3_gram1_checked : box14881_3_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_3_gram1_run box14881_3_gram1_left_eq box14881_3_gram1_right_eq box14881_3_gram2_checked box14881_3_gram3_checked

private theorem box14881_3_gram10_run : box14881_3_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_3_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_3_gram0_right

private def box14881_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram0_right 0 0 3 11 (-102163064365849) false).map Grid.toRows)
private def box14881_3_gram10_left : Option (Grid 12) := box14881_3_gram10_leftRows.map Grid.ofRows
private theorem box14881_3_gram10_left_eq : splitChild? row14881Orientation.signs box14881_3_gram0_right 0 0 3 11 (-102163064365849) false = box14881_3_gram10_left := by decide +kernel

private def box14881_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram0_right 0 0 3 11 (-102163064365849) true).map Grid.toRows)
private def box14881_3_gram10_right : Option (Grid 12) := box14881_3_gram10_rightRows.map Grid.ofRows
private theorem box14881_3_gram10_right_eq : splitChild? row14881Orientation.signs box14881_3_gram0_right 0 0 3 11 (-102163064365849) true = box14881_3_gram10_right := by decide +kernel

private def box14881_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram10_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_3_gram11_run0 : Option (Grid 12) := box14881_3_gram11_run0Rows.map Grid.ofRows
private theorem box14881_3_gram11_run0_eq : (box14881_3_gram10_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_3_gram11_run0 := by decide +kernel

private theorem box14881_3_gram11_run : box14881_3_gram10_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_3_gram11_run0 :=
  box14881_3_gram11_run0_eq

def box14881_3_gram11 : Tree 12 := .close 1 0xb031
private theorem box14881_3_gram11_checked : box14881_3_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram11_run (by decide +kernel)

private theorem box14881_3_gram12_run : box14881_3_gram10_right.bind (run row14881Orientation.signs 0 0x0) = box14881_3_gram10_right :=
  run_from_zero row14881Orientation.signs 0 box14881_3_gram10_right

private def box14881_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram10_right 0 0 1 11 (145414384656926) false).map Grid.toRows)
private def box14881_3_gram12_left : Option (Grid 12) := box14881_3_gram12_leftRows.map Grid.ofRows
private theorem box14881_3_gram12_left_eq : splitChild? row14881Orientation.signs box14881_3_gram10_right 0 0 1 11 (145414384656926) false = box14881_3_gram12_left := by decide +kernel

private def box14881_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram10_right 0 0 1 11 (145414384656926) true).map Grid.toRows)
private def box14881_3_gram12_right : Option (Grid 12) := box14881_3_gram12_rightRows.map Grid.ofRows
private theorem box14881_3_gram12_right_eq : splitChild? row14881Orientation.signs box14881_3_gram10_right 0 0 1 11 (145414384656926) true = box14881_3_gram12_right := by decide +kernel

private theorem box14881_3_gram13_run : box14881_3_gram12_left.bind (run row14881Orientation.signs 0 0x0) = box14881_3_gram12_left :=
  run_from_zero row14881Orientation.signs 0 box14881_3_gram12_left

private def box14881_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram12_left 0 0 3 11 (-75279083528755) false).map Grid.toRows)
private def box14881_3_gram13_left : Option (Grid 12) := box14881_3_gram13_leftRows.map Grid.ofRows
private theorem box14881_3_gram13_left_eq : splitChild? row14881Orientation.signs box14881_3_gram12_left 0 0 3 11 (-75279083528755) false = box14881_3_gram13_left := by decide +kernel

private def box14881_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram12_left 0 0 3 11 (-75279083528755) true).map Grid.toRows)
private def box14881_3_gram13_right : Option (Grid 12) := box14881_3_gram13_rightRows.map Grid.ofRows
private theorem box14881_3_gram13_right_eq : splitChild? row14881Orientation.signs box14881_3_gram12_left 0 0 3 11 (-75279083528755) true = box14881_3_gram13_right := by decide +kernel

private def box14881_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram13_left.bind (run row14881Orientation.signs 2 0xb093b983))).map Grid.toRows)
private def box14881_3_gram14_run0 : Option (Grid 12) := box14881_3_gram14_run0Rows.map Grid.ofRows
private theorem box14881_3_gram14_run0_eq : (box14881_3_gram13_left.bind (run row14881Orientation.signs 2 0xb093b983)) = box14881_3_gram14_run0 := by decide +kernel

private theorem box14881_3_gram14_run : box14881_3_gram13_left.bind (run row14881Orientation.signs 2 0xb093b983) = box14881_3_gram14_run0 :=
  box14881_3_gram14_run0_eq

private def box14881_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram14_run0 0 0 1 11 (128009981141298) false).map Grid.toRows)
private def box14881_3_gram14_left : Option (Grid 12) := box14881_3_gram14_leftRows.map Grid.ofRows
private theorem box14881_3_gram14_left_eq : splitChild? row14881Orientation.signs box14881_3_gram14_run0 0 0 1 11 (128009981141298) false = box14881_3_gram14_left := by decide +kernel

private def box14881_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram14_run0 0 0 1 11 (128009981141298) true).map Grid.toRows)
private def box14881_3_gram14_right : Option (Grid 12) := box14881_3_gram14_rightRows.map Grid.ofRows
private theorem box14881_3_gram14_right_eq : splitChild? row14881Orientation.signs box14881_3_gram14_run0 0 0 1 11 (128009981141298) true = box14881_3_gram14_right := by decide +kernel

private def box14881_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram14_left.bind (run row14881Orientation.signs 1 0xb081))).map Grid.toRows)
private def box14881_3_gram15_run0 : Option (Grid 12) := box14881_3_gram15_run0Rows.map Grid.ofRows
private theorem box14881_3_gram15_run0_eq : (box14881_3_gram14_left.bind (run row14881Orientation.signs 1 0xb081)) = box14881_3_gram15_run0 := by decide +kernel

private theorem box14881_3_gram15_run : box14881_3_gram14_left.bind (run row14881Orientation.signs 1 0xb081) = box14881_3_gram15_run0 :=
  box14881_3_gram15_run0_eq

private def box14881_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram15_run0 0 0 3 11 (-88721073947302) false).map Grid.toRows)
private def box14881_3_gram15_left : Option (Grid 12) := box14881_3_gram15_leftRows.map Grid.ofRows
private theorem box14881_3_gram15_left_eq : splitChild? row14881Orientation.signs box14881_3_gram15_run0 0 0 3 11 (-88721073947302) false = box14881_3_gram15_left := by decide +kernel

private def box14881_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram15_run0 0 0 3 11 (-88721073947302) true).map Grid.toRows)
private def box14881_3_gram15_right : Option (Grid 12) := box14881_3_gram15_rightRows.map Grid.ofRows
private theorem box14881_3_gram15_right_eq : splitChild? row14881Orientation.signs box14881_3_gram15_run0 0 0 3 11 (-88721073947302) true = box14881_3_gram15_right := by decide +kernel

private def box14881_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram15_left.bind (run row14881Orientation.signs 32 0x42a994a6a276a795967596a47253a543a59265929652a28194b0a3b092b032b0a59064804280218082b5b29596a4a194a09454b140818671a04194b084b092b042b0948064806120a194a0b390b38193519391736153b0526052408194b084b0948095b375b354b351b39783b08380735073a8b975b853b886b7928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_3_gram16_run0 : Option (Grid 12) := box14881_3_gram16_run0Rows.map Grid.ofRows
private theorem box14881_3_gram16_run0_eq : (box14881_3_gram15_left.bind (run row14881Orientation.signs 32 0x42a994a6a276a795967596a47253a543a59265929652a28194b0a3b092b032b0a59064804280218082b5b29596a4a194a09454b140818671a04194b084b092b042b0948064806120a194a0b390b38193519391736153b0526052408194b084b0948095b375b354b351b39783b08380735073a8b975b853b886b7928587b395b392b3b093b983b07343b1)) = box14881_3_gram16_run0 := by decide +kernel

private def box14881_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram16_run0.bind (run row14881Orientation.signs 32 0x42a994a6a276a795967596a47253a543a59265929652a28194b0a3b092b032b0a59064804280218082b5b29596a4a194a09454b140818671a04194b084b092b042b0948064806120a194))).map Grid.toRows)
private def box14881_3_gram16_run32 : Option (Grid 12) := box14881_3_gram16_run32Rows.map Grid.ofRows
private theorem box14881_3_gram16_run32_eq : (box14881_3_gram16_run0.bind (run row14881Orientation.signs 32 0x42a994a6a276a795967596a47253a543a59265929652a28194b0a3b092b032b0a59064804280218082b5b29596a4a194a09454b140818671a04194b084b092b042b0948064806120a194)) = box14881_3_gram16_run32 := by decide +kernel

private def box14881_3_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram16_run32.bind (run row14881Orientation.signs 5 0x42a994a6a276a7959675))).map Grid.toRows)
private def box14881_3_gram16_run64 : Option (Grid 12) := box14881_3_gram16_run64Rows.map Grid.ofRows
private theorem box14881_3_gram16_run64_eq : (box14881_3_gram16_run32.bind (run row14881Orientation.signs 5 0x42a994a6a276a7959675)) = box14881_3_gram16_run64 := by decide +kernel

private theorem box14881_3_gram16_run : box14881_3_gram15_left.bind (run row14881Orientation.signs 69 0x42a994a6a276a795967596a47253a543a59265929652a28194b0a3b092b032b0a59064804280218082b5b29596a4a194a09454b140818671a04194b084b092b042b0948064806120a194a0b390b38193519391736153b0526052408194b084b0948095b375b354b351b39783b08380735073a8b975b853b886b7928587b395b392b3b093b983b07343b1) = box14881_3_gram16_run64 :=
  run_from_eq row14881Orientation.signs 32 37 0x42a994a6a276a795967596a47253a543a59265929652a28194b0a3b092b032b0a59064804280218082b5b29596a4a194a09454b140818671a04194b084b092b042b0948064806120a194a0b390b38193519391736153b0526052408194b084b0948095b375b354b351b39783b08380735073a8b975b853b886b7928587b395b392b3b093b983b07343b1 box14881_3_gram16_run0_eq (run_from_eq row14881Orientation.signs 32 5 0x42a994a6a276a795967596a47253a543a59265929652a28194b0a3b092b032b0a59064804280218082b5b29596a4a194a09454b140818671a04194b084b092b042b0948064806120a194 box14881_3_gram16_run32_eq (box14881_3_gram16_run64_eq))

def box14881_3_gram16 : Tree 12 := .close 69 0x42a994a6a276a795967596a47253a543a59265929652a28194b0a3b092b032b0a59064804280218082b5b29596a4a194a09454b140818671a04194b084b092b042b0948064806120a194a0b390b38193519391736153b0526052408194b084b0948095b375b354b351b39783b08380735073a8b975b853b886b7928587b395b392b3b093b983b07343b1
private theorem box14881_3_gram16_checked : box14881_3_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram16_run (by decide +kernel)

private def box14881_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram15_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b653653232b0648086b76375b692659263979675b253659294b092b032b09480b2536052b08132b0b09795b375b3978380735073b25353b896b7928597b387b395b392b3b983))).map Grid.toRows)
private def box14881_3_gram17_run0 : Option (Grid 12) := box14881_3_gram17_run0Rows.map Grid.ofRows
private theorem box14881_3_gram17_run0_eq : (box14881_3_gram15_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b653653232b0648086b76375b692659263979675b253659294b092b032b09480b2536052b08132b0b09795b375b3978380735073b25353b896b7928597b387b395b392b3b983)) = box14881_3_gram17_run0 := by decide +kernel

private def box14881_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram17_run0.bind (run row14881Orientation.signs 8 0x64a996b794a6967596a4b653653232b0))).map Grid.toRows)
private def box14881_3_gram17_run32 : Option (Grid 12) := box14881_3_gram17_run32Rows.map Grid.ofRows
private theorem box14881_3_gram17_run32_eq : (box14881_3_gram17_run0.bind (run row14881Orientation.signs 8 0x64a996b794a6967596a4b653653232b0)) = box14881_3_gram17_run32 := by decide +kernel

private theorem box14881_3_gram17_run : box14881_3_gram15_right.bind (run row14881Orientation.signs 40 0x64a996b794a6967596a4b653653232b0648086b76375b692659263979675b253659294b092b032b09480b2536052b08132b0b09795b375b3978380735073b25353b896b7928597b387b395b392b3b983) = box14881_3_gram17_run32 :=
  run_from_eq row14881Orientation.signs 32 8 0x64a996b794a6967596a4b653653232b0648086b76375b692659263979675b253659294b092b032b09480b2536052b08132b0b09795b375b3978380735073b25353b896b7928597b387b395b392b3b983 box14881_3_gram17_run0_eq (box14881_3_gram17_run32_eq)

def box14881_3_gram17 : Tree 12 := .close 40 0x64a996b794a6967596a4b653653232b0648086b76375b692659263979675b253659294b092b032b09480b2536052b08132b0b09795b375b3978380735073b25353b896b7928597b387b395b392b3b983
private theorem box14881_3_gram17_checked : box14881_3_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box14881_3_gram17_run (by decide +kernel)

def box14881_3_gram15 : Tree 12 := .split 1 0xb081 3 11 (-88721073947302) box14881_3_gram16 box14881_3_gram17
private theorem box14881_3_gram15_checked : box14881_3_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box14881_3_gram15_run box14881_3_gram15_left_eq box14881_3_gram15_right_eq box14881_3_gram16_checked box14881_3_gram17_checked

private def box14881_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram14_right.bind (run row14881Orientation.signs 2 0xb041b031))).map Grid.toRows)
private def box14881_3_gram18_run0 : Option (Grid 12) := box14881_3_gram18_run0Rows.map Grid.ofRows
private theorem box14881_3_gram18_run0_eq : (box14881_3_gram14_right.bind (run row14881Orientation.signs 2 0xb041b031)) = box14881_3_gram18_run0 := by decide +kernel

private theorem box14881_3_gram18_run : box14881_3_gram14_right.bind (run row14881Orientation.signs 2 0xb041b031) = box14881_3_gram18_run0 :=
  box14881_3_gram18_run0_eq

private def box14881_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram18_run0 0 0 3 11 (-88721073947302) false).map Grid.toRows)
private def box14881_3_gram18_left : Option (Grid 12) := box14881_3_gram18_leftRows.map Grid.ofRows
private theorem box14881_3_gram18_left_eq : splitChild? row14881Orientation.signs box14881_3_gram18_run0 0 0 3 11 (-88721073947302) false = box14881_3_gram18_left := by decide +kernel

private def box14881_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram18_run0 0 0 3 11 (-88721073947302) true).map Grid.toRows)
private def box14881_3_gram18_right : Option (Grid 12) := box14881_3_gram18_rightRows.map Grid.ofRows
private theorem box14881_3_gram18_right_eq : splitChild? row14881Orientation.signs box14881_3_gram18_run0 0 0 3 11 (-88721073947302) true = box14881_3_gram18_right := by decide +kernel

private def box14881_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram18_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_3_gram19_run0 : Option (Grid 12) := box14881_3_gram19_run0Rows.map Grid.ofRows
private theorem box14881_3_gram19_run0_eq : (box14881_3_gram18_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_3_gram19_run0 := by decide +kernel

private theorem box14881_3_gram19_run : box14881_3_gram18_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_3_gram19_run0 :=
  box14881_3_gram19_run0_eq

def box14881_3_gram19 : Tree 12 := .close 1 0xb031
private theorem box14881_3_gram19_checked : box14881_3_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram19_run (by decide +kernel)

private def box14881_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram18_right.bind (run row14881Orientation.signs 31 0x94a6967596a46453653232b064a932b882b5967563756592965294b092b0b25332b096b7639795b375b354b39783b25353b8928587b395b392b3b98343b1))).map Grid.toRows)
private def box14881_3_gram20_run0 : Option (Grid 12) := box14881_3_gram20_run0Rows.map Grid.ofRows
private theorem box14881_3_gram20_run0_eq : (box14881_3_gram18_right.bind (run row14881Orientation.signs 31 0x94a6967596a46453653232b064a932b882b5967563756592965294b092b0b25332b096b7639795b375b354b39783b25353b8928587b395b392b3b98343b1)) = box14881_3_gram20_run0 := by decide +kernel

private theorem box14881_3_gram20_run : box14881_3_gram18_right.bind (run row14881Orientation.signs 31 0x94a6967596a46453653232b064a932b882b5967563756592965294b092b0b25332b096b7639795b375b354b39783b25353b8928587b395b392b3b98343b1) = box14881_3_gram20_run0 :=
  box14881_3_gram20_run0_eq

def box14881_3_gram20 : Tree 12 := .close 31 0x94a6967596a46453653232b064a932b882b5967563756592965294b092b0b25332b096b7639795b375b354b39783b25353b8928587b395b392b3b98343b1
private theorem box14881_3_gram20_checked : box14881_3_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box14881_3_gram20_run (by decide +kernel)

def box14881_3_gram18 : Tree 12 := .split 2 0xb041b031 3 11 (-88721073947302) box14881_3_gram19 box14881_3_gram20
private theorem box14881_3_gram18_checked : box14881_3_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_3_gram18_run box14881_3_gram18_left_eq box14881_3_gram18_right_eq box14881_3_gram19_checked box14881_3_gram20_checked

def box14881_3_gram14 : Tree 12 := .split 2 0xb093b983 1 11 (128009981141298) box14881_3_gram15 box14881_3_gram18
private theorem box14881_3_gram14_checked : box14881_3_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box14881_3_gram14_run box14881_3_gram14_left_eq box14881_3_gram14_right_eq box14881_3_gram15_checked box14881_3_gram18_checked

private def box14881_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram13_right.bind (run row14881Orientation.signs 8 0x53b8b397978387b3b397928597b395b3))).map Grid.toRows)
private def box14881_3_gram21_run0 : Option (Grid 12) := box14881_3_gram21_run0Rows.map Grid.ofRows
private theorem box14881_3_gram21_run0_eq : (box14881_3_gram13_right.bind (run row14881Orientation.signs 8 0x53b8b397978387b3b397928597b395b3)) = box14881_3_gram21_run0 := by decide +kernel

private theorem box14881_3_gram21_run : box14881_3_gram13_right.bind (run row14881Orientation.signs 8 0x53b8b397978387b3b397928597b395b3) = box14881_3_gram21_run0 :=
  box14881_3_gram21_run0_eq

private def box14881_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram21_run0 0 0 1 11 (128009981141298) false).map Grid.toRows)
private def box14881_3_gram21_left : Option (Grid 12) := box14881_3_gram21_leftRows.map Grid.ofRows
private theorem box14881_3_gram21_left_eq : splitChild? row14881Orientation.signs box14881_3_gram21_run0 0 0 1 11 (128009981141298) false = box14881_3_gram21_left := by decide +kernel

private def box14881_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram21_run0 0 0 1 11 (128009981141298) true).map Grid.toRows)
private def box14881_3_gram21_right : Option (Grid 12) := box14881_3_gram21_rightRows.map Grid.ofRows
private theorem box14881_3_gram21_right_eq : splitChild? row14881Orientation.signs box14881_3_gram21_run0 0 0 1 11 (128009981141298) true = box14881_3_gram21_right := by decide +kernel

private theorem box14881_3_gram22_run : box14881_3_gram21_left.bind (run row14881Orientation.signs 0 0x0) = box14881_3_gram21_left :=
  run_from_zero row14881Orientation.signs 0 box14881_3_gram21_left

private def box14881_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram21_left 0 0 3 11 (-64294900656820) false).map Grid.toRows)
private def box14881_3_gram22_left : Option (Grid 12) := box14881_3_gram22_leftRows.map Grid.ofRows
private theorem box14881_3_gram22_left_eq : splitChild? row14881Orientation.signs box14881_3_gram21_left 0 0 3 11 (-64294900656820) false = box14881_3_gram22_left := by decide +kernel

private def box14881_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram21_left 0 0 3 11 (-64294900656820) true).map Grid.toRows)
private def box14881_3_gram22_right : Option (Grid 12) := box14881_3_gram22_rightRows.map Grid.ofRows
private theorem box14881_3_gram22_right_eq : splitChild? row14881Orientation.signs box14881_3_gram21_left 0 0 3 11 (-64294900656820) true = box14881_3_gram22_right := by decide +kernel

private def box14881_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram22_left.bind (run row14881Orientation.signs 32 0x86b760846592b6716480618086b76084b6716480618086b76084b671618086b76084b671618086b76084b671618086b76084b69292b0648086b7b253b69292b032b0b253615232b0218082b5b253659232b0b2955193b052605292b0b09795b35073b25353b896b787b375b392b3b093b983))).map Grid.toRows)
private def box14881_3_gram23_run0 : Option (Grid 12) := box14881_3_gram23_run0Rows.map Grid.ofRows
private theorem box14881_3_gram23_run0_eq : (box14881_3_gram22_left.bind (run row14881Orientation.signs 32 0x86b760846592b6716480618086b76084b6716480618086b76084b671618086b76084b671618086b76084b671618086b76084b69292b0648086b7b253b69292b032b0b253615232b0218082b5b253659232b0b2955193b052605292b0b09795b35073b25353b896b787b375b392b3b093b983)) = box14881_3_gram23_run0 := by decide +kernel

private def box14881_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram23_run0.bind (run row14881Orientation.signs 25 0x86b760846592b6716480618086b76084b6716480618086b76084b671618086b76084b671618086b76084b671618086b76084))).map Grid.toRows)
private def box14881_3_gram23_run32 : Option (Grid 12) := box14881_3_gram23_run32Rows.map Grid.ofRows
private theorem box14881_3_gram23_run32_eq : (box14881_3_gram23_run0.bind (run row14881Orientation.signs 25 0x86b760846592b6716480618086b76084b6716480618086b76084b671618086b76084b671618086b76084b671618086b76084)) = box14881_3_gram23_run32 := by decide +kernel

private theorem box14881_3_gram23_run : box14881_3_gram22_left.bind (run row14881Orientation.signs 57 0x86b760846592b6716480618086b76084b6716480618086b76084b671618086b76084b671618086b76084b671618086b76084b69292b0648086b7b253b69292b032b0b253615232b0218082b5b253659232b0b2955193b052605292b0b09795b35073b25353b896b787b375b392b3b093b983) = box14881_3_gram23_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x86b760846592b6716480618086b76084b6716480618086b76084b671618086b76084b671618086b76084b671618086b76084b69292b0648086b7b253b69292b032b0b253615232b0218082b5b253659232b0b2955193b052605292b0b09795b35073b25353b896b787b375b392b3b093b983 box14881_3_gram23_run0_eq (box14881_3_gram23_run32_eq)

private def box14881_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram23_run32 0 0 1 11 (119307779383484) false).map Grid.toRows)
private def box14881_3_gram23_left : Option (Grid 12) := box14881_3_gram23_leftRows.map Grid.ofRows
private theorem box14881_3_gram23_left_eq : splitChild? row14881Orientation.signs box14881_3_gram23_run32 0 0 1 11 (119307779383484) false = box14881_3_gram23_left := by decide +kernel

private def box14881_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram23_run32 0 0 1 11 (119307779383484) true).map Grid.toRows)
private def box14881_3_gram23_right : Option (Grid 12) := box14881_3_gram23_rightRows.map Grid.ofRows
private theorem box14881_3_gram23_right_eq : splitChild? row14881Orientation.signs box14881_3_gram23_run32 0 0 1 11 (119307779383484) true = box14881_3_gram23_right := by decide +kernel

private def box14881_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram23_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_3_gram24_run0 : Option (Grid 12) := box14881_3_gram24_run0Rows.map Grid.ofRows
private theorem box14881_3_gram24_run0_eq : (box14881_3_gram23_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_3_gram24_run0 := by decide +kernel

private theorem box14881_3_gram24_run : box14881_3_gram23_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_3_gram24_run0 :=
  box14881_3_gram24_run0_eq

def box14881_3_gram24 : Tree 12 := .close 2 0xb081b031
private theorem box14881_3_gram24_checked : box14881_3_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram24_run (by decide +kernel)

private def box14881_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram23_right.bind (run row14881Orientation.signs 25 0x94a6967596a4653232b0648064a986b79675637596a46084b2536532b67194b032b06480618086b763b76084b081b6716180))).map Grid.toRows)
private def box14881_3_gram25_run0 : Option (Grid 12) := box14881_3_gram25_run0Rows.map Grid.ofRows
private theorem box14881_3_gram25_run0_eq : (box14881_3_gram23_right.bind (run row14881Orientation.signs 25 0x94a6967596a4653232b0648064a986b79675637596a46084b2536532b67194b032b06480618086b763b76084b081b6716180)) = box14881_3_gram25_run0 := by decide +kernel

private theorem box14881_3_gram25_run : box14881_3_gram23_right.bind (run row14881Orientation.signs 25 0x94a6967596a4653232b0648064a986b79675637596a46084b2536532b67194b032b06480618086b763b76084b081b6716180) = box14881_3_gram25_run0 :=
  box14881_3_gram25_run0_eq

def box14881_3_gram25 : Tree 12 := .close 25 0x94a6967596a4653232b0648064a986b79675637596a46084b2536532b67194b032b06480618086b763b76084b081b6716180
private theorem box14881_3_gram25_checked : box14881_3_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box14881_3_gram25_run (by decide +kernel)

def box14881_3_gram23 : Tree 12 := .split 57 0x86b760846592b6716480618086b76084b6716480618086b76084b671618086b76084b671618086b76084b671618086b76084b69292b0648086b7b253b69292b032b0b253615232b0218082b5b253659232b0b2955193b052605292b0b09795b35073b25353b896b787b375b392b3b093b983 1 11 (119307779383484) box14881_3_gram24 box14881_3_gram25
private theorem box14881_3_gram23_checked : box14881_3_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box14881_3_gram23_run box14881_3_gram23_left_eq box14881_3_gram23_right_eq box14881_3_gram24_checked box14881_3_gram25_checked

private def box14881_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973))).map Grid.toRows)
private def box14881_3_gram26_run0 : Option (Grid 12) := box14881_3_gram26_run0Rows.map Grid.ofRows
private theorem box14881_3_gram26_run0_eq : (box14881_3_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973)) = box14881_3_gram26_run0 := by decide +kernel

private theorem box14881_3_gram26_run : box14881_3_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973) = box14881_3_gram26_run0 :=
  box14881_3_gram26_run0_eq

def box14881_3_gram26 : Tree 12 := .close 5 0xb931b38787b391b3b973
private theorem box14881_3_gram26_checked : box14881_3_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box14881_3_gram26_run (by decide +kernel)

def box14881_3_gram22 : Tree 12 := .split 0 0x0 3 11 (-64294900656820) box14881_3_gram23 box14881_3_gram26
private theorem box14881_3_gram22_checked : box14881_3_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box14881_3_gram22_run box14881_3_gram22_left_eq box14881_3_gram22_right_eq box14881_3_gram23_checked box14881_3_gram26_checked

private def box14881_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram21_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_3_gram27_run0 : Option (Grid 12) := box14881_3_gram27_run0Rows.map Grid.ofRows
private theorem box14881_3_gram27_run0_eq : (box14881_3_gram21_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_3_gram27_run0 := by decide +kernel

private theorem box14881_3_gram27_run : box14881_3_gram21_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_3_gram27_run0 :=
  box14881_3_gram27_run0_eq

private def box14881_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram27_run0 0 0 3 11 (-64294900656820) false).map Grid.toRows)
private def box14881_3_gram27_left : Option (Grid 12) := box14881_3_gram27_leftRows.map Grid.ofRows
private theorem box14881_3_gram27_left_eq : splitChild? row14881Orientation.signs box14881_3_gram27_run0 0 0 3 11 (-64294900656820) false = box14881_3_gram27_left := by decide +kernel

private def box14881_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram27_run0 0 0 3 11 (-64294900656820) true).map Grid.toRows)
private def box14881_3_gram27_right : Option (Grid 12) := box14881_3_gram27_rightRows.map Grid.ofRows
private theorem box14881_3_gram27_right_eq : splitChild? row14881Orientation.signs box14881_3_gram27_run0 0 0 3 11 (-64294900656820) true = box14881_3_gram27_right := by decide +kernel

private def box14881_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram27_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a460846532b6716480618086b763b7b671618086b76592b671618086b7b692b253615292b032b0218082b5b2536592605292b032b095b375b351b35073b25394b053b896b787b392b3b093b983))).map Grid.toRows)
private def box14881_3_gram28_run0 : Option (Grid 12) := box14881_3_gram28_run0Rows.map Grid.ofRows
private theorem box14881_3_gram28_run0_eq : (box14881_3_gram27_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a460846532b6716480618086b763b7b671618086b76592b671618086b7b692b253615292b032b0218082b5b2536592605292b032b095b375b351b35073b25394b053b896b787b392b3b093b983)) = box14881_3_gram28_run0 := by decide +kernel

private def box14881_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram28_run0.bind (run row14881Orientation.signs 20 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a460846532b6716480618086b7))).map Grid.toRows)
private def box14881_3_gram28_run32 : Option (Grid 12) := box14881_3_gram28_run32Rows.map Grid.ofRows
private theorem box14881_3_gram28_run32_eq : (box14881_3_gram28_run0.bind (run row14881Orientation.signs 20 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a460846532b6716480618086b7)) = box14881_3_gram28_run32 := by decide +kernel

private theorem box14881_3_gram28_run : box14881_3_gram27_left.bind (run row14881Orientation.signs 52 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a460846532b6716480618086b763b7b671618086b76592b671618086b7b692b253615292b032b0218082b5b2536592605292b032b095b375b351b35073b25394b053b896b787b392b3b093b983) = box14881_3_gram28_run32 :=
  run_from_eq row14881Orientation.signs 32 20 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a460846532b6716480618086b763b7b671618086b76592b671618086b7b692b253615292b032b0218082b5b2536592605292b032b095b375b351b35073b25394b053b896b787b392b3b093b983 box14881_3_gram28_run0_eq (box14881_3_gram28_run32_eq)

def box14881_3_gram28 : Tree 12 := .close 52 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a460846532b6716480618086b763b7b671618086b76592b671618086b7b692b253615292b032b0218082b5b2536592605292b032b095b375b351b35073b25394b053b896b787b392b3b093b983
private theorem box14881_3_gram28_checked : box14881_3_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram28_run (by decide +kernel)

private def box14881_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram27_right.bind (run row14881Orientation.signs 32 0x94a6967596a4653294b032b0648064a996b786b7b097b6759675637565926052b67194b092b06180612075b896b786b7b697608487b395b392b397835073b253605232b0509886b753b7b6976397b097b38797b387b395b3b973b253))).map Grid.toRows)
private def box14881_3_gram29_run0 : Option (Grid 12) := box14881_3_gram29_run0Rows.map Grid.ofRows
private theorem box14881_3_gram29_run0_eq : (box14881_3_gram27_right.bind (run row14881Orientation.signs 32 0x94a6967596a4653294b032b0648064a996b786b7b097b6759675637565926052b67194b092b06180612075b896b786b7b697608487b395b392b397835073b253605232b0509886b753b7b6976397b097b38797b387b395b3b973b253)) = box14881_3_gram29_run0 := by decide +kernel

private def box14881_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram29_run0.bind (run row14881Orientation.signs 14 0x94a6967596a4653294b032b0648064a996b786b7b097b67596756375))).map Grid.toRows)
private def box14881_3_gram29_run32 : Option (Grid 12) := box14881_3_gram29_run32Rows.map Grid.ofRows
private theorem box14881_3_gram29_run32_eq : (box14881_3_gram29_run0.bind (run row14881Orientation.signs 14 0x94a6967596a4653294b032b0648064a996b786b7b097b67596756375)) = box14881_3_gram29_run32 := by decide +kernel

private theorem box14881_3_gram29_run : box14881_3_gram27_right.bind (run row14881Orientation.signs 46 0x94a6967596a4653294b032b0648064a996b786b7b097b6759675637565926052b67194b092b06180612075b896b786b7b697608487b395b392b397835073b253605232b0509886b753b7b6976397b097b38797b387b395b3b973b253) = box14881_3_gram29_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x94a6967596a4653294b032b0648064a996b786b7b097b6759675637565926052b67194b092b06180612075b896b786b7b697608487b395b392b397835073b253605232b0509886b753b7b6976397b097b38797b387b395b3b973b253 box14881_3_gram29_run0_eq (box14881_3_gram29_run32_eq)

def box14881_3_gram29 : Tree 12 := .close 46 0x94a6967596a4653294b032b0648064a996b786b7b097b6759675637565926052b67194b092b06180612075b896b786b7b697608487b395b392b397835073b253605232b0509886b753b7b6976397b097b38797b387b395b3b973b253
private theorem box14881_3_gram29_checked : box14881_3_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box14881_3_gram29_run (by decide +kernel)

def box14881_3_gram27 : Tree 12 := .split 1 0xb041 3 11 (-64294900656820) box14881_3_gram28 box14881_3_gram29
private theorem box14881_3_gram27_checked : box14881_3_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box14881_3_gram27_run box14881_3_gram27_left_eq box14881_3_gram27_right_eq box14881_3_gram28_checked box14881_3_gram29_checked

def box14881_3_gram21 : Tree 12 := .split 8 0x53b8b397978387b3b397928597b395b3 1 11 (128009981141298) box14881_3_gram22 box14881_3_gram27
private theorem box14881_3_gram21_checked : box14881_3_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box14881_3_gram21_run box14881_3_gram21_left_eq box14881_3_gram21_right_eq box14881_3_gram22_checked box14881_3_gram27_checked

def box14881_3_gram13 : Tree 12 := .split 0 0x0 3 11 (-75279083528755) box14881_3_gram14 box14881_3_gram21
private theorem box14881_3_gram13_checked : box14881_3_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box14881_3_gram13_run box14881_3_gram13_left_eq box14881_3_gram13_right_eq box14881_3_gram14_checked box14881_3_gram21_checked

private def box14881_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram12_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_3_gram30_run0 : Option (Grid 12) := box14881_3_gram30_run0Rows.map Grid.ofRows
private theorem box14881_3_gram30_run0_eq : (box14881_3_gram12_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_3_gram30_run0 := by decide +kernel

private theorem box14881_3_gram30_run : box14881_3_gram12_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_3_gram30_run0 :=
  box14881_3_gram30_run0_eq

private def box14881_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram30_run0 0 0 3 11 (-77033489985078) false).map Grid.toRows)
private def box14881_3_gram30_left : Option (Grid 12) := box14881_3_gram30_leftRows.map Grid.ofRows
private theorem box14881_3_gram30_left_eq : splitChild? row14881Orientation.signs box14881_3_gram30_run0 0 0 3 11 (-77033489985078) false = box14881_3_gram30_left := by decide +kernel

private def box14881_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram30_run0 0 0 3 11 (-77033489985078) true).map Grid.toRows)
private def box14881_3_gram30_right : Option (Grid 12) := box14881_3_gram30_rightRows.map Grid.ofRows
private theorem box14881_3_gram30_right_eq : splitChild? row14881Orientation.signs box14881_3_gram30_run0 0 0 3 11 (-77033489985078) true = box14881_3_gram30_right := by decide +kernel

private def box14881_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram30_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_3_gram31_run0 : Option (Grid 12) := box14881_3_gram31_run0Rows.map Grid.ofRows
private theorem box14881_3_gram31_run0_eq : (box14881_3_gram30_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_3_gram31_run0 := by decide +kernel

private theorem box14881_3_gram31_run : box14881_3_gram30_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_3_gram31_run0 :=
  box14881_3_gram31_run0_eq

def box14881_3_gram31 : Tree 12 := .close 1 0xb031
private theorem box14881_3_gram31_checked : box14881_3_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram31_run (by decide +kernel)

private def box14881_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram30_right.bind (run row14881Orientation.signs 9 0x92b053b8b397978387b392b3b397928595b3))).map Grid.toRows)
private def box14881_3_gram32_run0 : Option (Grid 12) := box14881_3_gram32_run0Rows.map Grid.ofRows
private theorem box14881_3_gram32_run0_eq : (box14881_3_gram30_right.bind (run row14881Orientation.signs 9 0x92b053b8b397978387b392b3b397928595b3)) = box14881_3_gram32_run0 := by decide +kernel

private theorem box14881_3_gram32_run : box14881_3_gram30_right.bind (run row14881Orientation.signs 9 0x92b053b8b397978387b392b3b397928595b3) = box14881_3_gram32_run0 :=
  box14881_3_gram32_run0_eq

private def box14881_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram32_run0 0 0 3 11 (-64918523211042) false).map Grid.toRows)
private def box14881_3_gram32_left : Option (Grid 12) := box14881_3_gram32_leftRows.map Grid.ofRows
private theorem box14881_3_gram32_left_eq : splitChild? row14881Orientation.signs box14881_3_gram32_run0 0 0 3 11 (-64918523211042) false = box14881_3_gram32_left := by decide +kernel

private def box14881_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_3_gram32_run0 0 0 3 11 (-64918523211042) true).map Grid.toRows)
private def box14881_3_gram32_right : Option (Grid 12) := box14881_3_gram32_rightRows.map Grid.ofRows
private theorem box14881_3_gram32_right_eq : splitChild? row14881Orientation.signs box14881_3_gram32_run0 0 0 3 11 (-64918523211042) true = box14881_3_gram32_right := by decide +kernel

private def box14881_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram32_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_3_gram33_run0 : Option (Grid 12) := box14881_3_gram33_run0Rows.map Grid.ofRows
private theorem box14881_3_gram33_run0_eq : (box14881_3_gram32_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_3_gram33_run0 := by decide +kernel

private theorem box14881_3_gram33_run : box14881_3_gram32_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_3_gram33_run0 :=
  box14881_3_gram33_run0_eq

def box14881_3_gram33 : Tree 12 := .close 1 0xb031
private theorem box14881_3_gram33_checked : box14881_3_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box14881_3_gram33_run (by decide +kernel)

private def box14881_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram32_right.bind (run row14881Orientation.signs 32 0x542040a994b742a6a276a79590a4a57495b374b354b3978395735073a7537253a592a062605243b17481a281408194b092b042b032b094806480218075b8a598a398b39782b5a1b4608487b395b392b381b370b3b1939783918380735073b253658260524081a041b03132b06480a8b9509886b753b7b697b397b097b29597b387b395b392b381b370b3b193b973))).map Grid.toRows)
private def box14881_3_gram34_run0 : Option (Grid 12) := box14881_3_gram34_run0Rows.map Grid.ofRows
private theorem box14881_3_gram34_run0_eq : (box14881_3_gram32_right.bind (run row14881Orientation.signs 32 0x542040a994b742a6a276a79590a4a57495b374b354b3978395735073a7537253a592a062605243b17481a281408194b092b042b032b094806480218075b8a598a398b39782b5a1b4608487b395b392b381b370b3b1939783918380735073b253658260524081a041b03132b06480a8b9509886b753b7b697b397b097b29597b387b395b392b381b370b3b193b973)) = box14881_3_gram34_run0 := by decide +kernel

private def box14881_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram34_run0.bind (run row14881Orientation.signs 32 0x542040a994b742a6a276a79590a4a57495b374b354b3978395735073a7537253a592a062605243b17481a281408194b092b042b032b094806480218075b8a598a398b39782b5a1b4608487b395b3))).map Grid.toRows)
private def box14881_3_gram34_run32 : Option (Grid 12) := box14881_3_gram34_run32Rows.map Grid.ofRows
private theorem box14881_3_gram34_run32_eq : (box14881_3_gram34_run0.bind (run row14881Orientation.signs 32 0x542040a994b742a6a276a79590a4a57495b374b354b3978395735073a7537253a592a062605243b17481a281408194b092b042b032b094806480218075b8a598a398b39782b5a1b4608487b395b3)) = box14881_3_gram34_run32 := by decide +kernel

private def box14881_3_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_3_gram34_run32.bind (run row14881Orientation.signs 7 0x542040a994b742a6a276a79590a4))).map Grid.toRows)
private def box14881_3_gram34_run64 : Option (Grid 12) := box14881_3_gram34_run64Rows.map Grid.ofRows
private theorem box14881_3_gram34_run64_eq : (box14881_3_gram34_run32.bind (run row14881Orientation.signs 7 0x542040a994b742a6a276a79590a4)) = box14881_3_gram34_run64 := by decide +kernel

private theorem box14881_3_gram34_run : box14881_3_gram32_right.bind (run row14881Orientation.signs 71 0x542040a994b742a6a276a79590a4a57495b374b354b3978395735073a7537253a592a062605243b17481a281408194b092b042b032b094806480218075b8a598a398b39782b5a1b4608487b395b392b381b370b3b1939783918380735073b253658260524081a041b03132b06480a8b9509886b753b7b697b397b097b29597b387b395b392b381b370b3b193b973) = box14881_3_gram34_run64 :=
  run_from_eq row14881Orientation.signs 32 39 0x542040a994b742a6a276a79590a4a57495b374b354b3978395735073a7537253a592a062605243b17481a281408194b092b042b032b094806480218075b8a598a398b39782b5a1b4608487b395b392b381b370b3b1939783918380735073b253658260524081a041b03132b06480a8b9509886b753b7b697b397b097b29597b387b395b392b381b370b3b193b973 box14881_3_gram34_run0_eq (run_from_eq row14881Orientation.signs 32 7 0x542040a994b742a6a276a79590a4a57495b374b354b3978395735073a7537253a592a062605243b17481a281408194b092b042b032b094806480218075b8a598a398b39782b5a1b4608487b395b3 box14881_3_gram34_run32_eq (box14881_3_gram34_run64_eq))

def box14881_3_gram34 : Tree 12 := .close 71 0x542040a994b742a6a276a79590a4a57495b374b354b3978395735073a7537253a592a062605243b17481a281408194b092b042b032b094806480218075b8a598a398b39782b5a1b4608487b395b392b381b370b3b1939783918380735073b253658260524081a041b03132b06480a8b9509886b753b7b697b397b097b29597b387b395b392b381b370b3b193b973
private theorem box14881_3_gram34_checked : box14881_3_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box14881_3_gram34_run (by decide +kernel)

def box14881_3_gram32 : Tree 12 := .split 9 0x92b053b8b397978387b392b3b397928595b3 3 11 (-64918523211042) box14881_3_gram33 box14881_3_gram34
private theorem box14881_3_gram32_checked : box14881_3_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box14881_3_gram32_run box14881_3_gram32_left_eq box14881_3_gram32_right_eq box14881_3_gram33_checked box14881_3_gram34_checked

def box14881_3_gram30 : Tree 12 := .split 1 0xb041 3 11 (-77033489985078) box14881_3_gram31 box14881_3_gram32
private theorem box14881_3_gram30_checked : box14881_3_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_3_gram30_run box14881_3_gram30_left_eq box14881_3_gram30_right_eq box14881_3_gram31_checked box14881_3_gram32_checked

def box14881_3_gram12 : Tree 12 := .split 0 0x0 1 11 (145414384656926) box14881_3_gram13 box14881_3_gram30
private theorem box14881_3_gram12_checked : box14881_3_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box14881_3_gram12_run box14881_3_gram12_left_eq box14881_3_gram12_right_eq box14881_3_gram13_checked box14881_3_gram30_checked

def box14881_3_gram10 : Tree 12 := .split 0 0x0 3 11 (-102163064365849) box14881_3_gram11 box14881_3_gram12
private theorem box14881_3_gram10_checked : box14881_3_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_3_gram10_run box14881_3_gram10_left_eq box14881_3_gram10_right_eq box14881_3_gram11_checked box14881_3_gram12_checked

def box14881_3_gram0 : Tree 12 := .split 14 0xb28532102130321082b5b28521303210b09782b55183b08140812130 1 11 (110605577625670) box14881_3_gram1 box14881_3_gram10
private theorem box14881_3_gram0_checked : box14881_3_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_3_start = true :=
  Tree.checkToFrom_split_eq box14881_3_gram0_run box14881_3_gram0_left_eq box14881_3_gram0_right_eq box14881_3_gram1_checked box14881_3_gram10_checked

def box14881_3 : CoherenceTree 12 := .box box14881_3_gram0

theorem box14881_3_checked : box14881_3.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box14881_3_gram0)
    box14881_3_start_eq box14881_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
