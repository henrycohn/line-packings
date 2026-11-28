module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_14_gram64_run : box14881_14_gram63_left.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram63_left :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram63_left

private def box14881_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram63_left 0 0 1 11 (107905325203359) false).map Grid.toRows)
private def box14881_14_gram64_left : Option (Grid 12) := box14881_14_gram64_leftRows.map Grid.ofRows
private theorem box14881_14_gram64_left_eq : splitChild? row14881Orientation.signs box14881_14_gram63_left 0 0 1 11 (107905325203359) false = box14881_14_gram64_left := by decide +kernel

private def box14881_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram63_left 0 0 1 11 (107905325203359) true).map Grid.toRows)
private def box14881_14_gram64_right : Option (Grid 12) := box14881_14_gram64_rightRows.map Grid.ofRows
private theorem box14881_14_gram64_right_eq : splitChild? row14881Orientation.signs box14881_14_gram63_left 0 0 1 11 (107905325203359) true = box14881_14_gram64_right := by decide +kernel

private def box14881_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram64_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_14_gram65_run0 : Option (Grid 12) := box14881_14_gram65_run0Rows.map Grid.ofRows
private theorem box14881_14_gram65_run0_eq : (box14881_14_gram64_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_14_gram65_run0 := by decide +kernel

private theorem box14881_14_gram65_run : box14881_14_gram64_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_14_gram65_run0 :=
  box14881_14_gram65_run0_eq

def box14881_14_gram65 : Tree 12 := .close 2 0xb081b031
private theorem box14881_14_gram65_checked : box14881_14_gram65.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram65_run (by decide +kernel)

private theorem box14881_14_gram66_run : box14881_14_gram64_right.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram64_right :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram64_right

private def box14881_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram64_right 0 0 3 11 (-72769371740371) false).map Grid.toRows)
private def box14881_14_gram66_left : Option (Grid 12) := box14881_14_gram66_leftRows.map Grid.ofRows
private theorem box14881_14_gram66_left_eq : splitChild? row14881Orientation.signs box14881_14_gram64_right 0 0 3 11 (-72769371740371) false = box14881_14_gram66_left := by decide +kernel

private def box14881_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram64_right 0 0 3 11 (-72769371740371) true).map Grid.toRows)
private def box14881_14_gram66_right : Option (Grid 12) := box14881_14_gram66_rightRows.map Grid.ofRows
private theorem box14881_14_gram66_right_eq : splitChild? row14881Orientation.signs box14881_14_gram64_right 0 0 3 11 (-72769371740371) true = box14881_14_gram66_right := by decide +kernel

private def box14881_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram66_left.bind (run row14881Orientation.signs 4 0x519353b895b3b983))).map Grid.toRows)
private def box14881_14_gram67_run0 : Option (Grid 12) := box14881_14_gram67_run0Rows.map Grid.ofRows
private theorem box14881_14_gram67_run0_eq : (box14881_14_gram66_left.bind (run row14881Orientation.signs 4 0x519353b895b3b983)) = box14881_14_gram67_run0 := by decide +kernel

private theorem box14881_14_gram67_run : box14881_14_gram66_left.bind (run row14881Orientation.signs 4 0x519353b895b3b983) = box14881_14_gram67_run0 :=
  box14881_14_gram67_run0_eq

private def box14881_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram67_run0 0 0 1 11 (111459681235674) false).map Grid.toRows)
private def box14881_14_gram67_left : Option (Grid 12) := box14881_14_gram67_leftRows.map Grid.ofRows
private theorem box14881_14_gram67_left_eq : splitChild? row14881Orientation.signs box14881_14_gram67_run0 0 0 1 11 (111459681235674) false = box14881_14_gram67_left := by decide +kernel

private def box14881_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram67_run0 0 0 1 11 (111459681235674) true).map Grid.toRows)
private def box14881_14_gram67_right : Option (Grid 12) := box14881_14_gram67_rightRows.map Grid.ofRows
private theorem box14881_14_gram67_right_eq : splitChild? row14881Orientation.signs box14881_14_gram67_run0 0 0 1 11 (111459681235674) true = box14881_14_gram67_right := by decide +kernel

private def box14881_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram67_left.bind (run row14881Orientation.signs 4 0x30b1b031b097b081))).map Grid.toRows)
private def box14881_14_gram68_run0 : Option (Grid 12) := box14881_14_gram68_run0Rows.map Grid.ofRows
private theorem box14881_14_gram68_run0_eq : (box14881_14_gram67_left.bind (run row14881Orientation.signs 4 0x30b1b031b097b081)) = box14881_14_gram68_run0 := by decide +kernel

private theorem box14881_14_gram68_run : box14881_14_gram67_left.bind (run row14881Orientation.signs 4 0x30b1b031b097b081) = box14881_14_gram68_run0 :=
  box14881_14_gram68_run0_eq

def box14881_14_gram68 : Tree 12 := .close 4 0x30b1b031b097b081
private theorem box14881_14_gram68_checked : box14881_14_gram68.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram68_run (by decide +kernel)

private def box14881_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram67_right.bind (run row14881Orientation.signs 3 0x74b154b143b1))).map Grid.toRows)
private def box14881_14_gram69_run0 : Option (Grid 12) := box14881_14_gram69_run0Rows.map Grid.ofRows
private theorem box14881_14_gram69_run0_eq : (box14881_14_gram67_right.bind (run row14881Orientation.signs 3 0x74b154b143b1)) = box14881_14_gram69_run0 := by decide +kernel

private theorem box14881_14_gram69_run : box14881_14_gram67_right.bind (run row14881Orientation.signs 3 0x74b154b143b1) = box14881_14_gram69_run0 :=
  box14881_14_gram69_run0_eq

private def box14881_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram69_run0 0 0 3 11 (-75631151428081) false).map Grid.toRows)
private def box14881_14_gram69_left : Option (Grid 12) := box14881_14_gram69_leftRows.map Grid.ofRows
private theorem box14881_14_gram69_left_eq : splitChild? row14881Orientation.signs box14881_14_gram69_run0 0 0 3 11 (-75631151428081) false = box14881_14_gram69_left := by decide +kernel

private def box14881_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram69_run0 0 0 3 11 (-75631151428081) true).map Grid.toRows)
private def box14881_14_gram69_right : Option (Grid 12) := box14881_14_gram69_rightRows.map Grid.ofRows
private theorem box14881_14_gram69_right_eq : splitChild? row14881Orientation.signs box14881_14_gram69_run0 0 0 3 11 (-75631151428081) true = box14881_14_gram69_right := by decide +kernel

private def box14881_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram69_left.bind (run row14881Orientation.signs 32 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b7b6756375b653b2536532637565326375653232b06375b253659292b032b0b25342b032b096b7b29592b06397b295b67595b375b354b397837453658294b1b08192b075b853b886b7b697b295928587b395b354b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_14_gram70_run0 : Option (Grid 12) := box14881_14_gram70_run0Rows.map Grid.ofRows
private theorem box14881_14_gram70_run0_eq : (box14881_14_gram69_left.bind (run row14881Orientation.signs 32 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b7b6756375b653b2536532637565326375653232b06375b253659292b032b0b25342b032b096b7b29592b06397b295b67595b375b354b397837453658294b1b08192b075b853b886b7b697b295928587b395b354b392b3b093b983b07343b1)) = box14881_14_gram70_run0 := by decide +kernel

private def box14881_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram70_run0.bind (run row14881Orientation.signs 32 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b7b6756375b653b2536532637565326375653232b06375b253659292b032b0))).map Grid.toRows)
private def box14881_14_gram70_run32 : Option (Grid 12) := box14881_14_gram70_run32Rows.map Grid.ofRows
private theorem box14881_14_gram70_run32_eq : (box14881_14_gram70_run0.bind (run row14881Orientation.signs 32 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b7b6756375b653b2536532637565326375653232b06375b253659292b032b0)) = box14881_14_gram70_run32 := by decide +kernel

private def box14881_14_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram70_run32.bind (run row14881Orientation.signs 32 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b0))).map Grid.toRows)
private def box14881_14_gram70_run64 : Option (Grid 12) := box14881_14_gram70_run64Rows.map Grid.ofRows
private theorem box14881_14_gram70_run64_eq : (box14881_14_gram70_run32.bind (run row14881Orientation.signs 32 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b0)) = box14881_14_gram70_run64 := by decide +kernel

private def box14881_14_gram70_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram70_run64.bind (run row14881Orientation.signs 1 0x42b9))).map Grid.toRows)
private def box14881_14_gram70_run96 : Option (Grid 12) := box14881_14_gram70_run96Rows.map Grid.ofRows
private theorem box14881_14_gram70_run96_eq : (box14881_14_gram70_run64.bind (run row14881Orientation.signs 1 0x42b9)) = box14881_14_gram70_run96 := by decide +kernel

private theorem box14881_14_gram70_run : box14881_14_gram69_left.bind (run row14881Orientation.signs 97 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b7b6756375b653b2536532637565326375653232b06375b253659292b032b0b25342b032b096b7b29592b06397b295b67595b375b354b397837453658294b1b08192b075b853b886b7b697b295928587b395b354b392b3b093b983b07343b1) = box14881_14_gram70_run96 :=
  run_from_eq row14881Orientation.signs 32 65 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b7b6756375b653b2536532637565326375653232b06375b253659292b032b0b25342b032b096b7b29592b06397b295b67595b375b354b397837453658294b1b08192b075b853b886b7b697b295928587b395b354b392b3b093b983b07343b1 box14881_14_gram70_run0_eq (run_from_eq row14881Orientation.signs 32 33 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b7b6756375b653b2536532637565326375653232b06375b253659292b032b0 box14881_14_gram70_run32_eq (run_from_eq row14881Orientation.signs 32 1 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b0 box14881_14_gram70_run64_eq (box14881_14_gram70_run96_eq)))

def box14881_14_gram70 : Tree 12 := .close 97 0x42b994a696a492b36453b25394b2653242b192b02130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b7b6756375b653b2536532637565326375653232b06375b253659292b032b0b25342b032b096b7b29592b06397b295b67595b375b354b397837453658294b1b08192b075b853b886b7b697b295928587b395b354b392b3b093b983b07343b1
private theorem box14881_14_gram70_checked : box14881_14_gram70.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram70_run (by decide +kernel)

private def box14881_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram69_right.bind (run row14881Orientation.signs 32 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b2536532213064a996b7b6756375b653653232b0618086b763b7b67563756173b653b2536532603232b063b7b6756375b253653232b063b7b6756375b253659292b042b032b096b7b295b6756592605292b06397b29595b354b39783507394b17481b08192b075b853b896b753b7b2959285b67597b387b395b375b392b3b983b083b973b073))).map Grid.toRows)
private def box14881_14_gram71_run0 : Option (Grid 12) := box14881_14_gram71_run0Rows.map Grid.ofRows
private theorem box14881_14_gram71_run0_eq : (box14881_14_gram69_right.bind (run row14881Orientation.signs 32 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b2536532213064a996b7b6756375b653653232b0618086b763b7b67563756173b653b2536532603232b063b7b6756375b253653232b063b7b6756375b253659292b042b032b096b7b295b6756592605292b06397b29595b354b39783507394b17481b08192b075b853b896b753b7b2959285b67597b387b395b375b392b3b983b083b973b073)) = box14881_14_gram71_run0 := by decide +kernel

private def box14881_14_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram71_run0.bind (run row14881Orientation.signs 32 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b2536532213064a996b7b6756375b653653232b0618086b763b7b67563756173b653b2536532603232b063b7b6756375b253653232b063b7b6756375b253659292b042b032b0))).map Grid.toRows)
private def box14881_14_gram71_run32 : Option (Grid 12) := box14881_14_gram71_run32Rows.map Grid.ofRows
private theorem box14881_14_gram71_run32_eq : (box14881_14_gram71_run0.bind (run row14881Orientation.signs 32 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b2536532213064a996b7b6756375b653653232b0618086b763b7b67563756173b653b2536532603232b063b7b6756375b253653232b063b7b6756375b253659292b042b032b0)) = box14881_14_gram71_run32 := by decide +kernel

private def box14881_14_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram71_run32.bind (run row14881Orientation.signs 32 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b25365322130))).map Grid.toRows)
private def box14881_14_gram71_run64 : Option (Grid 12) := box14881_14_gram71_run64Rows.map Grid.ofRows
private theorem box14881_14_gram71_run64_eq : (box14881_14_gram71_run32.bind (run row14881Orientation.signs 32 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b25365322130)) = box14881_14_gram71_run64 := by decide +kernel

private theorem box14881_14_gram71_run : box14881_14_gram69_right.bind (run row14881Orientation.signs 96 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b2536532213064a996b7b6756375b653653232b0618086b763b7b67563756173b653b2536532603232b063b7b6756375b253653232b063b7b6756375b253659292b042b032b096b7b295b6756592605292b06397b29595b354b39783507394b17481b08192b075b853b896b753b7b2959285b67597b387b395b375b392b3b983b083b973b073) = box14881_14_gram71_run64 :=
  run_from_eq row14881Orientation.signs 32 64 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b2536532213064a996b7b6756375b653653232b0618086b763b7b67563756173b653b2536532603232b063b7b6756375b253653232b063b7b6756375b253659292b042b032b096b7b295b6756592605292b06397b29595b354b39783507394b17481b08192b075b853b896b753b7b2959285b67597b387b395b375b392b3b983b083b973b073 box14881_14_gram71_run0_eq (run_from_eq row14881Orientation.signs 32 32 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b2536532213064a996b7b6756375b653653232b0618086b763b7b67563756173b653b2536532603232b063b7b6756375b253653232b063b7b6756375b253659292b042b032b0 box14881_14_gram71_run32_eq (box14881_14_gram71_run64_eq))

def box14881_14_gram71 : Tree 12 := .close 96 0x5164615454b351b35193657354635163436263426532643242b132b161802130321064a996b786b794a6427621767295b675637561b460846453b2536532213064a996b7b6756375b653653232b0618086b763b7b67563756173b653b2536532603232b063b7b6756375b253653232b063b7b6756375b253659292b042b032b096b7b295b6756592605292b06397b29595b354b39783507394b17481b08192b075b853b896b753b7b2959285b67597b387b395b375b392b3b983b083b973b073
private theorem box14881_14_gram71_checked : box14881_14_gram71.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram71_run (by decide +kernel)

def box14881_14_gram69 : Tree 12 := .split 3 0x74b154b143b1 3 11 (-75631151428081) box14881_14_gram70 box14881_14_gram71
private theorem box14881_14_gram69_checked : box14881_14_gram69.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram69_run box14881_14_gram69_left_eq box14881_14_gram69_right_eq box14881_14_gram70_checked box14881_14_gram71_checked

def box14881_14_gram67 : Tree 12 := .split 4 0x519353b895b3b983 1 11 (111459681235674) box14881_14_gram68 box14881_14_gram69
private theorem box14881_14_gram67_checked : box14881_14_gram67.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram67_run box14881_14_gram67_left_eq box14881_14_gram67_right_eq box14881_14_gram68_checked box14881_14_gram69_checked

private def box14881_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram66_right.bind (run row14881Orientation.signs 2 0x91b3b973))).map Grid.toRows)
private def box14881_14_gram72_run0 : Option (Grid 12) := box14881_14_gram72_run0Rows.map Grid.ofRows
private theorem box14881_14_gram72_run0_eq : (box14881_14_gram66_right.bind (run row14881Orientation.signs 2 0x91b3b973)) = box14881_14_gram72_run0 := by decide +kernel

private theorem box14881_14_gram72_run : box14881_14_gram66_right.bind (run row14881Orientation.signs 2 0x91b3b973) = box14881_14_gram72_run0 :=
  box14881_14_gram72_run0_eq

def box14881_14_gram72 : Tree 12 := .close 2 0x91b3b973
private theorem box14881_14_gram72_checked : box14881_14_gram72.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram72_run (by decide +kernel)

def box14881_14_gram66 : Tree 12 := .split 0 0x0 3 11 (-72769371740371) box14881_14_gram67 box14881_14_gram72
private theorem box14881_14_gram66_checked : box14881_14_gram66.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram66_run box14881_14_gram66_left_eq box14881_14_gram66_right_eq box14881_14_gram67_checked box14881_14_gram72_checked

def box14881_14_gram64 : Tree 12 := .split 0 0x0 1 11 (107905325203359) box14881_14_gram65 box14881_14_gram66
theorem box14881_14_gram64_checked : box14881_14_gram64.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram64_run box14881_14_gram64_left_eq box14881_14_gram64_right_eq box14881_14_gram65_checked box14881_14_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
