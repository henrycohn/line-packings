module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

/-! # Gram checks for row 14881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_15_gram70_run : box14881_15_gram69_left.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram69_left :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram69_left

private def box14881_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram69_left 0 0 1 11 (107564843575432) false).map Grid.toRows)
private def box14881_15_gram70_left : Option (Grid 12) := box14881_15_gram70_leftRows.map Grid.ofRows
private theorem box14881_15_gram70_left_eq : splitChild? row14881Orientation.signs box14881_15_gram69_left 0 0 1 11 (107564843575432) false = box14881_15_gram70_left := by decide +kernel

private def box14881_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram69_left 0 0 1 11 (107564843575432) true).map Grid.toRows)
private def box14881_15_gram70_right : Option (Grid 12) := box14881_15_gram70_rightRows.map Grid.ofRows
private theorem box14881_15_gram70_right_eq : splitChild? row14881Orientation.signs box14881_15_gram69_left 0 0 1 11 (107564843575432) true = box14881_15_gram70_right := by decide +kernel

private def box14881_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram70_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_15_gram71_run0 : Option (Grid 12) := box14881_15_gram71_run0Rows.map Grid.ofRows
private theorem box14881_15_gram71_run0_eq : (box14881_15_gram70_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_15_gram71_run0 := by decide +kernel

private theorem box14881_15_gram71_run : box14881_15_gram70_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_15_gram71_run0 :=
  box14881_15_gram71_run0_eq

def box14881_15_gram71 : Tree 12 := .close 2 0xb081b031
private theorem box14881_15_gram71_checked : box14881_15_gram71.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram71_run (by decide +kernel)

private def box14881_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram70_right.bind (run row14881Orientation.signs 1 0x51b8))).map Grid.toRows)
private def box14881_15_gram72_run0 : Option (Grid 12) := box14881_15_gram72_run0Rows.map Grid.ofRows
private theorem box14881_15_gram72_run0_eq : (box14881_15_gram70_right.bind (run row14881Orientation.signs 1 0x51b8)) = box14881_15_gram72_run0 := by decide +kernel

private theorem box14881_15_gram72_run : box14881_15_gram70_right.bind (run row14881Orientation.signs 1 0x51b8) = box14881_15_gram72_run0 :=
  box14881_15_gram72_run0_eq

private def box14881_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram72_run0 0 0 3 11 (-73735091175479) false).map Grid.toRows)
private def box14881_15_gram72_left : Option (Grid 12) := box14881_15_gram72_leftRows.map Grid.ofRows
private theorem box14881_15_gram72_left_eq : splitChild? row14881Orientation.signs box14881_15_gram72_run0 0 0 3 11 (-73735091175479) false = box14881_15_gram72_left := by decide +kernel

private def box14881_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram72_run0 0 0 3 11 (-73735091175479) true).map Grid.toRows)
private def box14881_15_gram72_right : Option (Grid 12) := box14881_15_gram72_rightRows.map Grid.ofRows
private theorem box14881_15_gram72_right_eq : splitChild? row14881Orientation.signs box14881_15_gram72_run0 0 0 3 11 (-73735091175479) true = box14881_15_gram72_right := by decide +kernel

private def box14881_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram72_left.bind (run row14881Orientation.signs 3 0x519395b353b8))).map Grid.toRows)
private def box14881_15_gram73_run0 : Option (Grid 12) := box14881_15_gram73_run0Rows.map Grid.ofRows
private theorem box14881_15_gram73_run0_eq : (box14881_15_gram72_left.bind (run row14881Orientation.signs 3 0x519395b353b8)) = box14881_15_gram73_run0 := by decide +kernel

private theorem box14881_15_gram73_run : box14881_15_gram72_left.bind (run row14881Orientation.signs 3 0x519395b353b8) = box14881_15_gram73_run0 :=
  box14881_15_gram73_run0_eq

private def box14881_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram73_run0 0 0 1 11 (111035695257418) false).map Grid.toRows)
private def box14881_15_gram73_left : Option (Grid 12) := box14881_15_gram73_leftRows.map Grid.ofRows
private theorem box14881_15_gram73_left_eq : splitChild? row14881Orientation.signs box14881_15_gram73_run0 0 0 1 11 (111035695257418) false = box14881_15_gram73_left := by decide +kernel

private def box14881_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram73_run0 0 0 1 11 (111035695257418) true).map Grid.toRows)
private def box14881_15_gram73_right : Option (Grid 12) := box14881_15_gram73_rightRows.map Grid.ofRows
private theorem box14881_15_gram73_right_eq : splitChild? row14881Orientation.signs box14881_15_gram73_run0 0 0 1 11 (111035695257418) true = box14881_15_gram73_right := by decide +kernel

private def box14881_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram73_left.bind (run row14881Orientation.signs 5 0x30b1b09790b3b031b081))).map Grid.toRows)
private def box14881_15_gram74_run0 : Option (Grid 12) := box14881_15_gram74_run0Rows.map Grid.ofRows
private theorem box14881_15_gram74_run0_eq : (box14881_15_gram73_left.bind (run row14881Orientation.signs 5 0x30b1b09790b3b031b081)) = box14881_15_gram74_run0 := by decide +kernel

private theorem box14881_15_gram74_run : box14881_15_gram73_left.bind (run row14881Orientation.signs 5 0x30b1b09790b3b031b081) = box14881_15_gram74_run0 :=
  box14881_15_gram74_run0_eq

def box14881_15_gram74 : Tree 12 := .close 5 0x30b1b09790b3b031b081
private theorem box14881_15_gram74_checked : box14881_15_gram74.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram74_run (by decide +kernel)

private def box14881_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram73_right.bind (run row14881Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box14881_15_gram75_run0 : Option (Grid 12) := box14881_15_gram75_run0Rows.map Grid.ofRows
private theorem box14881_15_gram75_run0_eq : (box14881_15_gram73_right.bind (run row14881Orientation.signs 1 0x54b1)) = box14881_15_gram75_run0 := by decide +kernel

private theorem box14881_15_gram75_run : box14881_15_gram73_right.bind (run row14881Orientation.signs 1 0x54b1) = box14881_15_gram75_run0 :=
  box14881_15_gram75_run0_eq

private def box14881_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram75_run0 0 0 3 11 (-76555525134537) false).map Grid.toRows)
private def box14881_15_gram75_left : Option (Grid 12) := box14881_15_gram75_leftRows.map Grid.ofRows
private theorem box14881_15_gram75_left_eq : splitChild? row14881Orientation.signs box14881_15_gram75_run0 0 0 3 11 (-76555525134537) false = box14881_15_gram75_left := by decide +kernel

private def box14881_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram75_run0 0 0 3 11 (-76555525134537) true).map Grid.toRows)
private def box14881_15_gram75_right : Option (Grid 12) := box14881_15_gram75_rightRows.map Grid.ofRows
private theorem box14881_15_gram75_right_eq : splitChild? row14881Orientation.signs box14881_15_gram75_run0 0 0 3 11 (-76555525134537) true = box14881_15_gram75_right := by decide +kernel

private def box14881_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram75_left.bind (run row14881Orientation.signs 32 0x63756532637565326375b253653232b0637565326375b25365326375659292b032b0b25332b096b7b295605292b042b06397b295b67595b375b3978365735073b08192b075b853b8b295928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_15_gram76_run0 : Option (Grid 12) := box14881_15_gram76_run0Rows.map Grid.ofRows
private theorem box14881_15_gram76_run0_eq : (box14881_15_gram75_left.bind (run row14881Orientation.signs 32 0x63756532637565326375b253653232b0637565326375b25365326375659292b032b0b25332b096b7b295605292b042b06397b295b67595b375b3978365735073b08192b075b853b8b295928587b395b392b3b093b983b073)) = box14881_15_gram76_run0 := by decide +kernel

private def box14881_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram76_run0.bind (run row14881Orientation.signs 12 0x63756532637565326375b253653232b0637565326375b253))).map Grid.toRows)
private def box14881_15_gram76_run32 : Option (Grid 12) := box14881_15_gram76_run32Rows.map Grid.ofRows
private theorem box14881_15_gram76_run32_eq : (box14881_15_gram76_run0.bind (run row14881Orientation.signs 12 0x63756532637565326375b253653232b0637565326375b253)) = box14881_15_gram76_run32 := by decide +kernel

private theorem box14881_15_gram76_run : box14881_15_gram75_left.bind (run row14881Orientation.signs 44 0x63756532637565326375b253653232b0637565326375b25365326375659292b032b0b25332b096b7b295605292b042b06397b295b67595b375b3978365735073b08192b075b853b8b295928587b395b392b3b093b983b073) = box14881_15_gram76_run32 :=
  run_from_eq row14881Orientation.signs 32 12 0x63756532637565326375b253653232b0637565326375b25365326375659292b032b0b25332b096b7b295605292b042b06397b295b67595b375b3978365735073b08192b075b853b8b295928587b395b392b3b093b983b073 box14881_15_gram76_run0_eq (box14881_15_gram76_run32_eq)

private def box14881_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram76_run32 0 0 1 11 (112771121098411) false).map Grid.toRows)
private def box14881_15_gram76_left : Option (Grid 12) := box14881_15_gram76_leftRows.map Grid.ofRows
private theorem box14881_15_gram76_left_eq : splitChild? row14881Orientation.signs box14881_15_gram76_run32 0 0 1 11 (112771121098411) false = box14881_15_gram76_left := by decide +kernel

private def box14881_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram76_run32 0 0 1 11 (112771121098411) true).map Grid.toRows)
private def box14881_15_gram76_right : Option (Grid 12) := box14881_15_gram76_rightRows.map Grid.ofRows
private theorem box14881_15_gram76_right_eq : splitChild? row14881Orientation.signs box14881_15_gram76_run32 0 0 1 11 (112771121098411) true = box14881_15_gram76_right := by decide +kernel

private def box14881_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram76_left.bind (run row14881Orientation.signs 32 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b460846453b253653232b064a996b786b794a6b6756375b6536453b253653232b064a996b7b6756375b653b253653232b063757453b253653232b0637554b3b253653294b174b143b1b08132b0))).map Grid.toRows)
private def box14881_15_gram77_run0 : Option (Grid 12) := box14881_15_gram77_run0Rows.map Grid.ofRows
private theorem box14881_15_gram77_run0_eq : (box14881_15_gram76_left.bind (run row14881Orientation.signs 32 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b460846453b253653232b064a996b786b794a6b6756375b6536453b253653232b064a996b7b6756375b653b253653232b063757453b253653232b0637554b3b253653294b174b143b1b08132b0)) = box14881_15_gram77_run0 := by decide +kernel

private def box14881_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram77_run0.bind (run row14881Orientation.signs 32 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b460846453b253653232b064a9))).map Grid.toRows)
private def box14881_15_gram77_run32 : Option (Grid 12) := box14881_15_gram77_run32Rows.map Grid.ofRows
private theorem box14881_15_gram77_run32_eq : (box14881_15_gram77_run0.bind (run row14881Orientation.signs 32 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b460846453b253653232b064a9)) = box14881_15_gram77_run32 := by decide +kernel

private def box14881_15_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram77_run32.bind (run row14881Orientation.signs 26 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6))).map Grid.toRows)
private def box14881_15_gram77_run64 : Option (Grid 12) := box14881_15_gram77_run64Rows.map Grid.ofRows
private theorem box14881_15_gram77_run64_eq : (box14881_15_gram77_run32.bind (run row14881Orientation.signs 26 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6)) = box14881_15_gram77_run64 := by decide +kernel

private theorem box14881_15_gram77_run : box14881_15_gram76_left.bind (run row14881Orientation.signs 90 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b460846453b253653232b064a996b786b794a6b6756375b6536453b253653232b064a996b7b6756375b653b253653232b063757453b253653232b0637554b3b253653294b174b143b1b08132b0) = box14881_15_gram77_run64 :=
  run_from_eq row14881Orientation.signs 32 58 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b460846453b253653232b064a996b786b794a6b6756375b6536453b253653232b064a996b7b6756375b653b253653232b063757453b253653232b0637554b3b253653294b174b143b1b08132b0 box14881_15_gram77_run0_eq (run_from_eq row14881Orientation.signs 32 26 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b460846453b253653232b064a9 box14881_15_gram77_run32_eq (box14881_15_gram77_run64_eq))

def box14881_15_gram77 : Tree 12 := .close 90 0x4062604242b140b1b031b0212130321064a996b794a642762176b67561b4b6536453b25394b2653242b12130321064a996b794a6427621767295b675637561b4b6536453653264a996b794a6b6756375b6536453653232b06180213064a996b794a6b675637561b460846453b253653232b064a996b786b794a6b6756375b6536453b253653232b064a996b7b6756375b653b253653232b063757453b253653232b0637554b3b253653294b174b143b1b08132b0
private theorem box14881_15_gram77_checked : box14881_15_gram77.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram77_run (by decide +kernel)

private def box14881_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram76_right.bind (run row14881Orientation.signs 9 0x63756532637565326375653274b192b032b0))).map Grid.toRows)
private def box14881_15_gram78_run0 : Option (Grid 12) := box14881_15_gram78_run0Rows.map Grid.ofRows
private theorem box14881_15_gram78_run0_eq : (box14881_15_gram76_right.bind (run row14881Orientation.signs 9 0x63756532637565326375653274b192b032b0)) = box14881_15_gram78_run0 := by decide +kernel

private theorem box14881_15_gram78_run : box14881_15_gram76_right.bind (run row14881Orientation.signs 9 0x63756532637565326375653274b192b032b0) = box14881_15_gram78_run0 :=
  box14881_15_gram78_run0_eq

private def box14881_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram78_run0 0 0 3 11 (-77965742114066) false).map Grid.toRows)
private def box14881_15_gram78_left : Option (Grid 12) := box14881_15_gram78_leftRows.map Grid.ofRows
private theorem box14881_15_gram78_left_eq : splitChild? row14881Orientation.signs box14881_15_gram78_run0 0 0 3 11 (-77965742114066) false = box14881_15_gram78_left := by decide +kernel

private def box14881_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram78_run0 0 0 3 11 (-77965742114066) true).map Grid.toRows)
private def box14881_15_gram78_right : Option (Grid 12) := box14881_15_gram78_rightRows.map Grid.ofRows
private theorem box14881_15_gram78_right_eq : splitChild? row14881Orientation.signs box14881_15_gram78_run0 0 0 3 11 (-77965742114066) true = box14881_15_gram78_right := by decide +kernel

private def box14881_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram78_left.bind (run row14881Orientation.signs 32 0x543242b132b1b241b23143212130321042b994a642762176729561b46453653292b032b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b8b295637587b395b375b394b392b3b093b983b073653243b1))).map Grid.toRows)
private def box14881_15_gram79_run0 : Option (Grid 12) := box14881_15_gram79_run0Rows.map Grid.ofRows
private theorem box14881_15_gram79_run0_eq : (box14881_15_gram78_left.bind (run row14881Orientation.signs 32 0x543242b132b1b241b23143212130321042b994a642762176729561b46453653292b032b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b8b295637587b395b375b394b392b3b093b983b073653243b1)) = box14881_15_gram79_run0 := by decide +kernel

private def box14881_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram79_run0.bind (run row14881Orientation.signs 32 0x543242b132b1b241b23143212130321042b994a642762176729561b46453653292b032b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b794a6b6756375))).map Grid.toRows)
private def box14881_15_gram79_run32 : Option (Grid 12) := box14881_15_gram79_run32Rows.map Grid.ofRows
private theorem box14881_15_gram79_run32_eq : (box14881_15_gram79_run0.bind (run row14881Orientation.signs 32 0x543242b132b1b241b23143212130321042b994a642762176729561b46453653292b032b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b794a6b6756375)) = box14881_15_gram79_run32 := by decide +kernel

private def box14881_15_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram79_run32.bind (run row14881Orientation.signs 6 0x543242b132b1b241b2314321))).map Grid.toRows)
private def box14881_15_gram79_run64 : Option (Grid 12) := box14881_15_gram79_run64Rows.map Grid.ofRows
private theorem box14881_15_gram79_run64_eq : (box14881_15_gram79_run32.bind (run row14881Orientation.signs 6 0x543242b132b1b241b2314321)) = box14881_15_gram79_run64 := by decide +kernel

private theorem box14881_15_gram79_run : box14881_15_gram78_left.bind (run row14881Orientation.signs 70 0x543242b132b1b241b23143212130321042b994a642762176729561b46453653292b032b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b8b295637587b395b375b394b392b3b093b983b073653243b1) = box14881_15_gram79_run64 :=
  run_from_eq row14881Orientation.signs 32 38 0x543242b132b1b241b23143212130321042b994a642762176729561b46453653292b032b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b8b295637587b395b375b394b392b3b093b983b073653243b1 box14881_15_gram79_run0_eq (run_from_eq row14881Orientation.signs 32 6 0x543242b132b1b241b23143212130321042b994a642762176729561b46453653292b032b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b794a6b6756375 box14881_15_gram79_run32_eq (box14881_15_gram79_run64_eq))

def box14881_15_gram79 : Tree 12 := .close 70 0x543242b132b1b241b23143212130321042b994a642762176729561b46453653292b032b06180213064a996b794a6b675637561b46084b6536453b253653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b8b295637587b395b375b394b392b3b093b983b073653243b1
private theorem box14881_15_gram79_checked : box14881_15_gram79.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram78_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram79_run (by decide +kernel)

private def box14881_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram78_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759475746574b354b35463645343b26342653242b12130321064a994a6427621767295637561b46180213064a996b794a6b6756184608492b3b6536453653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b863b7b675637587b375b394b3b983b073b253653243b132b0))).map Grid.toRows)
private def box14881_15_gram80_run0 : Option (Grid 12) := box14881_15_gram80_run0Rows.map Grid.ofRows
private theorem box14881_15_gram80_run0_eq : (box14881_15_gram78_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759475746574b354b35463645343b26342653242b12130321064a994a6427621767295637561b46180213064a996b794a6b6756184608492b3b6536453653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b863b7b675637587b375b394b3b983b073b253653243b132b0)) = box14881_15_gram80_run0 := by decide +kernel

private def box14881_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram80_run0.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759475746574b354b35463645343b26342653242b12130321064a994a6427621767295637561b46180213064a996b794a6b6756184608492b3b6536453653232b064a996b786b794a6b6756375))).map Grid.toRows)
private def box14881_15_gram80_run32 : Option (Grid 12) := box14881_15_gram80_run32Rows.map Grid.ofRows
private theorem box14881_15_gram80_run32_eq : (box14881_15_gram80_run0.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759475746574b354b35463645343b26342653242b12130321064a994a6427621767295637561b46180213064a996b794a6b6756184608492b3b6536453653232b064a996b786b794a6b6756375)) = box14881_15_gram80_run32 := by decide +kernel

private def box14881_15_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram80_run32.bind (run row14881Orientation.signs 10 0x64a996b794a6b6759475746574b354b354636453))).map Grid.toRows)
private def box14881_15_gram80_run64 : Option (Grid 12) := box14881_15_gram80_run64Rows.map Grid.ofRows
private theorem box14881_15_gram80_run64_eq : (box14881_15_gram80_run32.bind (run row14881Orientation.signs 10 0x64a996b794a6b6759475746574b354b354636453)) = box14881_15_gram80_run64 := by decide +kernel

private theorem box14881_15_gram80_run : box14881_15_gram78_right.bind (run row14881Orientation.signs 74 0x64a996b794a6b6759475746574b354b35463645343b26342653242b12130321064a994a6427621767295637561b46180213064a996b794a6b6756184608492b3b6536453653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b863b7b675637587b375b394b3b983b073b253653243b132b0) = box14881_15_gram80_run64 :=
  run_from_eq row14881Orientation.signs 32 42 0x64a996b794a6b6759475746574b354b35463645343b26342653242b12130321064a994a6427621767295637561b46180213064a996b794a6b6756184608492b3b6536453653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b863b7b675637587b375b394b3b983b073b253653243b132b0 box14881_15_gram80_run0_eq (run_from_eq row14881Orientation.signs 32 10 0x64a996b794a6b6759475746574b354b35463645343b26342653242b12130321064a994a6427621767295637561b46180213064a996b794a6b6756184608492b3b6536453653232b064a996b786b794a6b6756375 box14881_15_gram80_run32_eq (box14881_15_gram80_run64_eq))

def box14881_15_gram80 : Tree 12 := .close 74 0x64a996b794a6b6759475746574b354b35463645343b26342653242b12130321064a994a6427621767295637561b46180213064a996b794a6b6756184608492b3b6536453653232b064a996b786b794a6b6756375b65374536453b253653232b064a996b7b675637595b375b354b39783b653b253653232b094b853b863b7b675637587b375b394b3b983b073b253653243b132b0
private theorem box14881_15_gram80_checked : box14881_15_gram80.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram80_run (by decide +kernel)

def box14881_15_gram78 : Tree 12 := .split 9 0x63756532637565326375653274b192b032b0 3 11 (-77965742114066) box14881_15_gram79 box14881_15_gram80
private theorem box14881_15_gram78_checked : box14881_15_gram78.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram78_run box14881_15_gram78_left_eq box14881_15_gram78_right_eq box14881_15_gram79_checked box14881_15_gram80_checked

def box14881_15_gram76 : Tree 12 := .split 44 0x63756532637565326375b253653232b0637565326375b25365326375659292b032b0b25332b096b7b295605292b042b06397b295b67595b375b3978365735073b08192b075b853b8b295928587b395b392b3b093b983b073 1 11 (112771121098411) box14881_15_gram77 box14881_15_gram78
private theorem box14881_15_gram76_checked : box14881_15_gram76.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram76_run box14881_15_gram76_left_eq box14881_15_gram76_right_eq box14881_15_gram77_checked box14881_15_gram78_checked

private def box14881_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram75_right.bind (run row14881Orientation.signs 32 0x63b7b6756375b253653232b06375b253653263b7b675637565326375653232b0637565326375b25365326375653232b06375b253659292b032b096b7b675b25342b032b0b295605292b0b097b29595b397836573507392b075b853b853b76397b295928587b395b392b3b983b083b973b073))).map Grid.toRows)
private def box14881_15_gram81_run0 : Option (Grid 12) := box14881_15_gram81_run0Rows.map Grid.ofRows
private theorem box14881_15_gram81_run0_eq : (box14881_15_gram75_right.bind (run row14881Orientation.signs 32 0x63b7b6756375b253653232b06375b253653263b7b675637565326375653232b0637565326375b25365326375653232b06375b253659292b032b096b7b675b25342b032b0b295605292b0b097b29595b397836573507392b075b853b853b76397b295928587b395b392b3b983b083b973b073)) = box14881_15_gram81_run0 := by decide +kernel

private def box14881_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram81_run0.bind (run row14881Orientation.signs 25 0x63b7b6756375b253653232b06375b253653263b7b675637565326375653232b0637565326375b25365326375653232b06375))).map Grid.toRows)
private def box14881_15_gram81_run32 : Option (Grid 12) := box14881_15_gram81_run32Rows.map Grid.ofRows
private theorem box14881_15_gram81_run32_eq : (box14881_15_gram81_run0.bind (run row14881Orientation.signs 25 0x63b7b6756375b253653232b06375b253653263b7b675637565326375653232b0637565326375b25365326375653232b06375)) = box14881_15_gram81_run32 := by decide +kernel

private theorem box14881_15_gram81_run : box14881_15_gram75_right.bind (run row14881Orientation.signs 57 0x63b7b6756375b253653232b06375b253653263b7b675637565326375653232b0637565326375b25365326375653232b06375b253659292b032b096b7b675b25342b032b0b295605292b0b097b29595b397836573507392b075b853b853b76397b295928587b395b392b3b983b083b973b073) = box14881_15_gram81_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x63b7b6756375b253653232b06375b253653263b7b675637565326375653232b0637565326375b25365326375653232b06375b253659292b032b096b7b675b25342b032b0b295605292b0b097b29595b397836573507392b075b853b853b76397b295928587b395b392b3b983b083b973b073 box14881_15_gram81_run0_eq (box14881_15_gram81_run32_eq)

private def box14881_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram81_run32 0 0 1 11 (112771121098411) false).map Grid.toRows)
private def box14881_15_gram81_left : Option (Grid 12) := box14881_15_gram81_leftRows.map Grid.ofRows
private theorem box14881_15_gram81_left_eq : splitChild? row14881Orientation.signs box14881_15_gram81_run32 0 0 1 11 (112771121098411) false = box14881_15_gram81_left := by decide +kernel

private def box14881_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram81_run32 0 0 1 11 (112771121098411) true).map Grid.toRows)
private def box14881_15_gram81_right : Option (Grid 12) := box14881_15_gram81_rightRows.map Grid.ofRows
private theorem box14881_15_gram81_right_eq : splitChild? row14881Orientation.signs box14881_15_gram81_run32 0 0 1 11 (112771121098411) true = box14881_15_gram81_right := by decide +kernel

private def box14881_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram81_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_15_gram82_run0 : Option (Grid 12) := box14881_15_gram82_run0Rows.map Grid.ofRows
private theorem box14881_15_gram82_run0_eq : (box14881_15_gram81_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_15_gram82_run0 := by decide +kernel

private theorem box14881_15_gram82_run : box14881_15_gram81_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_15_gram82_run0 :=
  box14881_15_gram82_run0_eq

def box14881_15_gram82 : Tree 12 := .close 2 0xb081b031
private theorem box14881_15_gram82_checked : box14881_15_gram82.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram82_run (by decide +kernel)

private def box14881_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram81_right.bind (run row14881Orientation.signs 32 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b675637561b46453b253653260812130321064a996b763b794a621767295b675637561b46453653232b06180213064a996b763b794a6b675637561b460846453b253653232b064a996b786b763b7b6756375b653b253653232b063b7b67563757453b253653232b0948063b7b675637554b3b253653294b184b174b143b140b1b08132b0))).map Grid.toRows)
private def box14881_15_gram83_run0 : Option (Grid 12) := box14881_15_gram83_run0Rows.map Grid.ofRows
private theorem box14881_15_gram83_run0_eq : (box14881_15_gram81_right.bind (run row14881Orientation.signs 32 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b675637561b46453b253653260812130321064a996b763b794a621767295b675637561b46453653232b06180213064a996b763b794a6b675637561b460846453b253653232b064a996b786b763b7b6756375b653b253653232b063b7b67563757453b253653232b0948063b7b675637554b3b253653294b184b174b143b140b1b08132b0)) = box14881_15_gram83_run0 := by decide +kernel

private def box14881_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram83_run0.bind (run row14881Orientation.signs 32 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b675637561b46453b253653260812130321064a996b763b794a621767295b675637561b46453653232b06180213064a996b763b794a6b675637561b460846453b2536532))).map Grid.toRows)
private def box14881_15_gram83_run32 : Option (Grid 12) := box14881_15_gram83_run32Rows.map Grid.ofRows
private theorem box14881_15_gram83_run32_eq : (box14881_15_gram83_run0.bind (run row14881Orientation.signs 32 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b675637561b46453b253653260812130321064a996b763b794a621767295b675637561b46453653232b06180213064a996b763b794a6b675637561b460846453b2536532)) = box14881_15_gram83_run32 := by decide +kernel

private def box14881_15_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram83_run32.bind (run row14881Orientation.signs 23 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b6756375))).map Grid.toRows)
private def box14881_15_gram83_run64 : Option (Grid 12) := box14881_15_gram83_run64Rows.map Grid.ofRows
private theorem box14881_15_gram83_run64_eq : (box14881_15_gram83_run32.bind (run row14881Orientation.signs 23 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b6756375)) = box14881_15_gram83_run64 := by decide +kernel

private theorem box14881_15_gram83_run : box14881_15_gram81_right.bind (run row14881Orientation.signs 87 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b675637561b46453b253653260812130321064a996b763b794a621767295b675637561b46453653232b06180213064a996b763b794a6b675637561b460846453b253653232b064a996b786b763b7b6756375b653b253653232b063b7b67563757453b253653232b0948063b7b675637554b3b253653294b184b174b143b140b1b08132b0) = box14881_15_gram83_run64 :=
  run_from_eq row14881Orientation.signs 32 55 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b675637561b46453b253653260812130321064a996b763b794a621767295b675637561b46453653232b06180213064a996b763b794a6b675637561b460846453b253653232b064a996b786b763b7b6756375b653b253653232b063b7b67563757453b253653232b0948063b7b675637554b3b253653294b184b174b143b140b1b08132b0 box14881_15_gram83_run0_eq (run_from_eq row14881Orientation.signs 32 23 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b675637561b46453b253653260812130321064a996b763b794a621767295b675637561b46453653232b06180213064a996b763b794a6b675637561b460846453b2536532 box14881_15_gram83_run32_eq (box14881_15_gram83_run64_eq))

def box14881_15_gram83 : Tree 12 := .close 87 0x817484b374b37453746243626432543242b132b17261b23161802130321064a996b786b794a642762176b675637561b46453b253653260812130321064a996b763b794a621767295b675637561b46453653232b06180213064a996b763b794a6b675637561b460846453b253653232b064a996b786b763b7b6756375b653b253653232b063b7b67563757453b253653232b0948063b7b675637554b3b253653294b184b174b143b140b1b08132b0
private theorem box14881_15_gram83_checked : box14881_15_gram83.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram83_run (by decide +kernel)

def box14881_15_gram81 : Tree 12 := .split 57 0x63b7b6756375b253653232b06375b253653263b7b675637565326375653232b0637565326375b25365326375653232b06375b253659292b032b096b7b675b25342b032b0b295605292b0b097b29595b397836573507392b075b853b853b76397b295928587b395b392b3b983b083b973b073 1 11 (112771121098411) box14881_15_gram82 box14881_15_gram83
private theorem box14881_15_gram81_checked : box14881_15_gram81.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram81_run box14881_15_gram81_left_eq box14881_15_gram81_right_eq box14881_15_gram82_checked box14881_15_gram83_checked

def box14881_15_gram75 : Tree 12 := .split 1 0x54b1 3 11 (-76555525134537) box14881_15_gram76 box14881_15_gram81
private theorem box14881_15_gram75_checked : box14881_15_gram75.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram75_run box14881_15_gram75_left_eq box14881_15_gram75_right_eq box14881_15_gram76_checked box14881_15_gram81_checked

def box14881_15_gram73 : Tree 12 := .split 3 0x519395b353b8 1 11 (111035695257418) box14881_15_gram74 box14881_15_gram75
private theorem box14881_15_gram73_checked : box14881_15_gram73.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram73_run box14881_15_gram73_left_eq box14881_15_gram73_right_eq box14881_15_gram74_checked box14881_15_gram75_checked

private def box14881_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram72_right.bind (run row14881Orientation.signs 2 0x91b3b973))).map Grid.toRows)
private def box14881_15_gram84_run0 : Option (Grid 12) := box14881_15_gram84_run0Rows.map Grid.ofRows
private theorem box14881_15_gram84_run0_eq : (box14881_15_gram72_right.bind (run row14881Orientation.signs 2 0x91b3b973)) = box14881_15_gram84_run0 := by decide +kernel

private theorem box14881_15_gram84_run : box14881_15_gram72_right.bind (run row14881Orientation.signs 2 0x91b3b973) = box14881_15_gram84_run0 :=
  box14881_15_gram84_run0_eq

def box14881_15_gram84 : Tree 12 := .close 2 0x91b3b973
private theorem box14881_15_gram84_checked : box14881_15_gram84.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram84_run (by decide +kernel)

def box14881_15_gram72 : Tree 12 := .split 1 0x51b8 3 11 (-73735091175479) box14881_15_gram73 box14881_15_gram84
private theorem box14881_15_gram72_checked : box14881_15_gram72.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram72_run box14881_15_gram72_left_eq box14881_15_gram72_right_eq box14881_15_gram73_checked box14881_15_gram84_checked

def box14881_15_gram70 : Tree 12 := .split 0 0x0 1 11 (107564843575432) box14881_15_gram71 box14881_15_gram72
theorem box14881_15_gram70_checked : box14881_15_gram70.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram70_run box14881_15_gram70_left_eq box14881_15_gram70_right_eq box14881_15_gram71_checked box14881_15_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
