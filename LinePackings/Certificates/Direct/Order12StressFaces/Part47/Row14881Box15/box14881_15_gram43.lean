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
private def box14881_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram35_right.bind (run row14881Orientation.signs 3 0x53b8b093b983))).map Grid.toRows)
private def box14881_15_gram43_run0 : Option (Grid 12) := box14881_15_gram43_run0Rows.map Grid.ofRows
private theorem box14881_15_gram43_run0_eq : (box14881_15_gram35_right.bind (run row14881Orientation.signs 3 0x53b8b093b983)) = box14881_15_gram43_run0 := by decide +kernel

private theorem box14881_15_gram43_run : box14881_15_gram35_right.bind (run row14881Orientation.signs 3 0x53b8b093b983) = box14881_15_gram43_run0 :=
  box14881_15_gram43_run0_eq

private def box14881_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram43_run0 0 0 1 11 (107564843575432) false).map Grid.toRows)
private def box14881_15_gram43_left : Option (Grid 12) := box14881_15_gram43_leftRows.map Grid.ofRows
private theorem box14881_15_gram43_left_eq : splitChild? row14881Orientation.signs box14881_15_gram43_run0 0 0 1 11 (107564843575432) false = box14881_15_gram43_left := by decide +kernel

private def box14881_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram43_run0 0 0 1 11 (107564843575432) true).map Grid.toRows)
private def box14881_15_gram43_right : Option (Grid 12) := box14881_15_gram43_rightRows.map Grid.ofRows
private theorem box14881_15_gram43_right_eq : splitChild? row14881Orientation.signs box14881_15_gram43_run0 0 0 1 11 (107564843575432) true = box14881_15_gram43_right := by decide +kernel

private def box14881_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram43_left.bind (run row14881Orientation.signs 1 0xb081))).map Grid.toRows)
private def box14881_15_gram44_run0 : Option (Grid 12) := box14881_15_gram44_run0Rows.map Grid.ofRows
private theorem box14881_15_gram44_run0_eq : (box14881_15_gram43_left.bind (run row14881Orientation.signs 1 0xb081)) = box14881_15_gram44_run0 := by decide +kernel

private theorem box14881_15_gram44_run : box14881_15_gram43_left.bind (run row14881Orientation.signs 1 0xb081) = box14881_15_gram44_run0 :=
  box14881_15_gram44_run0_eq

private def box14881_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram44_run0 0 0 3 11 (-83659096370889) false).map Grid.toRows)
private def box14881_15_gram44_left : Option (Grid 12) := box14881_15_gram44_leftRows.map Grid.ofRows
private theorem box14881_15_gram44_left_eq : splitChild? row14881Orientation.signs box14881_15_gram44_run0 0 0 3 11 (-83659096370889) false = box14881_15_gram44_left := by decide +kernel

private def box14881_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram44_run0 0 0 3 11 (-83659096370889) true).map Grid.toRows)
private def box14881_15_gram44_right : Option (Grid 12) := box14881_15_gram44_rightRows.map Grid.ofRows
private theorem box14881_15_gram44_right_eq : splitChild? row14881Orientation.signs box14881_15_gram44_run0 0 0 3 11 (-83659096370889) true = box14881_15_gram44_right := by decide +kernel

private def box14881_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram44_left.bind (run row14881Orientation.signs 32 0x421040b994a621b4426364b142b121b0618064a996b786b794a62176637561b46084b65364537253653264a996b786b7b6756375b653653232b0637561756173b253653232b06375b2536592605254b194b092b042b032b0948096b7519391735073b25340b1b08132b0b295b67595b375b397836573807392b075b853b86397b295928587b395b392b351b3b983b07343b1))).map Grid.toRows)
private def box14881_15_gram45_run0 : Option (Grid 12) := box14881_15_gram45_run0Rows.map Grid.ofRows
private theorem box14881_15_gram45_run0_eq : (box14881_15_gram44_left.bind (run row14881Orientation.signs 32 0x421040b994a621b4426364b142b121b0618064a996b786b794a62176637561b46084b65364537253653264a996b786b7b6756375b653653232b0637561756173b253653232b06375b2536592605254b194b092b042b032b0948096b7519391735073b25340b1b08132b0b295b67595b375b397836573807392b075b853b86397b295928587b395b392b351b3b983b07343b1)) = box14881_15_gram45_run0 := by decide +kernel

private def box14881_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram45_run0.bind (run row14881Orientation.signs 32 0x421040b994a621b4426364b142b121b0618064a996b786b794a62176637561b46084b65364537253653264a996b786b7b6756375b653653232b0637561756173b253653232b06375b2536592605254b194b0))).map Grid.toRows)
private def box14881_15_gram45_run32 : Option (Grid 12) := box14881_15_gram45_run32Rows.map Grid.ofRows
private theorem box14881_15_gram45_run32_eq : (box14881_15_gram45_run0.bind (run row14881Orientation.signs 32 0x421040b994a621b4426364b142b121b0618064a996b786b794a62176637561b46084b65364537253653264a996b786b7b6756375b653653232b0637561756173b253653232b06375b2536592605254b194b0)) = box14881_15_gram45_run32 := by decide +kernel

private def box14881_15_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram45_run32.bind (run row14881Orientation.signs 9 0x421040b994a621b4426364b142b121b06180))).map Grid.toRows)
private def box14881_15_gram45_run64 : Option (Grid 12) := box14881_15_gram45_run64Rows.map Grid.ofRows
private theorem box14881_15_gram45_run64_eq : (box14881_15_gram45_run32.bind (run row14881Orientation.signs 9 0x421040b994a621b4426364b142b121b06180)) = box14881_15_gram45_run64 := by decide +kernel

private theorem box14881_15_gram45_run : box14881_15_gram44_left.bind (run row14881Orientation.signs 73 0x421040b994a621b4426364b142b121b0618064a996b786b794a62176637561b46084b65364537253653264a996b786b7b6756375b653653232b0637561756173b253653232b06375b2536592605254b194b092b042b032b0948096b7519391735073b25340b1b08132b0b295b67595b375b397836573807392b075b853b86397b295928587b395b392b351b3b983b07343b1) = box14881_15_gram45_run64 :=
  run_from_eq row14881Orientation.signs 32 41 0x421040b994a621b4426364b142b121b0618064a996b786b794a62176637561b46084b65364537253653264a996b786b7b6756375b653653232b0637561756173b253653232b06375b2536592605254b194b092b042b032b0948096b7519391735073b25340b1b08132b0b295b67595b375b397836573807392b075b853b86397b295928587b395b392b351b3b983b07343b1 box14881_15_gram45_run0_eq (run_from_eq row14881Orientation.signs 32 9 0x421040b994a621b4426364b142b121b0618064a996b786b794a62176637561b46084b65364537253653264a996b786b7b6756375b653653232b0637561756173b253653232b06375b2536592605254b194b0 box14881_15_gram45_run32_eq (box14881_15_gram45_run64_eq))

def box14881_15_gram45 : Tree 12 := .close 73 0x421040b994a621b4426364b142b121b0618064a996b786b794a62176637561b46084b65364537253653264a996b786b7b6756375b653653232b0637561756173b253653232b06375b2536592605254b194b092b042b032b0948096b7519391735073b25340b1b08132b0b295b67595b375b397836573807392b075b853b86397b295928587b395b392b351b3b983b07343b1
private theorem box14881_15_gram45_checked : box14881_15_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram45_run (by decide +kernel)

private def box14881_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram44_right.bind (run row14881Orientation.signs 6 0x109797b371b390b370b3b031))).map Grid.toRows)
private def box14881_15_gram46_run0 : Option (Grid 12) := box14881_15_gram46_run0Rows.map Grid.ofRows
private theorem box14881_15_gram46_run0_eq : (box14881_15_gram44_right.bind (run row14881Orientation.signs 6 0x109797b371b390b370b3b031)) = box14881_15_gram46_run0 := by decide +kernel

private theorem box14881_15_gram46_run : box14881_15_gram44_right.bind (run row14881Orientation.signs 6 0x109797b371b390b370b3b031) = box14881_15_gram46_run0 :=
  box14881_15_gram46_run0_eq

def box14881_15_gram46 : Tree 12 := .close 6 0x109797b371b390b370b3b031
private theorem box14881_15_gram46_checked : box14881_15_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram46_run (by decide +kernel)

def box14881_15_gram44 : Tree 12 := .split 1 0xb081 3 11 (-83659096370889) box14881_15_gram45 box14881_15_gram46
private theorem box14881_15_gram44_checked : box14881_15_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram44_run box14881_15_gram44_left_eq box14881_15_gram44_right_eq box14881_15_gram45_checked box14881_15_gram46_checked

private def box14881_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram43_right.bind (run row14881Orientation.signs 2 0x54b151b3))).map Grid.toRows)
private def box14881_15_gram47_run0 : Option (Grid 12) := box14881_15_gram47_run0Rows.map Grid.ofRows
private theorem box14881_15_gram47_run0_eq : (box14881_15_gram43_right.bind (run row14881Orientation.signs 2 0x54b151b3)) = box14881_15_gram47_run0 := by decide +kernel

private theorem box14881_15_gram47_run : box14881_15_gram43_right.bind (run row14881Orientation.signs 2 0x54b151b3) = box14881_15_gram47_run0 :=
  box14881_15_gram47_run0_eq

private def box14881_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram47_run0 0 0 3 11 (-83659096370889) false).map Grid.toRows)
private def box14881_15_gram47_left : Option (Grid 12) := box14881_15_gram47_leftRows.map Grid.ofRows
private theorem box14881_15_gram47_left_eq : splitChild? row14881Orientation.signs box14881_15_gram47_run0 0 0 3 11 (-83659096370889) false = box14881_15_gram47_left := by decide +kernel

private def box14881_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram47_run0 0 0 3 11 (-83659096370889) true).map Grid.toRows)
private def box14881_15_gram47_right : Option (Grid 12) := box14881_15_gram47_rightRows.map Grid.ofRows
private theorem box14881_15_gram47_right_eq : splitChild? row14881Orientation.signs box14881_15_gram47_run0 0 0 3 11 (-83659096370889) true = box14881_15_gram47_right := by decide +kernel

private def box14881_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram47_left.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b25365326375653232b06375b253653232b06375b253653232b021306375b253659294b192b042b032b096b7b2957295b675917392b0b29595b375b354b397836573807392b075b853b86397b295928597b387b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_15_gram48_run0 : Option (Grid 12) := box14881_15_gram48_run0Rows.map Grid.ofRows
private theorem box14881_15_gram48_run0_eq : (box14881_15_gram47_left.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b25365326375653232b06375b253653232b06375b253653232b021306375b253659294b192b042b032b096b7b2957295b675917392b0b29595b375b354b397836573807392b075b853b86397b295928597b387b395b392b3b093b983b07343b1)) = box14881_15_gram48_run0 := by decide +kernel

private def box14881_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram48_run0.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b25365326375653232b06375b253653232b06375b253653232b021306375b253))).map Grid.toRows)
private def box14881_15_gram48_run32 : Option (Grid 12) := box14881_15_gram48_run32Rows.map Grid.ofRows
private theorem box14881_15_gram48_run32_eq : (box14881_15_gram48_run0.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b25365326375653232b06375b253653232b06375b253653232b021306375b253)) = box14881_15_gram48_run32 := by decide +kernel

private def box14881_15_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram48_run32.bind (run row14881Orientation.signs 25 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453))).map Grid.toRows)
private def box14881_15_gram48_run64 : Option (Grid 12) := box14881_15_gram48_run64Rows.map Grid.ofRows
private theorem box14881_15_gram48_run64_eq : (box14881_15_gram48_run32.bind (run row14881Orientation.signs 25 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453)) = box14881_15_gram48_run64 := by decide +kernel

private theorem box14881_15_gram48_run : box14881_15_gram47_left.bind (run row14881Orientation.signs 89 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b25365326375653232b06375b253653232b06375b253653232b021306375b253659294b192b042b032b096b7b2957295b675917392b0b29595b375b354b397836573807392b075b853b86397b295928597b387b395b392b3b093b983b07343b1) = box14881_15_gram48_run64 :=
  run_from_eq row14881Orientation.signs 32 57 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b25365326375653232b06375b253653232b06375b253653232b021306375b253659294b192b042b032b096b7b2957295b675917392b0b29595b375b354b397836573807392b075b853b86397b295928597b387b395b392b3b093b983b07343b1 box14881_15_gram48_run0_eq (run_from_eq row14881Orientation.signs 32 25 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b25365326375653232b06375b253653232b06375b253653232b021306375b253 box14881_15_gram48_run32_eq (box14881_15_gram48_run64_eq))

private def box14881_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram48_run64 0 0 1 11 (111035695257418) false).map Grid.toRows)
private def box14881_15_gram48_left : Option (Grid 12) := box14881_15_gram48_leftRows.map Grid.ofRows
private theorem box14881_15_gram48_left_eq : splitChild? row14881Orientation.signs box14881_15_gram48_run64 0 0 1 11 (111035695257418) false = box14881_15_gram48_left := by decide +kernel

private def box14881_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram48_run64 0 0 1 11 (111035695257418) true).map Grid.toRows)
private def box14881_15_gram48_right : Option (Grid 12) := box14881_15_gram48_rightRows.map Grid.ofRows
private theorem box14881_15_gram48_right_eq : splitChild? row14881Orientation.signs box14881_15_gram48_run64 0 0 1 11 (111035695257418) true = box14881_15_gram48_right := by decide +kernel

private def box14881_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram48_left.bind (run row14881Orientation.signs 32 0x4031431043b940b994a696a4645394b2653242b192b02130321064a996b794a64276637521b44263b6536453b2536532321064a996b794a6637521b44263b6536453653264a996b794a642766375b65374536453653264a996b794a6637554b3b6536453653294b174b143b1))).map Grid.toRows)
private def box14881_15_gram49_run0 : Option (Grid 12) := box14881_15_gram49_run0Rows.map Grid.ofRows
private theorem box14881_15_gram49_run0_eq : (box14881_15_gram48_left.bind (run row14881Orientation.signs 32 0x4031431043b940b994a696a4645394b2653242b192b02130321064a996b794a64276637521b44263b6536453b2536532321064a996b794a6637521b44263b6536453653264a996b794a642766375b65374536453653264a996b794a6637554b3b6536453653294b174b143b1)) = box14881_15_gram49_run0 := by decide +kernel

private def box14881_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram49_run0.bind (run row14881Orientation.signs 22 0x4031431043b940b994a696a4645394b2653242b192b02130321064a996b794a64276637521b44263b6536453))).map Grid.toRows)
private def box14881_15_gram49_run32 : Option (Grid 12) := box14881_15_gram49_run32Rows.map Grid.ofRows
private theorem box14881_15_gram49_run32_eq : (box14881_15_gram49_run0.bind (run row14881Orientation.signs 22 0x4031431043b940b994a696a4645394b2653242b192b02130321064a996b794a64276637521b44263b6536453)) = box14881_15_gram49_run32 := by decide +kernel

private theorem box14881_15_gram49_run : box14881_15_gram48_left.bind (run row14881Orientation.signs 54 0x4031431043b940b994a696a4645394b2653242b192b02130321064a996b794a64276637521b44263b6536453b2536532321064a996b794a6637521b44263b6536453653264a996b794a642766375b65374536453653264a996b794a6637554b3b6536453653294b174b143b1) = box14881_15_gram49_run32 :=
  run_from_eq row14881Orientation.signs 32 22 0x4031431043b940b994a696a4645394b2653242b192b02130321064a996b794a64276637521b44263b6536453b2536532321064a996b794a6637521b44263b6536453653264a996b794a642766375b65374536453653264a996b794a6637554b3b6536453653294b174b143b1 box14881_15_gram49_run0_eq (box14881_15_gram49_run32_eq)

def box14881_15_gram49 : Tree 12 := .close 54 0x4031431043b940b994a696a4645394b2653242b192b02130321064a996b794a64276637521b44263b6536453b2536532321064a996b794a6637521b44263b6536453653264a996b794a642766375b65374536453653264a996b794a6637554b3b6536453653294b174b143b1
private theorem box14881_15_gram49_checked : box14881_15_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram49_run (by decide +kernel)

private def box14881_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram48_right.bind (run row14881Orientation.signs 18 0x64a996b794b794a696a474b3b65374536453653232b064a994a694b354b3645343b1b031))).map Grid.toRows)
private def box14881_15_gram50_run0 : Option (Grid 12) := box14881_15_gram50_run0Rows.map Grid.ofRows
private theorem box14881_15_gram50_run0_eq : (box14881_15_gram48_right.bind (run row14881Orientation.signs 18 0x64a996b794b794a696a474b3b65374536453653232b064a994a694b354b3645343b1b031)) = box14881_15_gram50_run0 := by decide +kernel

private theorem box14881_15_gram50_run : box14881_15_gram48_right.bind (run row14881Orientation.signs 18 0x64a996b794b794a696a474b3b65374536453653232b064a994a694b354b3645343b1b031) = box14881_15_gram50_run0 :=
  box14881_15_gram50_run0_eq

def box14881_15_gram50 : Tree 12 := .close 18 0x64a996b794b794a696a474b3b65374536453653232b064a994a694b354b3645343b1b031
private theorem box14881_15_gram50_checked : box14881_15_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram50_run (by decide +kernel)

def box14881_15_gram48 : Tree 12 := .split 89 0x64a996b794a66375b6536453653232b0218064a996b794a682b56375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b25365326375653232b06375b253653232b06375b253653232b021306375b253659294b192b042b032b096b7b2957295b675917392b0b29595b375b354b397836573807392b075b853b86397b295928597b387b395b392b3b093b983b07343b1 1 11 (111035695257418) box14881_15_gram49 box14881_15_gram50
private theorem box14881_15_gram48_checked : box14881_15_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram48_run box14881_15_gram48_left_eq box14881_15_gram48_right_eq box14881_15_gram49_checked box14881_15_gram50_checked

private def box14881_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram47_right.bind (run row14881Orientation.signs 32 0x6375b253653232b06375659292b096b7b675b253659292b042b032b096b7b29592b0b29592b06397b29595b375b39783807353b8928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_15_gram51_run0 : Option (Grid 12) := box14881_15_gram51_run0Rows.map Grid.ofRows
private theorem box14881_15_gram51_run0_eq : (box14881_15_gram47_right.bind (run row14881Orientation.signs 32 0x6375b253653232b06375659292b096b7b675b253659292b042b032b096b7b29592b0b29592b06397b29595b375b39783807353b8928587b395b392b3b093b983b073)) = box14881_15_gram51_run0 := by decide +kernel

private def box14881_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram51_run0.bind (run row14881Orientation.signs 1 0x6375))).map Grid.toRows)
private def box14881_15_gram51_run32 : Option (Grid 12) := box14881_15_gram51_run32Rows.map Grid.ofRows
private theorem box14881_15_gram51_run32_eq : (box14881_15_gram51_run0.bind (run row14881Orientation.signs 1 0x6375)) = box14881_15_gram51_run32 := by decide +kernel

private theorem box14881_15_gram51_run : box14881_15_gram47_right.bind (run row14881Orientation.signs 33 0x6375b253653232b06375659292b096b7b675b253659292b042b032b096b7b29592b0b29592b06397b29595b375b39783807353b8928587b395b392b3b093b983b073) = box14881_15_gram51_run32 :=
  run_from_eq row14881Orientation.signs 32 1 0x6375b253653232b06375659292b096b7b675b253659292b042b032b096b7b29592b0b29592b06397b29595b375b39783807353b8928587b395b392b3b093b983b073 box14881_15_gram51_run0_eq (box14881_15_gram51_run32_eq)

private def box14881_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram51_run32 0 0 1 11 (111035695257418) false).map Grid.toRows)
private def box14881_15_gram51_left : Option (Grid 12) := box14881_15_gram51_leftRows.map Grid.ofRows
private theorem box14881_15_gram51_left_eq : splitChild? row14881Orientation.signs box14881_15_gram51_run32 0 0 1 11 (111035695257418) false = box14881_15_gram51_left := by decide +kernel

private def box14881_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram51_run32 0 0 1 11 (111035695257418) true).map Grid.toRows)
private def box14881_15_gram51_right : Option (Grid 12) := box14881_15_gram51_rightRows.map Grid.ofRows
private theorem box14881_15_gram51_right_eq : splitChild? row14881Orientation.signs box14881_15_gram51_run32 0 0 1 11 (111035695257418) true = box14881_15_gram51_right := by decide +kernel

private def box14881_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram51_left.bind (run row14881Orientation.signs 32 0x64a996b76375b653653263756532637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b0b25332b09480637554b3653294b174b143b140b1b08132b0))).map Grid.toRows)
private def box14881_15_gram52_run0 : Option (Grid 12) := box14881_15_gram52_run0Rows.map Grid.ofRows
private theorem box14881_15_gram52_run0_eq : (box14881_15_gram51_left.bind (run row14881Orientation.signs 32 0x64a996b76375b653653263756532637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b0b25332b09480637554b3653294b174b143b140b1b08132b0)) = box14881_15_gram52_run0 := by decide +kernel

private def box14881_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram52_run0.bind (run row14881Orientation.signs 5 0x64a996b76375b6536532))).map Grid.toRows)
private def box14881_15_gram52_run32 : Option (Grid 12) := box14881_15_gram52_run32Rows.map Grid.ofRows
private theorem box14881_15_gram52_run32_eq : (box14881_15_gram52_run0.bind (run row14881Orientation.signs 5 0x64a996b76375b6536532)) = box14881_15_gram52_run32 := by decide +kernel

private theorem box14881_15_gram52_run : box14881_15_gram51_left.bind (run row14881Orientation.signs 37 0x64a996b76375b653653263756532637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b0b25332b09480637554b3653294b174b143b140b1b08132b0) = box14881_15_gram52_run32 :=
  run_from_eq row14881Orientation.signs 32 5 0x64a996b76375b653653263756532637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b0b25332b09480637554b3653294b174b143b140b1b08132b0 box14881_15_gram52_run0_eq (box14881_15_gram52_run32_eq)

private def box14881_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram52_run32 0 0 3 11 (-81517527732242) false).map Grid.toRows)
private def box14881_15_gram52_left : Option (Grid 12) := box14881_15_gram52_leftRows.map Grid.ofRows
private theorem box14881_15_gram52_left_eq : splitChild? row14881Orientation.signs box14881_15_gram52_run32 0 0 3 11 (-81517527732242) false = box14881_15_gram52_left := by decide +kernel

private def box14881_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram52_run32 0 0 3 11 (-81517527732242) true).map Grid.toRows)
private def box14881_15_gram52_right : Option (Grid 12) := box14881_15_gram52_rightRows.map Grid.ofRows
private theorem box14881_15_gram52_right_eq : splitChild? row14881Orientation.signs box14881_15_gram52_run32 0 0 3 11 (-81517527732242) true = box14881_15_gram52_right := by decide +kernel

private def box14881_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram52_left.bind (run row14881Orientation.signs 32 0x421040b994a62176729561b4b6536453653242b132b06180213064a996b794a6b675637561b4608495b375b39783b6536453b253653264a953b896b786b794a6b675637597b387b375b394b354b392b3b983b073b653645343b1))).map Grid.toRows)
private def box14881_15_gram53_run0 : Option (Grid 12) := box14881_15_gram53_run0Rows.map Grid.ofRows
private theorem box14881_15_gram53_run0_eq : (box14881_15_gram52_left.bind (run row14881Orientation.signs 32 0x421040b994a62176729561b4b6536453653242b132b06180213064a996b794a6b675637561b4608495b375b39783b6536453b253653264a953b896b786b794a6b675637597b387b375b394b354b392b3b983b073b653645343b1)) = box14881_15_gram53_run0 := by decide +kernel

private def box14881_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram53_run0.bind (run row14881Orientation.signs 13 0x421040b994a62176729561b4b6536453653242b132b061802130))).map Grid.toRows)
private def box14881_15_gram53_run32 : Option (Grid 12) := box14881_15_gram53_run32Rows.map Grid.ofRows
private theorem box14881_15_gram53_run32_eq : (box14881_15_gram53_run0.bind (run row14881Orientation.signs 13 0x421040b994a62176729561b4b6536453653242b132b061802130)) = box14881_15_gram53_run32 := by decide +kernel

private theorem box14881_15_gram53_run : box14881_15_gram52_left.bind (run row14881Orientation.signs 45 0x421040b994a62176729561b4b6536453653242b132b06180213064a996b794a6b675637561b4608495b375b39783b6536453b253653264a953b896b786b794a6b675637597b387b375b394b354b392b3b983b073b653645343b1) = box14881_15_gram53_run32 :=
  run_from_eq row14881Orientation.signs 32 13 0x421040b994a62176729561b4b6536453653242b132b06180213064a996b794a6b675637561b4608495b375b39783b6536453b253653264a953b896b786b794a6b675637597b387b375b394b354b392b3b983b073b653645343b1 box14881_15_gram53_run0_eq (box14881_15_gram53_run32_eq)

def box14881_15_gram53 : Tree 12 := .close 45 0x421040b994a62176729561b4b6536453653242b132b06180213064a996b794a6b675637561b4608495b375b39783b6536453b253653264a953b896b786b794a6b675637597b387b375b394b354b392b3b983b073b653645343b1
private theorem box14881_15_gram53_checked : box14881_15_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram53_run (by decide +kernel)

private def box14881_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram52_right.bind (run row14881Orientation.signs 32 0x704374b2746270626042743243b142b140b17261b231b031b02161802130321043b964a996b786b794a6427621767295b67561b4608492b3b653745364536052653294b032b06180213064a996b786b794a6b675637561b4608495b375b354b3978380735073b6536453b253653294b140b132b064a953b896b786b794a6b675637597b387b375b354b3b983b073b6536453b253653243b132b0))).map Grid.toRows)
private def box14881_15_gram54_run0 : Option (Grid 12) := box14881_15_gram54_run0Rows.map Grid.ofRows
private theorem box14881_15_gram54_run0_eq : (box14881_15_gram52_right.bind (run row14881Orientation.signs 32 0x704374b2746270626042743243b142b140b17261b231b031b02161802130321043b964a996b786b794a6427621767295b67561b4608492b3b653745364536052653294b032b06180213064a996b786b794a6b675637561b4608495b375b354b3978380735073b6536453b253653294b140b132b064a953b896b786b794a6b675637597b387b375b354b3b983b073b6536453b253653243b132b0)) = box14881_15_gram54_run0 := by decide +kernel

private def box14881_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram54_run0.bind (run row14881Orientation.signs 32 0x704374b2746270626042743243b142b140b17261b231b031b02161802130321043b964a996b786b794a6427621767295b67561b4608492b3b653745364536052653294b032b06180213064a996b786b794a6b675637561b46084))).map Grid.toRows)
private def box14881_15_gram54_run32 : Option (Grid 12) := box14881_15_gram54_run32Rows.map Grid.ofRows
private theorem box14881_15_gram54_run32_eq : (box14881_15_gram54_run0.bind (run row14881Orientation.signs 32 0x704374b2746270626042743243b142b140b17261b231b031b02161802130321043b964a996b786b794a6427621767295b67561b4608492b3b653745364536052653294b032b06180213064a996b786b794a6b675637561b46084)) = box14881_15_gram54_run32 := by decide +kernel

private def box14881_15_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram54_run32.bind (run row14881Orientation.signs 13 0x704374b2746270626042743243b142b140b17261b231b031b021))).map Grid.toRows)
private def box14881_15_gram54_run64 : Option (Grid 12) := box14881_15_gram54_run64Rows.map Grid.ofRows
private theorem box14881_15_gram54_run64_eq : (box14881_15_gram54_run32.bind (run row14881Orientation.signs 13 0x704374b2746270626042743243b142b140b17261b231b031b021)) = box14881_15_gram54_run64 := by decide +kernel

private theorem box14881_15_gram54_run : box14881_15_gram52_right.bind (run row14881Orientation.signs 77 0x704374b2746270626042743243b142b140b17261b231b031b02161802130321043b964a996b786b794a6427621767295b67561b4608492b3b653745364536052653294b032b06180213064a996b786b794a6b675637561b4608495b375b354b3978380735073b6536453b253653294b140b132b064a953b896b786b794a6b675637597b387b375b354b3b983b073b6536453b253653243b132b0) = box14881_15_gram54_run64 :=
  run_from_eq row14881Orientation.signs 32 45 0x704374b2746270626042743243b142b140b17261b231b031b02161802130321043b964a996b786b794a6427621767295b67561b4608492b3b653745364536052653294b032b06180213064a996b786b794a6b675637561b4608495b375b354b3978380735073b6536453b253653294b140b132b064a953b896b786b794a6b675637597b387b375b354b3b983b073b6536453b253653243b132b0 box14881_15_gram54_run0_eq (run_from_eq row14881Orientation.signs 32 13 0x704374b2746270626042743243b142b140b17261b231b031b02161802130321043b964a996b786b794a6427621767295b67561b4608492b3b653745364536052653294b032b06180213064a996b786b794a6b675637561b46084 box14881_15_gram54_run32_eq (box14881_15_gram54_run64_eq))

def box14881_15_gram54 : Tree 12 := .close 77 0x704374b2746270626042743243b142b140b17261b231b031b02161802130321043b964a996b786b794a6427621767295b67561b4608492b3b653745364536052653294b032b06180213064a996b786b794a6b675637561b4608495b375b354b3978380735073b6536453b253653294b140b132b064a953b896b786b794a6b675637597b387b375b354b3b983b073b6536453b253653243b132b0
private theorem box14881_15_gram54_checked : box14881_15_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram54_run (by decide +kernel)

def box14881_15_gram52 : Tree 12 := .split 37 0x64a996b76375b653653263756532637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b0b25332b09480637554b3653294b174b143b140b1b08132b0 3 11 (-81517527732242) box14881_15_gram53 box14881_15_gram54
private theorem box14881_15_gram52_checked : box14881_15_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram52_run box14881_15_gram52_left_eq box14881_15_gram52_right_eq box14881_15_gram53_checked box14881_15_gram54_checked

private def box14881_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram51_right.bind (run row14881Orientation.signs 28 0x637565326375653263756532637565326375653263756532637565326375653263756532637565326375653292b032b06375b253653232b0))).map Grid.toRows)
private def box14881_15_gram55_run0 : Option (Grid 12) := box14881_15_gram55_run0Rows.map Grid.ofRows
private theorem box14881_15_gram55_run0_eq : (box14881_15_gram51_right.bind (run row14881Orientation.signs 28 0x637565326375653263756532637565326375653263756532637565326375653263756532637565326375653292b032b06375b253653232b0)) = box14881_15_gram55_run0 := by decide +kernel

private theorem box14881_15_gram55_run : box14881_15_gram51_right.bind (run row14881Orientation.signs 28 0x637565326375653263756532637565326375653263756532637565326375653263756532637565326375653292b032b06375b253653232b0) = box14881_15_gram55_run0 :=
  box14881_15_gram55_run0_eq

private def box14881_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram55_run0 0 0 3 11 (-81517527732242) false).map Grid.toRows)
private def box14881_15_gram55_left : Option (Grid 12) := box14881_15_gram55_leftRows.map Grid.ofRows
private theorem box14881_15_gram55_left_eq : splitChild? row14881Orientation.signs box14881_15_gram55_run0 0 0 3 11 (-81517527732242) false = box14881_15_gram55_left := by decide +kernel

private def box14881_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram55_run0 0 0 3 11 (-81517527732242) true).map Grid.toRows)
private def box14881_15_gram55_right : Option (Grid 12) := box14881_15_gram55_rightRows.map Grid.ofRows
private theorem box14881_15_gram55_right_eq : splitChild? row14881Orientation.signs box14881_15_gram55_run0 0 0 3 11 (-81517527732242) true = box14881_15_gram55_right := by decide +kernel

private def box14881_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram55_left.bind (run row14881Orientation.signs 32 0x431043b940b994a696a46453653232b064a996b794a696756375b6536453b253653232b064a996b794b7b675637595b375b39783b6537453b253653240b132b075b853b8b295637587b395b375b394b354b392b3b093b983b073653243b1))).map Grid.toRows)
private def box14881_15_gram56_run0 : Option (Grid 12) := box14881_15_gram56_run0Rows.map Grid.ofRows
private theorem box14881_15_gram56_run0_eq : (box14881_15_gram55_left.bind (run row14881Orientation.signs 32 0x431043b940b994a696a46453653232b064a996b794a696756375b6536453b253653232b064a996b794b7b675637595b375b39783b6537453b253653240b132b075b853b8b295637587b395b375b394b354b392b3b093b983b073653243b1)) = box14881_15_gram56_run0 := by decide +kernel

private def box14881_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram56_run0.bind (run row14881Orientation.signs 15 0x431043b940b994a696a46453653232b064a996b794a696756375b6536453))).map Grid.toRows)
private def box14881_15_gram56_run32 : Option (Grid 12) := box14881_15_gram56_run32Rows.map Grid.ofRows
private theorem box14881_15_gram56_run32_eq : (box14881_15_gram56_run0.bind (run row14881Orientation.signs 15 0x431043b940b994a696a46453653232b064a996b794a696756375b6536453)) = box14881_15_gram56_run32 := by decide +kernel

private theorem box14881_15_gram56_run : box14881_15_gram55_left.bind (run row14881Orientation.signs 47 0x431043b940b994a696a46453653232b064a996b794a696756375b6536453b253653232b064a996b794b7b675637595b375b39783b6537453b253653240b132b075b853b8b295637587b395b375b394b354b392b3b093b983b073653243b1) = box14881_15_gram56_run32 :=
  run_from_eq row14881Orientation.signs 32 15 0x431043b940b994a696a46453653232b064a996b794a696756375b6536453b253653232b064a996b794b7b675637595b375b39783b6537453b253653240b132b075b853b8b295637587b395b375b394b354b392b3b093b983b073653243b1 box14881_15_gram56_run0_eq (box14881_15_gram56_run32_eq)

def box14881_15_gram56 : Tree 12 := .close 47 0x431043b940b994a696a46453653232b064a996b794a696756375b6536453b253653232b064a996b794b7b675637595b375b39783b6537453b253653240b132b075b853b8b295637587b395b375b394b354b392b3b093b983b073653243b1
private theorem box14881_15_gram56_checked : box14881_15_gram56.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram56_run (by decide +kernel)

private def box14881_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram55_right.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b253653232b0637595b375b354b397838073b253653232b053b8637587b375b394b392b3b093b983b073b253653243b132b0))).map Grid.toRows)
private def box14881_15_gram57_run0 : Option (Grid 12) := box14881_15_gram57_run0Rows.map Grid.ofRows
private theorem box14881_15_gram57_run0_eq : (box14881_15_gram55_right.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b253653232b0637595b375b354b397838073b253653232b053b8637587b375b394b392b3b093b983b073b253653243b132b0)) = box14881_15_gram57_run0 := by decide +kernel

private def box14881_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram57_run0.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a9))).map Grid.toRows)
private def box14881_15_gram57_run32 : Option (Grid 12) := box14881_15_gram57_run32Rows.map Grid.ofRows
private theorem box14881_15_gram57_run32_eq : (box14881_15_gram57_run0.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a9)) = box14881_15_gram57_run32 := by decide +kernel

private def box14881_15_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram57_run32.bind (run row14881Orientation.signs 17 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a6))).map Grid.toRows)
private def box14881_15_gram57_run64 : Option (Grid 12) := box14881_15_gram57_run64Rows.map Grid.ofRows
private theorem box14881_15_gram57_run64_eq : (box14881_15_gram57_run32.bind (run row14881Orientation.signs 17 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a6)) = box14881_15_gram57_run64 := by decide +kernel

private theorem box14881_15_gram57_run : box14881_15_gram55_right.bind (run row14881Orientation.signs 81 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b253653232b0637595b375b354b397838073b253653232b053b8637587b375b394b392b3b093b983b073b253653243b132b0) = box14881_15_gram57_run64 :=
  run_from_eq row14881Orientation.signs 32 49 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b253653232b0637595b375b354b397838073b253653232b053b8637587b375b394b392b3b093b983b073b253653243b132b0 box14881_15_gram57_run0_eq (run_from_eq row14881Orientation.signs 32 17 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a9 box14881_15_gram57_run32_eq (box14881_15_gram57_run64_eq))

private def box14881_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram57_run64 0 0 1 11 (112771121098411) false).map Grid.toRows)
private def box14881_15_gram57_left : Option (Grid 12) := box14881_15_gram57_leftRows.map Grid.ofRows
private theorem box14881_15_gram57_left_eq : splitChild? row14881Orientation.signs box14881_15_gram57_run64 0 0 1 11 (112771121098411) false = box14881_15_gram57_left := by decide +kernel

private def box14881_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram57_run64 0 0 1 11 (112771121098411) true).map Grid.toRows)
private def box14881_15_gram57_right : Option (Grid 12) := box14881_15_gram57_rightRows.map Grid.ofRows
private theorem box14881_15_gram57_right_eq : splitChild? row14881Orientation.signs box14881_15_gram57_run64 0 0 1 11 (112771121098411) true = box14881_15_gram57_right := by decide +kernel

private def box14881_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram57_left.bind (run row14881Orientation.signs 32 0x643242b132b1b24143212130321042b964a996b794a64276b675637521b496a492b36453b25365322130321064a996b794a64276637521b4b6536453b253653232b0213064a996b794a6427672956375b65374536453b253653232b064a996b794a6637594b354b3b6536453653274b143b1b081))).map Grid.toRows)
private def box14881_15_gram58_run0 : Option (Grid 12) := box14881_15_gram58_run0Rows.map Grid.ofRows
private theorem box14881_15_gram58_run0_eq : (box14881_15_gram57_left.bind (run row14881Orientation.signs 32 0x643242b132b1b24143212130321042b964a996b794a64276b675637521b496a492b36453b25365322130321064a996b794a64276637521b4b6536453b253653232b0213064a996b794a6427672956375b65374536453b253653232b064a996b794a6637594b354b3b6536453653274b143b1b081)) = box14881_15_gram58_run0 := by decide +kernel

private def box14881_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram58_run0.bind (run row14881Orientation.signs 26 0x643242b132b1b24143212130321042b964a996b794a64276b675637521b496a492b36453b25365322130321064a996b794a64276))).map Grid.toRows)
private def box14881_15_gram58_run32 : Option (Grid 12) := box14881_15_gram58_run32Rows.map Grid.ofRows
private theorem box14881_15_gram58_run32_eq : (box14881_15_gram58_run0.bind (run row14881Orientation.signs 26 0x643242b132b1b24143212130321042b964a996b794a64276b675637521b496a492b36453b25365322130321064a996b794a64276)) = box14881_15_gram58_run32 := by decide +kernel

private theorem box14881_15_gram58_run : box14881_15_gram57_left.bind (run row14881Orientation.signs 58 0x643242b132b1b24143212130321042b964a996b794a64276b675637521b496a492b36453b25365322130321064a996b794a64276637521b4b6536453b253653232b0213064a996b794a6427672956375b65374536453b253653232b064a996b794a6637594b354b3b6536453653274b143b1b081) = box14881_15_gram58_run32 :=
  run_from_eq row14881Orientation.signs 32 26 0x643242b132b1b24143212130321042b964a996b794a64276b675637521b496a492b36453b25365322130321064a996b794a64276637521b4b6536453b253653232b0213064a996b794a6427672956375b65374536453b253653232b064a996b794a6637594b354b3b6536453653274b143b1b081 box14881_15_gram58_run0_eq (box14881_15_gram58_run32_eq)

def box14881_15_gram58 : Tree 12 := .close 58 0x643242b132b1b24143212130321042b964a996b794a64276b675637521b496a492b36453b25365322130321064a996b794a64276637521b4b6536453b253653232b0213064a996b794a6427672956375b65374536453b253653232b064a996b794a6637594b354b3b6536453653274b143b1b081
private theorem box14881_15_gram58_checked : box14881_15_gram58.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram58_run (by decide +kernel)

private def box14881_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram57_right.bind (run row14881Orientation.signs 32 0x94b794a6746596a494b374b354b3645343b2653274b1324064a996b794a642767295637596a4b65374536453b253653232b064a996b794a694b354b3b6536453653274b143b142b140b1b031))).map Grid.toRows)
private def box14881_15_gram59_run0 : Option (Grid 12) := box14881_15_gram59_run0Rows.map Grid.ofRows
private theorem box14881_15_gram59_run0_eq : (box14881_15_gram57_right.bind (run row14881Orientation.signs 32 0x94b794a6746596a494b374b354b3645343b2653274b1324064a996b794a642767295637596a4b65374536453b253653232b064a996b794a694b354b3b6536453653274b143b142b140b1b031)) = box14881_15_gram59_run0 := by decide +kernel

private def box14881_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram59_run0.bind (run row14881Orientation.signs 6 0x94b794a6746596a494b374b3))).map Grid.toRows)
private def box14881_15_gram59_run32 : Option (Grid 12) := box14881_15_gram59_run32Rows.map Grid.ofRows
private theorem box14881_15_gram59_run32_eq : (box14881_15_gram59_run0.bind (run row14881Orientation.signs 6 0x94b794a6746596a494b374b3)) = box14881_15_gram59_run32 := by decide +kernel

private theorem box14881_15_gram59_run : box14881_15_gram57_right.bind (run row14881Orientation.signs 38 0x94b794a6746596a494b374b354b3645343b2653274b1324064a996b794a642767295637596a4b65374536453b253653232b064a996b794a694b354b3b6536453653274b143b142b140b1b031) = box14881_15_gram59_run32 :=
  run_from_eq row14881Orientation.signs 32 6 0x94b794a6746596a494b374b354b3645343b2653274b1324064a996b794a642767295637596a4b65374536453b253653232b064a996b794a694b354b3b6536453653274b143b142b140b1b031 box14881_15_gram59_run0_eq (box14881_15_gram59_run32_eq)

def box14881_15_gram59 : Tree 12 := .close 38 0x94b794a6746596a494b374b354b3645343b2653274b1324064a996b794a642767295637596a4b65374536453b253653232b064a996b794a694b354b3b6536453653274b143b142b140b1b031
private theorem box14881_15_gram59_checked : box14881_15_gram59.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram59_run (by decide +kernel)

def box14881_15_gram57 : Tree 12 := .split 81 0x64a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453653264a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b253653232b0637595b375b354b397838073b253653232b053b8637587b375b394b392b3b093b983b073b253653243b132b0 1 11 (112771121098411) box14881_15_gram58 box14881_15_gram59
private theorem box14881_15_gram57_checked : box14881_15_gram57.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram57_run box14881_15_gram57_left_eq box14881_15_gram57_right_eq box14881_15_gram58_checked box14881_15_gram59_checked

def box14881_15_gram55 : Tree 12 := .split 28 0x637565326375653263756532637565326375653263756532637565326375653263756532637565326375653292b032b06375b253653232b0 3 11 (-81517527732242) box14881_15_gram56 box14881_15_gram57
private theorem box14881_15_gram55_checked : box14881_15_gram55.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram55_run box14881_15_gram55_left_eq box14881_15_gram55_right_eq box14881_15_gram56_checked box14881_15_gram57_checked

def box14881_15_gram51 : Tree 12 := .split 33 0x6375b253653232b06375659292b096b7b675b253659292b042b032b096b7b29592b0b29592b06397b29595b375b39783807353b8928587b395b392b3b093b983b073 1 11 (111035695257418) box14881_15_gram52 box14881_15_gram55
private theorem box14881_15_gram51_checked : box14881_15_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram51_run box14881_15_gram51_left_eq box14881_15_gram51_right_eq box14881_15_gram52_checked box14881_15_gram55_checked

def box14881_15_gram47 : Tree 12 := .split 2 0x54b151b3 3 11 (-83659096370889) box14881_15_gram48 box14881_15_gram51
private theorem box14881_15_gram47_checked : box14881_15_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram47_run box14881_15_gram47_left_eq box14881_15_gram47_right_eq box14881_15_gram48_checked box14881_15_gram51_checked

def box14881_15_gram43 : Tree 12 := .split 3 0x53b8b093b983 1 11 (107564843575432) box14881_15_gram44 box14881_15_gram47
theorem box14881_15_gram43_checked : box14881_15_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram43_run box14881_15_gram43_left_eq box14881_15_gram43_right_eq box14881_15_gram44_checked box14881_15_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
