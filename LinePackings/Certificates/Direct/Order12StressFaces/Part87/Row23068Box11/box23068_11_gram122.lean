module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11.Bounds

/-! # Gram checks for row 23068 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram76_right.bind (run row23068Orientation.signs 13 0xb18585b1b781b1857185875385b1b381b251b18585b181b5b185))).map Grid.toRows)
private def box23068_11_gram122_run0 : Option (Grid 12) := box23068_11_gram122_run0Rows.map Grid.ofRows
private theorem box23068_11_gram122_run0_eq : (box23068_11_gram76_right.bind (run row23068Orientation.signs 13 0xb18585b1b781b1857185875385b1b381b251b18585b181b5b185)) = box23068_11_gram122_run0 := by decide +kernel

private theorem box23068_11_gram122_run : box23068_11_gram76_right.bind (run row23068Orientation.signs 13 0xb18585b1b781b1857185875385b1b381b251b18585b181b5b185) = box23068_11_gram122_run0 :=
  box23068_11_gram122_run0_eq

private def box23068_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram122_run0 0 0 0 5 (186737609256080) false).map Grid.toRows)
private def box23068_11_gram122_left : Option (Grid 12) := box23068_11_gram122_leftRows.map Grid.ofRows
private theorem box23068_11_gram122_left_eq : splitChild? row23068Orientation.signs box23068_11_gram122_run0 0 0 0 5 (186737609256080) false = box23068_11_gram122_left := by decide +kernel

private def box23068_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram122_run0 0 0 0 5 (186737609256080) true).map Grid.toRows)
private def box23068_11_gram122_right : Option (Grid 12) := box23068_11_gram122_rightRows.map Grid.ofRows
private theorem box23068_11_gram122_right_eq : splitChild? row23068Orientation.signs box23068_11_gram122_run0 0 0 0 5 (186737609256080) true = box23068_11_gram122_right := by decide +kernel

private def box23068_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram122_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_11_gram123_run0 : Option (Grid 12) := box23068_11_gram123_run0Rows.map Grid.ofRows
private theorem box23068_11_gram123_run0_eq : (box23068_11_gram122_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_11_gram123_run0 := by decide +kernel

private theorem box23068_11_gram123_run : box23068_11_gram122_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_11_gram123_run0 :=
  box23068_11_gram123_run0_eq

def box23068_11_gram123 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_11_gram123_checked : box23068_11_gram123.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram122_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram123_run (by decide +kernel)

private def box23068_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram122_right.bind (run row23068Orientation.signs 2 0xb2535310))).map Grid.toRows)
private def box23068_11_gram124_run0 : Option (Grid 12) := box23068_11_gram124_run0Rows.map Grid.ofRows
private theorem box23068_11_gram124_run0_eq : (box23068_11_gram122_right.bind (run row23068Orientation.signs 2 0xb2535310)) = box23068_11_gram124_run0 := by decide +kernel

private theorem box23068_11_gram124_run : box23068_11_gram122_right.bind (run row23068Orientation.signs 2 0xb2535310) = box23068_11_gram124_run0 :=
  box23068_11_gram124_run0_eq

private def box23068_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram124_run0 0 0 0 5 (197479361638893) false).map Grid.toRows)
private def box23068_11_gram124_left : Option (Grid 12) := box23068_11_gram124_leftRows.map Grid.ofRows
private theorem box23068_11_gram124_left_eq : splitChild? row23068Orientation.signs box23068_11_gram124_run0 0 0 0 5 (197479361638893) false = box23068_11_gram124_left := by decide +kernel

private def box23068_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram124_run0 0 0 0 5 (197479361638893) true).map Grid.toRows)
private def box23068_11_gram124_right : Option (Grid 12) := box23068_11_gram124_rightRows.map Grid.ofRows
private theorem box23068_11_gram124_right_eq : splitChild? row23068Orientation.signs box23068_11_gram124_run0 0 0 0 5 (197479361638893) true = box23068_11_gram124_right := by decide +kernel

private def box23068_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram124_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_11_gram125_run0 : Option (Grid 12) := box23068_11_gram125_run0Rows.map Grid.ofRows
private theorem box23068_11_gram125_run0_eq : (box23068_11_gram124_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_11_gram125_run0 := by decide +kernel

private theorem box23068_11_gram125_run : box23068_11_gram124_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_11_gram125_run0 :=
  box23068_11_gram125_run0_eq

def box23068_11_gram125 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_11_gram125_checked : box23068_11_gram125.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram125_run (by decide +kernel)

private def box23068_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram124_right.bind (run row23068Orientation.signs 32 0x719474b1b751719474b1b751719474b171947532713274b132107194215371323210b7537453215354b191b0b960b4603210b7327532b351b051325021505310))).map Grid.toRows)
private def box23068_11_gram126_run0 : Option (Grid 12) := box23068_11_gram126_run0Rows.map Grid.ofRows
private theorem box23068_11_gram126_run0_eq : (box23068_11_gram124_right.bind (run row23068Orientation.signs 32 0x719474b1b751719474b1b751719474b171947532713274b132107194215371323210b7537453215354b191b0b960b4603210b7327532b351b051325021505310)) = box23068_11_gram126_run0 := by decide +kernel

private theorem box23068_11_gram126_run : box23068_11_gram124_right.bind (run row23068Orientation.signs 32 0x719474b1b751719474b1b751719474b171947532713274b132107194215371323210b7537453215354b191b0b960b4603210b7327532b351b051325021505310) = box23068_11_gram126_run0 :=
  box23068_11_gram126_run0_eq

private def box23068_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram126_run0 0 0 1 11 (119750623681615) false).map Grid.toRows)
private def box23068_11_gram126_left : Option (Grid 12) := box23068_11_gram126_leftRows.map Grid.ofRows
private theorem box23068_11_gram126_left_eq : splitChild? row23068Orientation.signs box23068_11_gram126_run0 0 0 1 11 (119750623681615) false = box23068_11_gram126_left := by decide +kernel

private def box23068_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_11_gram126_run0 0 0 1 11 (119750623681615) true).map Grid.toRows)
private def box23068_11_gram126_right : Option (Grid 12) := box23068_11_gram126_rightRows.map Grid.ofRows
private theorem box23068_11_gram126_right_eq : splitChild? row23068Orientation.signs box23068_11_gram126_run0 0 0 1 11 (119750623681615) true = box23068_11_gram126_right := by decide +kernel

private def box23068_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram126_left.bind (run row23068Orientation.signs 32 0x732171a8a174875374537532713254b14371435173214321b46042977194a18474b154b1b7814061b7518451435192b061b0b46061b571948753b25365b285b174b154b1b751b351b05191b0))).map Grid.toRows)
private def box23068_11_gram127_run0 : Option (Grid 12) := box23068_11_gram127_run0Rows.map Grid.ofRows
private theorem box23068_11_gram127_run0_eq : (box23068_11_gram126_left.bind (run row23068Orientation.signs 32 0x732171a8a174875374537532713254b14371435173214321b46042977194a18474b154b1b7814061b7518451435192b061b0b46061b571948753b25365b285b174b154b1b751b351b05191b0)) = box23068_11_gram127_run0 := by decide +kernel

private def box23068_11_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram127_run0.bind (run row23068Orientation.signs 6 0x732171a8a174875374537532))).map Grid.toRows)
private def box23068_11_gram127_run32 : Option (Grid 12) := box23068_11_gram127_run32Rows.map Grid.ofRows
private theorem box23068_11_gram127_run32_eq : (box23068_11_gram127_run0.bind (run row23068Orientation.signs 6 0x732171a8a174875374537532)) = box23068_11_gram127_run32 := by decide +kernel

private theorem box23068_11_gram127_run : box23068_11_gram126_left.bind (run row23068Orientation.signs 38 0x732171a8a174875374537532713254b14371435173214321b46042977194a18474b154b1b7814061b7518451435192b061b0b46061b571948753b25365b285b174b154b1b751b351b05191b0) = box23068_11_gram127_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0x732171a8a174875374537532713254b14371435173214321b46042977194a18474b154b1b7814061b7518451435192b061b0b46061b571948753b25365b285b174b154b1b751b351b05191b0 box23068_11_gram127_run0_eq (box23068_11_gram127_run32_eq)

def box23068_11_gram127 : Tree 12 := .close 38 0x732171a8a174875374537532713254b14371435173214321b46042977194a18474b154b1b7814061b7518451435192b061b0b46061b571948753b25365b285b174b154b1b751b351b05191b0
private theorem box23068_11_gram127_checked : box23068_11_gram127.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram126_left = true :=
  Tree.checkToFrom_close_eq box23068_11_gram127_run (by decide +kernel)

private def box23068_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_11_gram126_right.bind (run row23068Orientation.signs 3 0x853181b585b1))).map Grid.toRows)
private def box23068_11_gram128_run0 : Option (Grid 12) := box23068_11_gram128_run0Rows.map Grid.ofRows
private theorem box23068_11_gram128_run0_eq : (box23068_11_gram126_right.bind (run row23068Orientation.signs 3 0x853181b585b1)) = box23068_11_gram128_run0 := by decide +kernel

private theorem box23068_11_gram128_run : box23068_11_gram126_right.bind (run row23068Orientation.signs 3 0x853181b585b1) = box23068_11_gram128_run0 :=
  box23068_11_gram128_run0_eq

def box23068_11_gram128 : Tree 12 := .close 3 0x853181b585b1
private theorem box23068_11_gram128_checked : box23068_11_gram128.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram126_right = true :=
  Tree.checkToFrom_close_eq box23068_11_gram128_run (by decide +kernel)

def box23068_11_gram126 : Tree 12 := .split 32 0x719474b1b751719474b1b751719474b171947532713274b132107194215371323210b7537453215354b191b0b960b4603210b7327532b351b051325021505310 1 11 (119750623681615) box23068_11_gram127 box23068_11_gram128
private theorem box23068_11_gram126_checked : box23068_11_gram126.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram124_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram126_run box23068_11_gram126_left_eq box23068_11_gram126_right_eq box23068_11_gram127_checked box23068_11_gram128_checked

def box23068_11_gram124 : Tree 12 := .split 2 0xb2535310 0 5 (197479361638893) box23068_11_gram125 box23068_11_gram126
private theorem box23068_11_gram124_checked : box23068_11_gram124.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram122_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram124_run box23068_11_gram124_left_eq box23068_11_gram124_right_eq box23068_11_gram125_checked box23068_11_gram126_checked

def box23068_11_gram122 : Tree 12 := .split 13 0xb18585b1b781b1857185875385b1b381b251b18585b181b5b185 0 5 (186737609256080) box23068_11_gram123 box23068_11_gram124
theorem box23068_11_gram122_checked : box23068_11_gram122.checkToFrom row23068Orientation.signs (fun _ => false) box23068_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box23068_11_gram122_run box23068_11_gram122_left_eq box23068_11_gram122_right_eq box23068_11_gram123_checked box23068_11_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
