module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

/-! # Gram checks for row 8291 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8291_15_gram1_run : box8291_15_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_15_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_15_gram0_left

private def box8291_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram0_left 0 0 0 4 (82942609420366) false).map Grid.toRows)
private def box8291_15_gram1_left : Option (Grid 12) := box8291_15_gram1_leftRows.map Grid.ofRows
private theorem box8291_15_gram1_left_eq : splitChild? row8291Orientation.signs box8291_15_gram0_left 0 0 0 4 (82942609420366) false = box8291_15_gram1_left := by decide +kernel

private def box8291_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram0_left 0 0 0 4 (82942609420366) true).map Grid.toRows)
private def box8291_15_gram1_right : Option (Grid 12) := box8291_15_gram1_rightRows.map Grid.ofRows
private theorem box8291_15_gram1_right_eq : splitChild? row8291Orientation.signs box8291_15_gram0_left 0 0 0 4 (82942609420366) true = box8291_15_gram1_right := by decide +kernel

private def box8291_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram1_left.bind (run row8291Orientation.signs 3 0x904180412140))).map Grid.toRows)
private def box8291_15_gram2_run0 : Option (Grid 12) := box8291_15_gram2_run0Rows.map Grid.ofRows
private theorem box8291_15_gram2_run0_eq : (box8291_15_gram1_left.bind (run row8291Orientation.signs 3 0x904180412140)) = box8291_15_gram2_run0 := by decide +kernel

private theorem box8291_15_gram2_run : box8291_15_gram1_left.bind (run row8291Orientation.signs 3 0x904180412140) = box8291_15_gram2_run0 :=
  box8291_15_gram2_run0_eq

private def box8291_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram2_run0 0 0 0 6 (72610256770087) false).map Grid.toRows)
private def box8291_15_gram2_left : Option (Grid 12) := box8291_15_gram2_leftRows.map Grid.ofRows
private theorem box8291_15_gram2_left_eq : splitChild? row8291Orientation.signs box8291_15_gram2_run0 0 0 0 6 (72610256770087) false = box8291_15_gram2_left := by decide +kernel

private def box8291_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram2_run0 0 0 0 6 (72610256770087) true).map Grid.toRows)
private def box8291_15_gram2_right : Option (Grid 12) := box8291_15_gram2_rightRows.map Grid.ofRows
private theorem box8291_15_gram2_right_eq : splitChild? row8291Orientation.signs box8291_15_gram2_run0 0 0 0 6 (72610256770087) true = box8291_15_gram2_right := by decide +kernel

private def box8291_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram2_left.bind (run row8291Orientation.signs 13 0x3180834083204310321080a640a62196a0649260a09690649062))).map Grid.toRows)
private def box8291_15_gram3_run0 : Option (Grid 12) := box8291_15_gram3_run0Rows.map Grid.ofRows
private theorem box8291_15_gram3_run0_eq : (box8291_15_gram2_left.bind (run row8291Orientation.signs 13 0x3180834083204310321080a640a62196a0649260a09690649062)) = box8291_15_gram3_run0 := by decide +kernel

private theorem box8291_15_gram3_run : box8291_15_gram2_left.bind (run row8291Orientation.signs 13 0x3180834083204310321080a640a62196a0649260a09690649062) = box8291_15_gram3_run0 :=
  box8291_15_gram3_run0_eq

def box8291_15_gram3 : Tree 12 := .close 13 0x3180834083204310321080a640a62196a0649260a09690649062
private theorem box8291_15_gram3_checked : box8291_15_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram3_run (by decide +kernel)

private def box8291_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062))).map Grid.toRows)
private def box8291_15_gram4_run0 : Option (Grid 12) := box8291_15_gram4_run0Rows.map Grid.ofRows
private theorem box8291_15_gram4_run0_eq : (box8291_15_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062)) = box8291_15_gram4_run0 := by decide +kernel

private theorem box8291_15_gram4_run : box8291_15_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062) = box8291_15_gram4_run0 :=
  box8291_15_gram4_run0_eq

private def box8291_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram4_run0 0 0 0 4 (56409490686984) false).map Grid.toRows)
private def box8291_15_gram4_left : Option (Grid 12) := box8291_15_gram4_leftRows.map Grid.ofRows
private theorem box8291_15_gram4_left_eq : splitChild? row8291Orientation.signs box8291_15_gram4_run0 0 0 0 4 (56409490686984) false = box8291_15_gram4_left := by decide +kernel

private def box8291_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram4_run0 0 0 0 4 (56409490686984) true).map Grid.toRows)
private def box8291_15_gram4_right : Option (Grid 12) := box8291_15_gram4_rightRows.map Grid.ofRows
private theorem box8291_15_gram4_right_eq : splitChild? row8291Orientation.signs box8291_15_gram4_run0 0 0 0 4 (56409490686984) true = box8291_15_gram4_right := by decide +kernel

private def box8291_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram4_left.bind (run row8291Orientation.signs 32 0x7430431040766074706470317640713074b87031713087a97064a76076407083703171307064834087a976a976a483a0a740a340a32083a680a6a064a3617031a321a3206320a08480647143804132404310))).map Grid.toRows)
private def box8291_15_gram5_run0 : Option (Grid 12) := box8291_15_gram5_run0Rows.map Grid.ofRows
private theorem box8291_15_gram5_run0_eq : (box8291_15_gram4_left.bind (run row8291Orientation.signs 32 0x7430431040766074706470317640713074b87031713087a97064a76076407083703171307064834087a976a976a483a0a740a340a32083a680a6a064a3617031a321a3206320a08480647143804132404310)) = box8291_15_gram5_run0 := by decide +kernel

private def box8291_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram5_run0.bind (run row8291Orientation.signs 9 0x7430431040766074706470317640713074b8))).map Grid.toRows)
private def box8291_15_gram5_run32 : Option (Grid 12) := box8291_15_gram5_run32Rows.map Grid.ofRows
private theorem box8291_15_gram5_run32_eq : (box8291_15_gram5_run0.bind (run row8291Orientation.signs 9 0x7430431040766074706470317640713074b8)) = box8291_15_gram5_run32 := by decide +kernel

private theorem box8291_15_gram5_run : box8291_15_gram4_left.bind (run row8291Orientation.signs 41 0x7430431040766074706470317640713074b87031713087a97064a76076407083703171307064834087a976a976a483a0a740a340a32083a680a6a064a3617031a321a3206320a08480647143804132404310) = box8291_15_gram5_run32 :=
  run_from_eq row8291Orientation.signs 32 9 0x7430431040766074706470317640713074b87031713087a97064a76076407083703171307064834087a976a976a483a0a740a340a32083a680a6a064a3617031a321a3206320a08480647143804132404310 box8291_15_gram5_run0_eq (box8291_15_gram5_run32_eq)

def box8291_15_gram5 : Tree 12 := .close 41 0x7430431040766074706470317640713074b87031713087a97064a76076407083703171307064834087a976a976a483a0a740a340a32083a680a6a064a3617031a321a3206320a08480647143804132404310
private theorem box8291_15_gram5_checked : box8291_15_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram5_run (by decide +kernel)

private def box8291_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram4_right.bind (run row8291Orientation.signs 6 0x829192616341324021404310))).map Grid.toRows)
private def box8291_15_gram6_run0 : Option (Grid 12) := box8291_15_gram6_run0Rows.map Grid.ofRows
private theorem box8291_15_gram6_run0_eq : (box8291_15_gram4_right.bind (run row8291Orientation.signs 6 0x829192616341324021404310)) = box8291_15_gram6_run0 := by decide +kernel

private theorem box8291_15_gram6_run : box8291_15_gram4_right.bind (run row8291Orientation.signs 6 0x829192616341324021404310) = box8291_15_gram6_run0 :=
  box8291_15_gram6_run0_eq

private def box8291_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram6_run0 0 0 0 6 (93977199178329) false).map Grid.toRows)
private def box8291_15_gram6_left : Option (Grid 12) := box8291_15_gram6_leftRows.map Grid.ofRows
private theorem box8291_15_gram6_left_eq : splitChild? row8291Orientation.signs box8291_15_gram6_run0 0 0 0 6 (93977199178329) false = box8291_15_gram6_left := by decide +kernel

private def box8291_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram6_run0 0 0 0 6 (93977199178329) true).map Grid.toRows)
private def box8291_15_gram6_right : Option (Grid 12) := box8291_15_gram6_rightRows.map Grid.ofRows
private theorem box8291_15_gram6_right_eq : splitChild? row8291Orientation.signs box8291_15_gram6_run0 0 0 0 6 (93977199178329) true = box8291_15_gram6_right := by decide +kernel

private def box8291_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram6_left.bind (run row8291Orientation.signs 4 0x4031436063206310))).map Grid.toRows)
private def box8291_15_gram7_run0 : Option (Grid 12) := box8291_15_gram7_run0Rows.map Grid.ofRows
private theorem box8291_15_gram7_run0_eq : (box8291_15_gram6_left.bind (run row8291Orientation.signs 4 0x4031436063206310)) = box8291_15_gram7_run0 := by decide +kernel

private theorem box8291_15_gram7_run : box8291_15_gram6_left.bind (run row8291Orientation.signs 4 0x4031436063206310) = box8291_15_gram7_run0 :=
  box8291_15_gram7_run0_eq

def box8291_15_gram7 : Tree 12 := .close 4 0x4031436063206310
private theorem box8291_15_gram7_checked : box8291_15_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram7_run (by decide +kernel)

private def box8291_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram6_right.bind (run row8291Orientation.signs 1 0x8062))).map Grid.toRows)
private def box8291_15_gram8_run0 : Option (Grid 12) := box8291_15_gram8_run0Rows.map Grid.ofRows
private theorem box8291_15_gram8_run0_eq : (box8291_15_gram6_right.bind (run row8291Orientation.signs 1 0x8062)) = box8291_15_gram8_run0 := by decide +kernel

private theorem box8291_15_gram8_run : box8291_15_gram6_right.bind (run row8291Orientation.signs 1 0x8062) = box8291_15_gram8_run0 :=
  box8291_15_gram8_run0_eq

private def box8291_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram8_run0 0 0 0 4 (69676050053675) false).map Grid.toRows)
private def box8291_15_gram8_left : Option (Grid 12) := box8291_15_gram8_leftRows.map Grid.ofRows
private theorem box8291_15_gram8_left_eq : splitChild? row8291Orientation.signs box8291_15_gram8_run0 0 0 0 4 (69676050053675) false = box8291_15_gram8_left := by decide +kernel

private def box8291_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram8_run0 0 0 0 4 (69676050053675) true).map Grid.toRows)
private def box8291_15_gram8_right : Option (Grid 12) := box8291_15_gram8_rightRows.map Grid.ofRows
private theorem box8291_15_gram8_right_eq : splitChild? row8291Orientation.signs box8291_15_gram8_run0 0 0 0 4 (69676050053675) true = box8291_15_gram8_right := by decide +kernel

private def box8291_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram8_left.bind (run row8291Orientation.signs 9 0x634063206310608480646341804132404310))).map Grid.toRows)
private def box8291_15_gram9_run0 : Option (Grid 12) := box8291_15_gram9_run0Rows.map Grid.ofRows
private theorem box8291_15_gram9_run0_eq : (box8291_15_gram8_left.bind (run row8291Orientation.signs 9 0x634063206310608480646341804132404310)) = box8291_15_gram9_run0 := by decide +kernel

private theorem box8291_15_gram9_run : box8291_15_gram8_left.bind (run row8291Orientation.signs 9 0x634063206310608480646341804132404310) = box8291_15_gram9_run0 :=
  box8291_15_gram9_run0_eq

def box8291_15_gram9 : Tree 12 := .close 9 0x634063206310608480646341804132404310
private theorem box8291_15_gram9_checked : box8291_15_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram9_run (by decide +kernel)

private def box8291_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram8_right.bind (run row8291Orientation.signs 32 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286829450749064b243b04354a250a2904292613240214087a9b487b387a28642a591a4a094a764a1647690754083406130632087a98296a2868294a76454a250a290425042926176903240214061306320b097829642a5a094904292613240214083a6a28642a5a36463108296a286908682949084704392616341804121404310))).map Grid.toRows)
private def box8291_15_gram10_run0 : Option (Grid 12) := box8291_15_gram10_run0Rows.map Grid.ofRows
private theorem box8291_15_gram10_run0_eq : (box8291_15_gram8_right.bind (run row8291Orientation.signs 32 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286829450749064b243b04354a250a2904292613240214087a9b487b387a28642a591a4a094a764a1647690754083406130632087a98296a2868294a76454a250a290425042926176903240214061306320b097829642a5a094904292613240214083a6a28642a5a36463108296a286908682949084704392616341804121404310)) = box8291_15_gram10_run0 := by decide +kernel

private def box8291_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram10_run0.bind (run row8291Orientation.signs 32 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286829450749064b243b04354a250a2904292613240214087a9b487b387a28642a591a4a094a764a1647690754083406130632087a98296a2868294a76454a250a2))).map Grid.toRows)
private def box8291_15_gram10_run32 : Option (Grid 12) := box8291_15_gram10_run32Rows.map Grid.ofRows
private theorem box8291_15_gram10_run32_eq : (box8291_15_gram10_run0.bind (run row8291Orientation.signs 32 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286829450749064b243b04354a250a2904292613240214087a9b487b387a28642a591a4a094a764a1647690754083406130632087a98296a2868294a76454a250a2)) = box8291_15_gram10_run32 := by decide +kernel

private def box8291_15_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram10_run32.bind (run row8291Orientation.signs 25 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286))).map Grid.toRows)
private def box8291_15_gram10_run64 : Option (Grid 12) := box8291_15_gram10_run64Rows.map Grid.ofRows
private theorem box8291_15_gram10_run64_eq : (box8291_15_gram10_run32.bind (run row8291Orientation.signs 25 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286)) = box8291_15_gram10_run64 := by decide +kernel

private theorem box8291_15_gram10_run : box8291_15_gram8_right.bind (run row8291Orientation.signs 89 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286829450749064b243b04354a250a2904292613240214087a9b487b387a28642a591a4a094a764a1647690754083406130632087a98296a2868294a76454a250a290425042926176903240214061306320b097829642a5a094904292613240214083a6a28642a5a36463108296a286908682949084704392616341804121404310) = box8291_15_gram10_run64 :=
  run_from_eq row8291Orientation.signs 32 57 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286829450749064b243b04354a250a2904292613240214087a9b487b387a28642a591a4a094a764a1647690754083406130632087a98296a2868294a76454a250a290425042926176903240214061306320b097829642a5a094904292613240214083a6a28642a5a36463108296a286908682949084704392616341804121404310 box8291_15_gram10_run0_eq (run_from_eq row8291Orientation.signs 32 25 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286829450749064b243b04354a250a2904292613240214087a9b487b387a28642a591a4a094a764a1647690754083406130632087a98296a2868294a76454a250a2 box8291_15_gram10_run32_eq (box8291_15_gram10_run64_eq))

def box8291_15_gram10 : Tree 12 := .close 89 0x21a6a286a2b5b2a58294a164b243b342b480826032402140b387b087ba8642a561848064b0528790b6808140b0878096a286829450749064b243b04354a250a2904292613240214087a9b487b387a28642a591a4a094a764a1647690754083406130632087a98296a2868294a76454a250a290425042926176903240214061306320b097829642a5a094904292613240214083a6a28642a5a36463108296a286908682949084704392616341804121404310
private theorem box8291_15_gram10_checked : box8291_15_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram10_run (by decide +kernel)

def box8291_15_gram8 : Tree 12 := .split 1 0x8062 0 4 (69676050053675) box8291_15_gram9 box8291_15_gram10
private theorem box8291_15_gram8_checked : box8291_15_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram8_run box8291_15_gram8_left_eq box8291_15_gram8_right_eq box8291_15_gram9_checked box8291_15_gram10_checked

def box8291_15_gram6 : Tree 12 := .split 6 0x829192616341324021404310 0 6 (93977199178329) box8291_15_gram7 box8291_15_gram8
private theorem box8291_15_gram6_checked : box8291_15_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram6_run box8291_15_gram6_left_eq box8291_15_gram6_right_eq box8291_15_gram7_checked box8291_15_gram8_checked

def box8291_15_gram4 : Tree 12 := .split 2 0x80a68062 0 4 (56409490686984) box8291_15_gram5 box8291_15_gram6
private theorem box8291_15_gram4_checked : box8291_15_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram4_run box8291_15_gram4_left_eq box8291_15_gram4_right_eq box8291_15_gram5_checked box8291_15_gram6_checked

def box8291_15_gram2 : Tree 12 := .split 3 0x904180412140 0 6 (72610256770087) box8291_15_gram3 box8291_15_gram4
private theorem box8291_15_gram2_checked : box8291_15_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram2_run box8291_15_gram2_left_eq box8291_15_gram2_right_eq box8291_15_gram3_checked box8291_15_gram4_checked

private def box8291_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram1_right.bind (run row8291Orientation.signs 15 0x21406341403143104031431090a4403143107031403143107143a0414021))).map Grid.toRows)
private def box8291_15_gram11_run0 : Option (Grid 12) := box8291_15_gram11_run0Rows.map Grid.ofRows
private theorem box8291_15_gram11_run0_eq : (box8291_15_gram1_right.bind (run row8291Orientation.signs 15 0x21406341403143104031431090a4403143107031403143107143a0414021)) = box8291_15_gram11_run0 := by decide +kernel

private theorem box8291_15_gram11_run : box8291_15_gram1_right.bind (run row8291Orientation.signs 15 0x21406341403143104031431090a4403143107031403143107143a0414021) = box8291_15_gram11_run0 :=
  box8291_15_gram11_run0_eq

private def box8291_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram11_run0 0 0 0 6 (72610256770087) false).map Grid.toRows)
private def box8291_15_gram11_left : Option (Grid 12) := box8291_15_gram11_leftRows.map Grid.ofRows
private theorem box8291_15_gram11_left_eq : splitChild? row8291Orientation.signs box8291_15_gram11_run0 0 0 0 6 (72610256770087) false = box8291_15_gram11_left := by decide +kernel

private def box8291_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram11_run0 0 0 0 6 (72610256770087) true).map Grid.toRows)
private def box8291_15_gram11_right : Option (Grid 12) := box8291_15_gram11_rightRows.map Grid.ofRows
private theorem box8291_15_gram11_right_eq : splitChild? row8291Orientation.signs box8291_15_gram11_run0 0 0 0 6 (72610256770087) true = box8291_15_gram11_right := by decide +kernel

private def box8291_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram11_left.bind (run row8291Orientation.signs 8 0x90649061406160416130632063103210))).map Grid.toRows)
private def box8291_15_gram12_run0 : Option (Grid 12) := box8291_15_gram12_run0Rows.map Grid.ofRows
private theorem box8291_15_gram12_run0_eq : (box8291_15_gram11_left.bind (run row8291Orientation.signs 8 0x90649061406160416130632063103210)) = box8291_15_gram12_run0 := by decide +kernel

private theorem box8291_15_gram12_run : box8291_15_gram11_left.bind (run row8291Orientation.signs 8 0x90649061406160416130632063103210) = box8291_15_gram12_run0 :=
  box8291_15_gram12_run0_eq

def box8291_15_gram12 : Tree 12 := .close 8 0x90649061406160416130632063103210
private theorem box8291_15_gram12_checked : box8291_15_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram12_run (by decide +kernel)

private def box8291_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram11_right.bind (run row8291Orientation.signs 5 0x71437043a34180414310))).map Grid.toRows)
private def box8291_15_gram13_run0 : Option (Grid 12) := box8291_15_gram13_run0Rows.map Grid.ofRows
private theorem box8291_15_gram13_run0_eq : (box8291_15_gram11_right.bind (run row8291Orientation.signs 5 0x71437043a34180414310)) = box8291_15_gram13_run0 := by decide +kernel

private theorem box8291_15_gram13_run : box8291_15_gram11_right.bind (run row8291Orientation.signs 5 0x71437043a34180414310) = box8291_15_gram13_run0 :=
  box8291_15_gram13_run0_eq

private def box8291_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram13_run0 0 0 0 6 (93977199178329) false).map Grid.toRows)
private def box8291_15_gram13_left : Option (Grid 12) := box8291_15_gram13_leftRows.map Grid.ofRows
private theorem box8291_15_gram13_left_eq : splitChild? row8291Orientation.signs box8291_15_gram13_run0 0 0 0 6 (93977199178329) false = box8291_15_gram13_left := by decide +kernel

private def box8291_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram13_run0 0 0 0 6 (93977199178329) true).map Grid.toRows)
private def box8291_15_gram13_right : Option (Grid 12) := box8291_15_gram13_rightRows.map Grid.ofRows
private theorem box8291_15_gram13_right_eq : splitChild? row8291Orientation.signs box8291_15_gram13_run0 0 0 0 6 (93977199178329) true = box8291_15_gram13_right := by decide +kernel

private def box8291_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram13_left.bind (run row8291Orientation.signs 32 0x95a885b795a685a695a454a2952175216521879072907190a28642a582947063724351a2514290427691a286428642a591a48294a16454a290617290719061302130632032108296a28642a582949073706376919261906193212130632032108296a28642a591a4a164926161302130632032108296a286829492617690613021306320321080a6326021606310))).map Grid.toRows)
private def box8291_15_gram14_run0 : Option (Grid 12) := box8291_15_gram14_run0Rows.map Grid.ofRows
private theorem box8291_15_gram14_run0_eq : (box8291_15_gram13_left.bind (run row8291Orientation.signs 32 0x95a885b795a685a695a454a2952175216521879072907190a28642a582947063724351a2514290427691a286428642a591a48294a16454a290617290719061302130632032108296a28642a582949073706376919261906193212130632032108296a28642a591a4a164926161302130632032108296a286829492617690613021306320321080a6326021606310)) = box8291_15_gram14_run0 := by decide +kernel

private def box8291_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram14_run0.bind (run row8291Orientation.signs 32 0x95a885b795a685a695a454a2952175216521879072907190a28642a582947063724351a2514290427691a286428642a591a48294a16454a290617290719061302130632032108296a28642a58294))).map Grid.toRows)
private def box8291_15_gram14_run32 : Option (Grid 12) := box8291_15_gram14_run32Rows.map Grid.ofRows
private theorem box8291_15_gram14_run32_eq : (box8291_15_gram14_run0.bind (run row8291Orientation.signs 32 0x95a885b795a685a695a454a2952175216521879072907190a28642a582947063724351a2514290427691a286428642a591a48294a16454a290617290719061302130632032108296a28642a58294)) = box8291_15_gram14_run32 := by decide +kernel

private def box8291_15_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram14_run32.bind (run row8291Orientation.signs 7 0x95a885b795a685a695a454a29521))).map Grid.toRows)
private def box8291_15_gram14_run64 : Option (Grid 12) := box8291_15_gram14_run64Rows.map Grid.ofRows
private theorem box8291_15_gram14_run64_eq : (box8291_15_gram14_run32.bind (run row8291Orientation.signs 7 0x95a885b795a685a695a454a29521)) = box8291_15_gram14_run64 := by decide +kernel

private theorem box8291_15_gram14_run : box8291_15_gram13_left.bind (run row8291Orientation.signs 71 0x95a885b795a685a695a454a2952175216521879072907190a28642a582947063724351a2514290427691a286428642a591a48294a16454a290617290719061302130632032108296a28642a582949073706376919261906193212130632032108296a28642a591a4a164926161302130632032108296a286829492617690613021306320321080a6326021606310) = box8291_15_gram14_run64 :=
  run_from_eq row8291Orientation.signs 32 39 0x95a885b795a685a695a454a2952175216521879072907190a28642a582947063724351a2514290427691a286428642a591a48294a16454a290617290719061302130632032108296a28642a582949073706376919261906193212130632032108296a28642a591a4a164926161302130632032108296a286829492617690613021306320321080a6326021606310 box8291_15_gram14_run0_eq (run_from_eq row8291Orientation.signs 32 7 0x95a885b795a685a695a454a2952175216521879072907190a28642a582947063724351a2514290427691a286428642a591a48294a16454a290617290719061302130632032108296a28642a58294 box8291_15_gram14_run32_eq (box8291_15_gram14_run64_eq))

def box8291_15_gram14 : Tree 12 := .close 71 0x95a885b795a685a695a454a2952175216521879072907190a28642a582947063724351a2514290427691a286428642a591a48294a16454a290617290719061302130632032108296a28642a582949073706376919261906193212130632032108296a28642a591a4a164926161302130632032108296a286829492617690613021306320321080a6326021606310
private theorem box8291_15_gram14_checked : box8291_15_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram14_run (by decide +kernel)

private theorem box8291_15_gram15_run : box8291_15_gram13_right.bind (run row8291Orientation.signs 0 0x0) = box8291_15_gram13_right :=
  run_from_zero row8291Orientation.signs 0 box8291_15_gram13_right

private def box8291_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram13_right 0 0 0 4 (98967001153964) false).map Grid.toRows)
private def box8291_15_gram15_left : Option (Grid 12) := box8291_15_gram15_leftRows.map Grid.ofRows
private theorem box8291_15_gram15_left_eq : splitChild? row8291Orientation.signs box8291_15_gram13_right 0 0 0 4 (98967001153964) false = box8291_15_gram15_left := by decide +kernel

private def box8291_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram13_right 0 0 0 4 (98967001153964) true).map Grid.toRows)
private def box8291_15_gram15_right : Option (Grid 12) := box8291_15_gram15_rightRows.map Grid.ofRows
private theorem box8291_15_gram15_right_eq : splitChild? row8291Orientation.signs box8291_15_gram13_right 0 0 0 4 (98967001153964) true = box8291_15_gram15_right := by decide +kernel

private def box8291_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram15_left.bind (run row8291Orientation.signs 32 0xb387a28642a5829454a250a290428790834032408296a28642a58294806290425042926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a5829492612140a28642a582948296a28642a5926121408296a28642a5829492612140a28642a58296a2868294908470439261804121404310))).map Grid.toRows)
private def box8291_15_gram16_run0 : Option (Grid 12) := box8291_15_gram16_run0Rows.map Grid.ofRows
private theorem box8291_15_gram16_run0_eq : (box8291_15_gram15_left.bind (run row8291Orientation.signs 32 0xb387a28642a5829454a250a290428790834032408296a28642a58294806290425042926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a5829492612140a28642a582948296a28642a5926121408296a28642a5829492612140a28642a58296a2868294908470439261804121404310)) = box8291_15_gram16_run0 := by decide +kernel

private def box8291_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram16_run0.bind (run row8291Orientation.signs 32 0xb387a28642a5829454a250a290428790834032408296a28642a58294806290425042926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a582949261))).map Grid.toRows)
private def box8291_15_gram16_run32 : Option (Grid 12) := box8291_15_gram16_run32Rows.map Grid.ofRows
private theorem box8291_15_gram16_run32_eq : (box8291_15_gram16_run0.bind (run row8291Orientation.signs 32 0xb387a28642a5829454a250a290428790834032408296a28642a58294806290425042926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a582949261)) = box8291_15_gram16_run32 := by decide +kernel

private def box8291_15_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram16_run32.bind (run row8291Orientation.signs 10 0xb387a28642a5829454a250a29042879083403240))).map Grid.toRows)
private def box8291_15_gram16_run64 : Option (Grid 12) := box8291_15_gram16_run64Rows.map Grid.ofRows
private theorem box8291_15_gram16_run64_eq : (box8291_15_gram16_run32.bind (run row8291Orientation.signs 10 0xb387a28642a5829454a250a29042879083403240)) = box8291_15_gram16_run64 := by decide +kernel

private theorem box8291_15_gram16_run : box8291_15_gram15_left.bind (run row8291Orientation.signs 74 0xb387a28642a5829454a250a290428790834032408296a28642a58294806290425042926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a5829492612140a28642a582948296a28642a5926121408296a28642a5829492612140a28642a58296a2868294908470439261804121404310) = box8291_15_gram16_run64 :=
  run_from_eq row8291Orientation.signs 32 42 0xb387a28642a5829454a250a290428790834032408296a28642a58294806290425042926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a5829492612140a28642a582948296a28642a5926121408296a28642a5829492612140a28642a58296a2868294908470439261804121404310 box8291_15_gram16_run0_eq (run_from_eq row8291Orientation.signs 32 10 0xb387a28642a5829454a250a290428790834032408296a28642a58294806290425042926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a582949261 box8291_15_gram16_run32_eq (box8291_15_gram16_run64_eq))

private def box8291_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram16_run64 0 0 0 6 (104660670382450) false).map Grid.toRows)
private def box8291_15_gram16_left : Option (Grid 12) := box8291_15_gram16_leftRows.map Grid.ofRows
private theorem box8291_15_gram16_left_eq : splitChild? row8291Orientation.signs box8291_15_gram16_run64 0 0 0 6 (104660670382450) false = box8291_15_gram16_left := by decide +kernel

private def box8291_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram16_run64 0 0 0 6 (104660670382450) true).map Grid.toRows)
private def box8291_15_gram16_right : Option (Grid 12) := box8291_15_gram16_rightRows.map Grid.ofRows
private theorem box8291_15_gram16_right_eq : splitChild? row8291Orientation.signs box8291_15_gram16_run64 0 0 0 6 (104660670382450) true = box8291_15_gram16_right := by decide +kernel

private def box8291_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram16_left.bind (run row8291Orientation.signs 32 0x329792a6a2b572b5b2a5ba83b243a34293429261b48083403240613021306320b387b0878096a28642a591a48294a164b483b052904292618790754083403240613021306320b38783a6a28642a591a482945074a364a164b073b24354a250a2806290429261906182603260216075403240613063206310))).map Grid.toRows)
private def box8291_15_gram17_run0 : Option (Grid 12) := box8291_15_gram17_run0Rows.map Grid.ofRows
private theorem box8291_15_gram17_run0_eq : (box8291_15_gram16_left.bind (run row8291Orientation.signs 32 0x329792a6a2b572b5b2a5ba83b243a34293429261b48083403240613021306320b387b0878096a28642a591a48294a164b483b052904292618790754083403240613021306320b38783a6a28642a591a482945074a364a164b073b24354a250a2806290429261906182603260216075403240613063206310)) = box8291_15_gram17_run0 := by decide +kernel

private def box8291_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram17_run0.bind (run row8291Orientation.signs 28 0x329792a6a2b572b5b2a5ba83b243a34293429261b48083403240613021306320b387b0878096a28642a591a48294a164b483b05290429261))).map Grid.toRows)
private def box8291_15_gram17_run32 : Option (Grid 12) := box8291_15_gram17_run32Rows.map Grid.ofRows
private theorem box8291_15_gram17_run32_eq : (box8291_15_gram17_run0.bind (run row8291Orientation.signs 28 0x329792a6a2b572b5b2a5ba83b243a34293429261b48083403240613021306320b387b0878096a28642a591a48294a164b483b05290429261)) = box8291_15_gram17_run32 := by decide +kernel

private theorem box8291_15_gram17_run : box8291_15_gram16_left.bind (run row8291Orientation.signs 60 0x329792a6a2b572b5b2a5ba83b243a34293429261b48083403240613021306320b387b0878096a28642a591a48294a164b483b052904292618790754083403240613021306320b38783a6a28642a591a482945074a364a164b073b24354a250a2806290429261906182603260216075403240613063206310) = box8291_15_gram17_run32 :=
  run_from_eq row8291Orientation.signs 32 28 0x329792a6a2b572b5b2a5ba83b243a34293429261b48083403240613021306320b387b0878096a28642a591a48294a164b483b052904292618790754083403240613021306320b38783a6a28642a591a482945074a364a164b073b24354a250a2806290429261906182603260216075403240613063206310 box8291_15_gram17_run0_eq (box8291_15_gram17_run32_eq)

def box8291_15_gram17 : Tree 12 := .close 60 0x329792a6a2b572b5b2a5ba83b243a34293429261b48083403240613021306320b387b0878096a28642a591a48294a164b483b052904292618790754083403240613021306320b38783a6a28642a591a482945074a364a164b073b24354a250a2806290429261906182603260216075403240613063206310
private theorem box8291_15_gram17_checked : box8291_15_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram17_run (by decide +kernel)

private def box8291_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram16_right.bind (run row8291Orientation.signs 32 0x52a885b782b785a6a28672b5b2a582647543b243724354a2b342534265218790ba80b4803240214085a9b387b087a286a08672b5b2a542a595a48294537454a251a28062b052a1429042926195218790826075402140a28642a582945074b073b24354a250a2806251429042826075403240214053b7b38783a6a286a08642a58294a36465a254a250a280628790826075406310))).map Grid.toRows)
private def box8291_15_gram18_run0 : Option (Grid 12) := box8291_15_gram18_run0Rows.map Grid.ofRows
private theorem box8291_15_gram18_run0_eq : (box8291_15_gram16_right.bind (run row8291Orientation.signs 32 0x52a885b782b785a6a28672b5b2a582647543b243724354a2b342534265218790ba80b4803240214085a9b387b087a286a08672b5b2a542a595a48294537454a251a28062b052a1429042926195218790826075402140a28642a582945074b073b24354a250a2806251429042826075403240214053b7b38783a6a286a08642a58294a36465a254a250a280628790826075406310)) = box8291_15_gram18_run0 := by decide +kernel

private def box8291_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram18_run0.bind (run row8291Orientation.signs 32 0x52a885b782b785a6a28672b5b2a582647543b243724354a2b342534265218790ba80b4803240214085a9b387b087a286a08672b5b2a542a595a48294537454a251a28062b052a142904292619521879082607540))).map Grid.toRows)
private def box8291_15_gram18_run32 : Option (Grid 12) := box8291_15_gram18_run32Rows.map Grid.ofRows
private theorem box8291_15_gram18_run32_eq : (box8291_15_gram18_run0.bind (run row8291Orientation.signs 32 0x52a885b782b785a6a28672b5b2a582647543b243724354a2b342534265218790ba80b4803240214085a9b387b087a286a08672b5b2a542a595a48294537454a251a28062b052a142904292619521879082607540)) = box8291_15_gram18_run32 := by decide +kernel

private def box8291_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram18_run32.bind (run row8291Orientation.signs 10 0x52a885b782b785a6a28672b5b2a582647543b243))).map Grid.toRows)
private def box8291_15_gram18_run64 : Option (Grid 12) := box8291_15_gram18_run64Rows.map Grid.ofRows
private theorem box8291_15_gram18_run64_eq : (box8291_15_gram18_run32.bind (run row8291Orientation.signs 10 0x52a885b782b785a6a28672b5b2a582647543b243)) = box8291_15_gram18_run64 := by decide +kernel

private theorem box8291_15_gram18_run : box8291_15_gram16_right.bind (run row8291Orientation.signs 74 0x52a885b782b785a6a28672b5b2a582647543b243724354a2b342534265218790ba80b4803240214085a9b387b087a286a08672b5b2a542a595a48294537454a251a28062b052a1429042926195218790826075402140a28642a582945074b073b24354a250a2806251429042826075403240214053b7b38783a6a286a08642a58294a36465a254a250a280628790826075406310) = box8291_15_gram18_run64 :=
  run_from_eq row8291Orientation.signs 32 42 0x52a885b782b785a6a28672b5b2a582647543b243724354a2b342534265218790ba80b4803240214085a9b387b087a286a08672b5b2a542a595a48294537454a251a28062b052a1429042926195218790826075402140a28642a582945074b073b24354a250a2806251429042826075403240214053b7b38783a6a286a08642a58294a36465a254a250a280628790826075406310 box8291_15_gram18_run0_eq (run_from_eq row8291Orientation.signs 32 10 0x52a885b782b785a6a28672b5b2a582647543b243724354a2b342534265218790ba80b4803240214085a9b387b087a286a08672b5b2a542a595a48294537454a251a28062b052a142904292619521879082607540 box8291_15_gram18_run32_eq (box8291_15_gram18_run64_eq))

def box8291_15_gram18 : Tree 12 := .close 74 0x52a885b782b785a6a28672b5b2a582647543b243724354a2b342534265218790ba80b4803240214085a9b387b087a286a08672b5b2a542a595a48294537454a251a28062b052a1429042926195218790826075402140a28642a582945074b073b24354a250a2806251429042826075403240214053b7b38783a6a286a08642a58294a36465a254a250a280628790826075406310
private theorem box8291_15_gram18_checked : box8291_15_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram18_run (by decide +kernel)

def box8291_15_gram16 : Tree 12 := .split 74 0xb387a28642a5829454a250a290428790834032408296a28642a58294806290425042926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a58294926121408296a28642a5829492612140a28642a582948296a28642a5926121408296a28642a5829492612140a28642a58296a2868294908470439261804121404310 0 6 (104660670382450) box8291_15_gram17 box8291_15_gram18
private theorem box8291_15_gram16_checked : box8291_15_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram16_run box8291_15_gram16_left_eq box8291_15_gram16_right_eq box8291_15_gram17_checked box8291_15_gram18_checked

private def box8291_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram15_right.bind (run row8291Orientation.signs 32 0x65a885b785a6754354a253a26521879032402140a28642a582948094908453747543704354a253a251a2514290429261a3403240a14021404310a28642a554a25342a041403182603240a140532043108296a28682948094904250429261a041804140313240214043104210))).map Grid.toRows)
private def box8291_15_gram19_run0 : Option (Grid 12) := box8291_15_gram19_run0Rows.map Grid.ofRows
private theorem box8291_15_gram19_run0_eq : (box8291_15_gram15_right.bind (run row8291Orientation.signs 32 0x65a885b785a6754354a253a26521879032402140a28642a582948094908453747543704354a253a251a2514290429261a3403240a14021404310a28642a554a25342a041403182603240a140532043108296a28682948094904250429261a041804140313240214043104210)) = box8291_15_gram19_run0 := by decide +kernel

private def box8291_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram19_run0.bind (run row8291Orientation.signs 22 0x65a885b785a6754354a253a26521879032402140a28642a582948094908453747543704354a253a251a25142))).map Grid.toRows)
private def box8291_15_gram19_run32 : Option (Grid 12) := box8291_15_gram19_run32Rows.map Grid.ofRows
private theorem box8291_15_gram19_run32_eq : (box8291_15_gram19_run0.bind (run row8291Orientation.signs 22 0x65a885b785a6754354a253a26521879032402140a28642a582948094908453747543704354a253a251a25142)) = box8291_15_gram19_run32 := by decide +kernel

private theorem box8291_15_gram19_run : box8291_15_gram15_right.bind (run row8291Orientation.signs 54 0x65a885b785a6754354a253a26521879032402140a28642a582948094908453747543704354a253a251a2514290429261a3403240a14021404310a28642a554a25342a041403182603240a140532043108296a28682948094904250429261a041804140313240214043104210) = box8291_15_gram19_run32 :=
  run_from_eq row8291Orientation.signs 32 22 0x65a885b785a6754354a253a26521879032402140a28642a582948094908453747543704354a253a251a2514290429261a3403240a14021404310a28642a554a25342a041403182603240a140532043108296a28682948094904250429261a041804140313240214043104210 box8291_15_gram19_run0_eq (box8291_15_gram19_run32_eq)

def box8291_15_gram19 : Tree 12 := .close 54 0x65a885b785a6754354a253a26521879032402140a28642a582948094908453747543704354a253a251a2514290429261a3403240a14021404310a28642a554a25342a041403182603240a140532043108296a28682948094904250429261a041804140313240214043104210
private theorem box8291_15_gram19_checked : box8291_15_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram19_run (by decide +kernel)

def box8291_15_gram15 : Tree 12 := .split 0 0x0 0 4 (98967001153964) box8291_15_gram16 box8291_15_gram19
private theorem box8291_15_gram15_checked : box8291_15_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram15_run box8291_15_gram15_left_eq box8291_15_gram15_right_eq box8291_15_gram16_checked box8291_15_gram19_checked

def box8291_15_gram13 : Tree 12 := .split 5 0x71437043a34180414310 0 6 (93977199178329) box8291_15_gram14 box8291_15_gram15
private theorem box8291_15_gram13_checked : box8291_15_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram13_run box8291_15_gram13_left_eq box8291_15_gram13_right_eq box8291_15_gram14_checked box8291_15_gram15_checked

def box8291_15_gram11 : Tree 12 := .split 15 0x21406341403143104031431090a4403143107031403143107143a0414021 0 6 (72610256770087) box8291_15_gram12 box8291_15_gram13
private theorem box8291_15_gram11_checked : box8291_15_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram11_run box8291_15_gram11_left_eq box8291_15_gram11_right_eq box8291_15_gram12_checked box8291_15_gram13_checked

def box8291_15_gram1 : Tree 12 := .split 0 0x0 0 4 (82942609420366) box8291_15_gram2 box8291_15_gram11
theorem box8291_15_gram1_checked : box8291_15_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram1_run box8291_15_gram1_left_eq box8291_15_gram1_right_eq box8291_15_gram2_checked box8291_15_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
