module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8141_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box8141_15_start : Option (Grid 12) := box8141_15_startRows.map Grid.ofRows
theorem box8141_15_start_eq : (some (angleStart row8141Pattern row8141Cuts (209329421742506, 209698857649439))) = box8141_15_start := by decide +kernel

def box8141_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_start.bind (run row8141Orientation.signs 12 0xb3988374402185ba87b985b9b49872949674a37491429042))).map Grid.toRows)
def box8141_15_gram0_run0 : Option (Grid 12) := box8141_15_gram0_run0Rows.map Grid.ofRows
theorem box8141_15_gram0_run0_eq : (box8141_15_start.bind (run row8141Orientation.signs 12 0xb3988374402185ba87b985b9b49872949674a37491429042)) = box8141_15_gram0_run0 := by decide +kernel

theorem box8141_15_gram0_run : box8141_15_start.bind (run row8141Orientation.signs 12 0xb3988374402185ba87b985b9b49872949674a37491429042) = box8141_15_gram0_run0 :=
  box8141_15_gram0_run0_eq

def box8141_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram0_run0 0 0 1 9 (125095695719989) false).map Grid.toRows)
def box8141_15_gram0_left : Option (Grid 12) := box8141_15_gram0_leftRows.map Grid.ofRows
theorem box8141_15_gram0_left_eq : splitChild? row8141Orientation.signs box8141_15_gram0_run0 0 0 1 9 (125095695719989) false = box8141_15_gram0_left := by decide +kernel

def box8141_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram0_run0 0 0 1 9 (125095695719989) true).map Grid.toRows)
def box8141_15_gram0_right : Option (Grid 12) := box8141_15_gram0_rightRows.map Grid.ofRows
theorem box8141_15_gram0_right_eq : splitChild? row8141Orientation.signs box8141_15_gram0_run0 0 0 1 9 (125095695719989) true = box8141_15_gram0_right := by decide +kernel

def box8141_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram0_left.bind (run row8141Orientation.signs 9 0x76b996b776b996b776b996b776b996b776b9))).map Grid.toRows)
def box8141_15_gram1_run0 : Option (Grid 12) := box8141_15_gram1_run0Rows.map Grid.ofRows
theorem box8141_15_gram1_run0_eq : (box8141_15_gram0_left.bind (run row8141Orientation.signs 9 0x76b996b776b996b776b996b776b996b776b9)) = box8141_15_gram1_run0 := by decide +kernel

theorem box8141_15_gram1_run : box8141_15_gram0_left.bind (run row8141Orientation.signs 9 0x76b996b776b996b776b996b776b996b776b9) = box8141_15_gram1_run0 :=
  box8141_15_gram1_run0_eq

def box8141_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram1_run0 0 0 1 7 (82942609420366) false).map Grid.toRows)
def box8141_15_gram1_left : Option (Grid 12) := box8141_15_gram1_leftRows.map Grid.ofRows
theorem box8141_15_gram1_left_eq : splitChild? row8141Orientation.signs box8141_15_gram1_run0 0 0 1 7 (82942609420366) false = box8141_15_gram1_left := by decide +kernel

def box8141_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram1_run0 0 0 1 7 (82942609420366) true).map Grid.toRows)
def box8141_15_gram1_right : Option (Grid 12) := box8141_15_gram1_rightRows.map Grid.ofRows
theorem box8141_15_gram1_right_eq : splitChild? row8141Orientation.signs box8141_15_gram1_run0 0 0 1 7 (82942609420366) true = box8141_15_gram1_right := by decide +kernel

def box8141_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram1_left.bind (run row8141Orientation.signs 4 0x3210214040717031))).map Grid.toRows)
def box8141_15_gram2_run0 : Option (Grid 12) := box8141_15_gram2_run0Rows.map Grid.ofRows
theorem box8141_15_gram2_run0_eq : (box8141_15_gram1_left.bind (run row8141Orientation.signs 4 0x3210214040717031)) = box8141_15_gram2_run0 := by decide +kernel

theorem box8141_15_gram2_run : box8141_15_gram1_left.bind (run row8141Orientation.signs 4 0x3210214040717031) = box8141_15_gram2_run0 :=
  box8141_15_gram2_run0_eq

def box8141_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram2_run0 0 0 1 9 (87237587970213) false).map Grid.toRows)
def box8141_15_gram2_left : Option (Grid 12) := box8141_15_gram2_leftRows.map Grid.ofRows
theorem box8141_15_gram2_left_eq : splitChild? row8141Orientation.signs box8141_15_gram2_run0 0 0 1 9 (87237587970213) false = box8141_15_gram2_left := by decide +kernel

def box8141_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram2_run0 0 0 1 9 (87237587970213) true).map Grid.toRows)
def box8141_15_gram2_right : Option (Grid 12) := box8141_15_gram2_rightRows.map Grid.ofRows
theorem box8141_15_gram2_right_eq : splitChild? row8141Orientation.signs box8141_15_gram2_run0 0 0 1 9 (87237587970213) true = box8141_15_gram2_right := by decide +kernel

def box8141_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194))).map Grid.toRows)
def box8141_15_gram4_run0 : Option (Grid 12) := box8141_15_gram4_run0Rows.map Grid.ofRows
theorem box8141_15_gram4_run0_eq : (box8141_15_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194)) = box8141_15_gram4_run0 := by decide +kernel

theorem box8141_15_gram4_run : box8141_15_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194) = box8141_15_gram4_run0 :=
  box8141_15_gram4_run0_eq

def box8141_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram4_run0 0 0 1 7 (56409490686984) false).map Grid.toRows)
def box8141_15_gram4_left : Option (Grid 12) := box8141_15_gram4_leftRows.map Grid.ofRows
theorem box8141_15_gram4_left_eq : splitChild? row8141Orientation.signs box8141_15_gram4_run0 0 0 1 7 (56409490686984) false = box8141_15_gram4_left := by decide +kernel

def box8141_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram4_run0 0 0 1 7 (56409490686984) true).map Grid.toRows)
def box8141_15_gram4_right : Option (Grid 12) := box8141_15_gram4_rightRows.map Grid.ofRows
theorem box8141_15_gram4_right_eq : splitChild? row8141Orientation.signs box8141_15_gram4_run0 0 0 1 7 (56409490686984) true = box8141_15_gram4_right := by decide +kernel

def box8141_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram4_right.bind (run row8141Orientation.signs 6 0x80418174b173907340717031))).map Grid.toRows)
def box8141_15_gram8_run0 : Option (Grid 12) := box8141_15_gram8_run0Rows.map Grid.ofRows
theorem box8141_15_gram8_run0_eq : (box8141_15_gram4_right.bind (run row8141Orientation.signs 6 0x80418174b173907340717031)) = box8141_15_gram8_run0 := by decide +kernel

theorem box8141_15_gram8_run : box8141_15_gram4_right.bind (run row8141Orientation.signs 6 0x80418174b173907340717031) = box8141_15_gram8_run0 :=
  box8141_15_gram8_run0_eq

def box8141_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram8_run0 0 0 1 9 (106166641845101) false).map Grid.toRows)
def box8141_15_gram8_left : Option (Grid 12) := box8141_15_gram8_leftRows.map Grid.ofRows
theorem box8141_15_gram8_left_eq : splitChild? row8141Orientation.signs box8141_15_gram8_run0 0 0 1 9 (106166641845101) false = box8141_15_gram8_left := by decide +kernel

def box8141_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram8_run0 0 0 1 9 (106166641845101) true).map Grid.toRows)
def box8141_15_gram8_right : Option (Grid 12) := box8141_15_gram8_rightRows.map Grid.ofRows
theorem box8141_15_gram8_right_eq : splitChild? row8141Orientation.signs box8141_15_gram8_run0 0 0 1 9 (106166641845101) true = box8141_15_gram8_right := by decide +kernel

def box8141_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram8_right.bind (run row8141Orientation.signs 1 0x5194))).map Grid.toRows)
def box8141_15_gram10_run0 : Option (Grid 12) := box8141_15_gram10_run0Rows.map Grid.ofRows
theorem box8141_15_gram10_run0_eq : (box8141_15_gram8_right.bind (run row8141Orientation.signs 1 0x5194)) = box8141_15_gram10_run0 := by decide +kernel

theorem box8141_15_gram10_run : box8141_15_gram8_right.bind (run row8141Orientation.signs 1 0x5194) = box8141_15_gram10_run0 :=
  box8141_15_gram10_run0_eq

def box8141_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram10_run0 0 0 1 7 (69676050053675) false).map Grid.toRows)
def box8141_15_gram10_left : Option (Grid 12) := box8141_15_gram10_leftRows.map Grid.ofRows
theorem box8141_15_gram10_left_eq : splitChild? row8141Orientation.signs box8141_15_gram10_run0 0 0 1 7 (69676050053675) false = box8141_15_gram10_left := by decide +kernel

def box8141_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram10_run0 0 0 1 7 (69676050053675) true).map Grid.toRows)
def box8141_15_gram10_right : Option (Grid 12) := box8141_15_gram10_rightRows.map Grid.ofRows
theorem box8141_15_gram10_right_eq : splitChild? row8141Orientation.signs box8141_15_gram10_run0 0 0 1 7 (69676050053675) true = box8141_15_gram10_right := by decide +kernel

def box8141_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram10_right.bind (run row8141Orientation.signs 11 0xb0628062607182b6b27676b190417240b19790717031))).map Grid.toRows)
def box8141_15_gram16_run0 : Option (Grid 12) := box8141_15_gram16_run0Rows.map Grid.ofRows
theorem box8141_15_gram16_run0_eq : (box8141_15_gram10_right.bind (run row8141Orientation.signs 11 0xb0628062607182b6b27676b190417240b19790717031)) = box8141_15_gram16_run0 := by decide +kernel

theorem box8141_15_gram16_run : box8141_15_gram10_right.bind (run row8141Orientation.signs 11 0xb0628062607182b6b27676b190417240b19790717031) = box8141_15_gram16_run0 :=
  box8141_15_gram16_run0_eq

def box8141_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram16_run0 0 0 1 9 (115631168782545) false).map Grid.toRows)
def box8141_15_gram16_left : Option (Grid 12) := box8141_15_gram16_leftRows.map Grid.ofRows
theorem box8141_15_gram16_left_eq : splitChild? row8141Orientation.signs box8141_15_gram16_run0 0 0 1 9 (115631168782545) false = box8141_15_gram16_left := by decide +kernel

def box8141_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram16_run0 0 0 1 9 (115631168782545) true).map Grid.toRows)
def box8141_15_gram16_right : Option (Grid 12) := box8141_15_gram16_rightRows.map Grid.ofRows
theorem box8141_15_gram16_right_eq : splitChild? row8141Orientation.signs box8141_15_gram16_run0 0 0 1 9 (115631168782545) true = box8141_15_gram16_right := by decide +kernel

def box8141_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram1_right.bind (run row8141Orientation.signs 8 0x96b776b996b776b996b776b996b78174))).map Grid.toRows)
def box8141_15_gram51_run0 : Option (Grid 12) := box8141_15_gram51_run0Rows.map Grid.ofRows
theorem box8141_15_gram51_run0_eq : (box8141_15_gram1_right.bind (run row8141Orientation.signs 8 0x96b776b996b776b996b776b996b78174)) = box8141_15_gram51_run0 := by decide +kernel

theorem box8141_15_gram51_run : box8141_15_gram1_right.bind (run row8141Orientation.signs 8 0x96b776b996b776b996b776b996b78174) = box8141_15_gram51_run0 :=
  box8141_15_gram51_run0_eq

def box8141_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram51_run0 0 0 1 9 (87237587970213) false).map Grid.toRows)
def box8141_15_gram51_left : Option (Grid 12) := box8141_15_gram51_leftRows.map Grid.ofRows
theorem box8141_15_gram51_left_eq : splitChild? row8141Orientation.signs box8141_15_gram51_run0 0 0 1 9 (87237587970213) false = box8141_15_gram51_left := by decide +kernel

def box8141_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram51_run0 0 0 1 9 (87237587970213) true).map Grid.toRows)
def box8141_15_gram51_right : Option (Grid 12) := box8141_15_gram51_rightRows.map Grid.ofRows
theorem box8141_15_gram51_right_eq : splitChild? row8141Orientation.signs box8141_15_gram51_run0 0 0 1 9 (87237587970213) true = box8141_15_gram51_right := by decide +kernel

def box8141_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram51_right.bind (run row8141Orientation.signs 2 0xb198b194))).map Grid.toRows)
def box8141_15_gram53_run0 : Option (Grid 12) := box8141_15_gram53_run0Rows.map Grid.ofRows
theorem box8141_15_gram53_run0_eq : (box8141_15_gram51_right.bind (run row8141Orientation.signs 2 0xb198b194)) = box8141_15_gram53_run0 := by decide +kernel

theorem box8141_15_gram53_run : box8141_15_gram51_right.bind (run row8141Orientation.signs 2 0xb198b194) = box8141_15_gram53_run0 :=
  box8141_15_gram53_run0_eq

def box8141_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram53_run0 0 0 1 7 (108153895459777) false).map Grid.toRows)
def box8141_15_gram53_left : Option (Grid 12) := box8141_15_gram53_leftRows.map Grid.ofRows
theorem box8141_15_gram53_left_eq : splitChild? row8141Orientation.signs box8141_15_gram53_run0 0 0 1 7 (108153895459777) false = box8141_15_gram53_left := by decide +kernel

def box8141_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram53_run0 0 0 1 7 (108153895459777) true).map Grid.toRows)
def box8141_15_gram53_right : Option (Grid 12) := box8141_15_gram53_rightRows.map Grid.ofRows
theorem box8141_15_gram53_right_eq : splitChild? row8141Orientation.signs box8141_15_gram53_run0 0 0 1 7 (108153895459777) true = box8141_15_gram53_right := by decide +kernel

def box8141_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram53_left.bind (run row8141Orientation.signs 6 0x321021408041437190717031))).map Grid.toRows)
def box8141_15_gram54_run0 : Option (Grid 12) := box8141_15_gram54_run0Rows.map Grid.ofRows
theorem box8141_15_gram54_run0_eq : (box8141_15_gram53_left.bind (run row8141Orientation.signs 6 0x321021408041437190717031)) = box8141_15_gram54_run0 := by decide +kernel

theorem box8141_15_gram54_run : box8141_15_gram53_left.bind (run row8141Orientation.signs 6 0x321021408041437190717031) = box8141_15_gram54_run0 :=
  box8141_15_gram54_run0_eq

def box8141_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram54_run0 0 0 1 9 (106166641845101) false).map Grid.toRows)
def box8141_15_gram54_left : Option (Grid 12) := box8141_15_gram54_leftRows.map Grid.ofRows
theorem box8141_15_gram54_left_eq : splitChild? row8141Orientation.signs box8141_15_gram54_run0 0 0 1 9 (106166641845101) false = box8141_15_gram54_left := by decide +kernel

def box8141_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram54_run0 0 0 1 9 (106166641845101) true).map Grid.toRows)
def box8141_15_gram54_right : Option (Grid 12) := box8141_15_gram54_rightRows.map Grid.ofRows
theorem box8141_15_gram54_right_eq : splitChild? row8141Orientation.signs box8141_15_gram54_run0 0 0 1 9 (106166641845101) true = box8141_15_gram54_right := by decide +kernel

def box8141_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram54_left.bind (run row8141Orientation.signs 32 0x76b9b19896b761948164b173964176b996b76194964176b996b76194964176b996b7619476b996b7964176b9b39896b76194986483646371964176b996b76194964176b9b09896b7619476b951b950b896b7b06176b996b76071634190418041403176b9b198b09780744391409196419031))).map Grid.toRows)
def box8141_15_gram55_run0 : Option (Grid 12) := box8141_15_gram55_run0Rows.map Grid.ofRows
theorem box8141_15_gram55_run0_eq : (box8141_15_gram54_left.bind (run row8141Orientation.signs 32 0x76b9b19896b761948164b173964176b996b76194964176b996b76194964176b996b7619476b996b7964176b9b39896b76194986483646371964176b996b76194964176b9b09896b7619476b951b950b896b7b06176b996b76071634190418041403176b9b198b09780744391409196419031)) = box8141_15_gram55_run0 := by decide +kernel

def box8141_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram55_run0.bind (run row8141Orientation.signs 25 0x76b9b19896b761948164b173964176b996b76194964176b996b76194964176b996b7619476b996b7964176b9b39896b76194))).map Grid.toRows)
def box8141_15_gram55_run32 : Option (Grid 12) := box8141_15_gram55_run32Rows.map Grid.ofRows
theorem box8141_15_gram55_run32_eq : (box8141_15_gram55_run0.bind (run row8141Orientation.signs 25 0x76b9b19896b761948164b173964176b996b76194964176b996b76194964176b996b7619476b996b7964176b9b39896b76194)) = box8141_15_gram55_run32 := by decide +kernel

theorem box8141_15_gram55_run : box8141_15_gram54_left.bind (run row8141Orientation.signs 57 0x76b9b19896b761948164b173964176b996b76194964176b996b76194964176b996b7619476b996b7964176b9b39896b76194986483646371964176b996b76194964176b9b09896b7619476b951b950b896b7b06176b996b76071634190418041403176b9b198b09780744391409196419031) = box8141_15_gram55_run32 :=
  run_from_eq row8141Orientation.signs 32 25 0x76b9b19896b761948164b173964176b996b76194964176b996b76194964176b996b7619476b996b7964176b9b39896b76194986483646371964176b996b76194964176b9b09896b7619476b951b950b896b7b06176b996b76071634190418041403176b9b198b09780744391409196419031 box8141_15_gram55_run0_eq (box8141_15_gram55_run32_eq)

def box8141_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram55_run32 0 0 1 7 (95548252440071) false).map Grid.toRows)
def box8141_15_gram55_left : Option (Grid 12) := box8141_15_gram55_leftRows.map Grid.ofRows
theorem box8141_15_gram55_left_eq : splitChild? row8141Orientation.signs box8141_15_gram55_run32 0 0 1 7 (95548252440071) false = box8141_15_gram55_left := by decide +kernel

def box8141_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram55_run32 0 0 1 7 (95548252440071) true).map Grid.toRows)
def box8141_15_gram55_right : Option (Grid 12) := box8141_15_gram55_rightRows.map Grid.ofRows
theorem box8141_15_gram55_right_eq : splitChild? row8141Orientation.signs box8141_15_gram55_run32 0 0 1 7 (95548252440071) true = box8141_15_gram55_right := by decide +kernel

def box8141_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram54_right.bind (run row8141Orientation.signs 1 0x5194))).map Grid.toRows)
def box8141_15_gram66_run0 : Option (Grid 12) := box8141_15_gram66_run0Rows.map Grid.ofRows
theorem box8141_15_gram66_run0_eq : (box8141_15_gram54_right.bind (run row8141Orientation.signs 1 0x5194)) = box8141_15_gram66_run0 := by decide +kernel

theorem box8141_15_gram66_run : box8141_15_gram54_right.bind (run row8141Orientation.signs 1 0x5194) = box8141_15_gram66_run0 :=
  box8141_15_gram66_run0_eq

def box8141_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram66_run0 0 0 1 7 (95548252440071) false).map Grid.toRows)
def box8141_15_gram66_left : Option (Grid 12) := box8141_15_gram66_leftRows.map Grid.ofRows
theorem box8141_15_gram66_left_eq : splitChild? row8141Orientation.signs box8141_15_gram66_run0 0 0 1 7 (95548252440071) false = box8141_15_gram66_left := by decide +kernel

def box8141_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram66_run0 0 0 1 7 (95548252440071) true).map Grid.toRows)
def box8141_15_gram66_right : Option (Grid 12) := box8141_15_gram66_rightRows.map Grid.ofRows
theorem box8141_15_gram66_right_eq : splitChild? row8141Orientation.signs box8141_15_gram66_run0 0 0 1 7 (95548252440071) true = box8141_15_gram66_right := by decide +kernel

def box8141_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram66_left.bind (run row8141Orientation.signs 11 0xb0626071637096b776b1b19780747243437140717031))).map Grid.toRows)
def box8141_15_gram67_run0 : Option (Grid 12) := box8141_15_gram67_run0Rows.map Grid.ofRows
theorem box8141_15_gram67_run0_eq : (box8141_15_gram66_left.bind (run row8141Orientation.signs 11 0xb0626071637096b776b1b19780747243437140717031)) = box8141_15_gram67_run0 := by decide +kernel

theorem box8141_15_gram67_run : box8141_15_gram66_left.bind (run row8141Orientation.signs 11 0xb0626071637096b776b1b19780747243437140717031) = box8141_15_gram67_run0 :=
  box8141_15_gram67_run0_eq

def box8141_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram67_run0 0 0 1 9 (115631168782545) false).map Grid.toRows)
def box8141_15_gram67_left : Option (Grid 12) := box8141_15_gram67_leftRows.map Grid.ofRows
theorem box8141_15_gram67_left_eq : splitChild? row8141Orientation.signs box8141_15_gram67_run0 0 0 1 9 (115631168782545) false = box8141_15_gram67_left := by decide +kernel

def box8141_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram67_run0 0 0 1 9 (115631168782545) true).map Grid.toRows)
def box8141_15_gram67_right : Option (Grid 12) := box8141_15_gram67_rightRows.map Grid.ofRows
theorem box8141_15_gram67_right_eq : splitChild? row8141Orientation.signs box8141_15_gram67_run0 0 0 1 9 (115631168782545) true = box8141_15_gram67_right := by decide +kernel

def box8141_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram67_left.bind (run row8141Orientation.signs 32 0xb1988164619496b776b996b7964176b996b7619476b996b7964176b996b7619476b996b7964176b9b09896b76194b06176b996b776b1607176b9b1988091964190419031))).map Grid.toRows)
def box8141_15_gram68_run0 : Option (Grid 12) := box8141_15_gram68_run0Rows.map Grid.ofRows
theorem box8141_15_gram68_run0_eq : (box8141_15_gram67_left.bind (run row8141Orientation.signs 32 0xb1988164619496b776b996b7964176b996b7619476b996b7964176b996b7619476b996b7964176b9b09896b76194b06176b996b776b1607176b9b1988091964190419031)) = box8141_15_gram68_run0 := by decide +kernel

def box8141_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram68_run0.bind (run row8141Orientation.signs 2 0xb1988164))).map Grid.toRows)
def box8141_15_gram68_run32 : Option (Grid 12) := box8141_15_gram68_run32Rows.map Grid.ofRows
theorem box8141_15_gram68_run32_eq : (box8141_15_gram68_run0.bind (run row8141Orientation.signs 2 0xb1988164)) = box8141_15_gram68_run32 := by decide +kernel

theorem box8141_15_gram68_run : box8141_15_gram67_left.bind (run row8141Orientation.signs 34 0xb1988164619496b776b996b7964176b996b7619476b996b7964176b996b7619476b996b7964176b9b09896b76194b06176b996b776b1607176b9b1988091964190419031) = box8141_15_gram68_run32 :=
  run_from_eq row8141Orientation.signs 32 2 0xb1988164619496b776b996b7964176b996b7619476b996b7964176b996b7619476b996b7964176b9b09896b76194b06176b996b776b1607176b9b1988091964190419031 box8141_15_gram68_run0_eq (box8141_15_gram68_run32_eq)

def box8141_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram68_run32 0 0 1 7 (89245430930218) false).map Grid.toRows)
def box8141_15_gram68_left : Option (Grid 12) := box8141_15_gram68_leftRows.map Grid.ofRows
theorem box8141_15_gram68_left_eq : splitChild? row8141Orientation.signs box8141_15_gram68_run32 0 0 1 7 (89245430930218) false = box8141_15_gram68_left := by decide +kernel

def box8141_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram68_run32 0 0 1 7 (89245430930218) true).map Grid.toRows)
def box8141_15_gram68_right : Option (Grid 12) := box8141_15_gram68_rightRows.map Grid.ofRows
theorem box8141_15_gram68_right_eq : splitChild? row8141Orientation.signs box8141_15_gram68_run32 0 0 1 7 (89245430930218) true = box8141_15_gram68_right := by decide +kernel

def box8141_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram68_left.bind (run row8141Orientation.signs 18 0x619496b776b1b1946194836496b16371b47076b1b071b173b37051b850b8b07140717031))).map Grid.toRows)
def box8141_15_gram69_run0 : Option (Grid 12) := box8141_15_gram69_run0Rows.map Grid.ofRows
theorem box8141_15_gram69_run0_eq : (box8141_15_gram68_left.bind (run row8141Orientation.signs 18 0x619496b776b1b1946194836496b16371b47076b1b071b173b37051b850b8b07140717031)) = box8141_15_gram69_run0 := by decide +kernel

theorem box8141_15_gram69_run : box8141_15_gram68_left.bind (run row8141Orientation.signs 18 0x619496b776b1b1946194836496b16371b47076b1b071b173b37051b850b8b07140717031) = box8141_15_gram69_run0 :=
  box8141_15_gram69_run0_eq

def box8141_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram69_run0 0 0 1 9 (110898905313823) false).map Grid.toRows)
def box8141_15_gram69_left : Option (Grid 12) := box8141_15_gram69_leftRows.map Grid.ofRows
theorem box8141_15_gram69_left_eq : splitChild? row8141Orientation.signs box8141_15_gram69_run0 0 0 1 9 (110898905313823) false = box8141_15_gram69_left := by decide +kernel

def box8141_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram69_run0 0 0 1 9 (110898905313823) true).map Grid.toRows)
def box8141_15_gram69_right : Option (Grid 12) := box8141_15_gram69_rightRows.map Grid.ofRows
theorem box8141_15_gram69_right_eq : splitChild? row8141Orientation.signs box8141_15_gram69_run0 0 0 1 9 (110898905313823) true = box8141_15_gram69_right := by decide +kernel

theorem box8141_15_gram92_run : box8141_15_gram0_right.bind (run row8141Orientation.signs 0 0x0) = box8141_15_gram0_right :=
  run_from_zero row8141Orientation.signs 0 box8141_15_gram0_right

def box8141_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram0_right 0 0 1 7 (75307034598450) false).map Grid.toRows)
def box8141_15_gram92_left : Option (Grid 12) := box8141_15_gram92_leftRows.map Grid.ofRows
theorem box8141_15_gram92_left_eq : splitChild? row8141Orientation.signs box8141_15_gram0_right 0 0 1 7 (75307034598450) false = box8141_15_gram92_left := by decide +kernel

def box8141_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram0_right 0 0 1 7 (75307034598450) true).map Grid.toRows)
def box8141_15_gram92_right : Option (Grid 12) := box8141_15_gram92_rightRows.map Grid.ofRows
theorem box8141_15_gram92_right_eq : splitChild? row8141Orientation.signs box8141_15_gram0_right 0 0 1 7 (75307034598450) true = box8141_15_gram92_right := by decide +kernel

def box8141_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram92_left.bind (run row8141Orientation.signs 5 0x76b996b776b996b776b9))).map Grid.toRows)
def box8141_15_gram93_run0 : Option (Grid 12) := box8141_15_gram93_run0Rows.map Grid.ofRows
theorem box8141_15_gram93_run0_eq : (box8141_15_gram92_left.bind (run row8141Orientation.signs 5 0x76b996b776b996b776b9)) = box8141_15_gram93_run0 := by decide +kernel

theorem box8141_15_gram93_run : box8141_15_gram92_left.bind (run row8141Orientation.signs 5 0x76b996b776b996b776b9) = box8141_15_gram93_run0 :=
  box8141_15_gram93_run0_eq

def box8141_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram93_run0 0 0 1 9 (162953803469765) false).map Grid.toRows)
def box8141_15_gram93_left : Option (Grid 12) := box8141_15_gram93_leftRows.map Grid.ofRows
theorem box8141_15_gram93_left_eq : splitChild? row8141Orientation.signs box8141_15_gram93_run0 0 0 1 9 (162953803469765) false = box8141_15_gram93_left := by decide +kernel

def box8141_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram93_run0 0 0 1 9 (162953803469765) true).map Grid.toRows)
def box8141_15_gram93_right : Option (Grid 12) := box8141_15_gram93_rightRows.map Grid.ofRows
theorem box8141_15_gram93_right_eq : splitChild? row8141Orientation.signs box8141_15_gram93_run0 0 0 1 9 (162953803469765) true = box8141_15_gram93_right := by decide +kernel

def box8141_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram93_left.bind (run row8141Orientation.signs 1 0x5194))).map Grid.toRows)
def box8141_15_gram94_run0 : Option (Grid 12) := box8141_15_gram94_run0Rows.map Grid.ofRows
theorem box8141_15_gram94_run0_eq : (box8141_15_gram93_left.bind (run row8141Orientation.signs 1 0x5194)) = box8141_15_gram94_run0 := by decide +kernel

theorem box8141_15_gram94_run : box8141_15_gram93_left.bind (run row8141Orientation.signs 1 0x5194) = box8141_15_gram94_run0 :=
  box8141_15_gram94_run0_eq

def box8141_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram94_run0 0 0 1 7 (52591703276026) false).map Grid.toRows)
def box8141_15_gram94_left : Option (Grid 12) := box8141_15_gram94_leftRows.map Grid.ofRows
theorem box8141_15_gram94_left_eq : splitChild? row8141Orientation.signs box8141_15_gram94_run0 0 0 1 7 (52591703276026) false = box8141_15_gram94_left := by decide +kernel

def box8141_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram94_run0 0 0 1 7 (52591703276026) true).map Grid.toRows)
def box8141_15_gram94_right : Option (Grid 12) := box8141_15_gram94_rightRows.map Grid.ofRows
theorem box8141_15_gram94_right_eq : splitChild? row8141Orientation.signs box8141_15_gram94_run0 0 0 1 7 (52591703276026) true = box8141_15_gram94_right := by decide +kernel

theorem box8141_15_gram95_run : box8141_15_gram94_left.bind (run row8141Orientation.signs 0 0x0) = box8141_15_gram94_left :=
  run_from_zero row8141Orientation.signs 0 box8141_15_gram94_left

def box8141_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram94_left 0 0 1 9 (144024749594877) false).map Grid.toRows)
def box8141_15_gram95_left : Option (Grid 12) := box8141_15_gram95_leftRows.map Grid.ofRows
theorem box8141_15_gram95_left_eq : splitChild? row8141Orientation.signs box8141_15_gram94_left 0 0 1 9 (144024749594877) false = box8141_15_gram95_left := by decide +kernel

def box8141_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram94_left 0 0 1 9 (144024749594877) true).map Grid.toRows)
def box8141_15_gram95_right : Option (Grid 12) := box8141_15_gram95_rightRows.map Grid.ofRows
theorem box8141_15_gram95_right_eq : splitChild? row8141Orientation.signs box8141_15_gram94_left 0 0 1 9 (144024749594877) true = box8141_15_gram95_right := by decide +kernel

def box8141_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram94_right.bind (run row8141Orientation.signs 6 0x8041b197b062607140717031))).map Grid.toRows)
def box8141_15_gram132_run0 : Option (Grid 12) := box8141_15_gram132_run0Rows.map Grid.ofRows
theorem box8141_15_gram132_run0_eq : (box8141_15_gram94_right.bind (run row8141Orientation.signs 6 0x8041b197b062607140717031)) = box8141_15_gram132_run0 := by decide +kernel

theorem box8141_15_gram132_run : box8141_15_gram94_right.bind (run row8141Orientation.signs 6 0x8041b197b062607140717031) = box8141_15_gram132_run0 :=
  box8141_15_gram132_run0_eq

def box8141_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram132_run0 0 0 1 9 (144024749594877) false).map Grid.toRows)
def box8141_15_gram132_left : Option (Grid 12) := box8141_15_gram132_leftRows.map Grid.ofRows
theorem box8141_15_gram132_left_eq : splitChild? row8141Orientation.signs box8141_15_gram132_run0 0 0 1 9 (144024749594877) false = box8141_15_gram132_left := by decide +kernel

def box8141_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram132_run0 0 0 1 9 (144024749594877) true).map Grid.toRows)
def box8141_15_gram132_right : Option (Grid 12) := box8141_15_gram132_rightRows.map Grid.ofRows
theorem box8141_15_gram132_right_eq : splitChild? row8141Orientation.signs box8141_15_gram132_run0 0 0 1 9 (144024749594877) true = box8141_15_gram132_right := by decide +kernel

def box8141_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram132_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
def box8141_15_gram133_run0 : Option (Grid 12) := box8141_15_gram133_run0Rows.map Grid.ofRows
theorem box8141_15_gram133_run0_eq : (box8141_15_gram132_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_15_gram133_run0 := by decide +kernel

theorem box8141_15_gram133_run : box8141_15_gram132_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_15_gram133_run0 :=
  box8141_15_gram133_run0_eq

def box8141_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram133_run0 0 0 1 7 (63949368937238) false).map Grid.toRows)
def box8141_15_gram133_left : Option (Grid 12) := box8141_15_gram133_leftRows.map Grid.ofRows
theorem box8141_15_gram133_left_eq : splitChild? row8141Orientation.signs box8141_15_gram133_run0 0 0 1 7 (63949368937238) false = box8141_15_gram133_left := by decide +kernel

def box8141_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram133_run0 0 0 1 7 (63949368937238) true).map Grid.toRows)
def box8141_15_gram133_right : Option (Grid 12) := box8141_15_gram133_rightRows.map Grid.ofRows
theorem box8141_15_gram133_right_eq : splitChild? row8141Orientation.signs box8141_15_gram133_run0 0 0 1 7 (63949368937238) true = box8141_15_gram133_right := by decide +kernel

def box8141_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram133_left.bind (run row8141Orientation.signs 6 0xb0626071b19776b140717031))).map Grid.toRows)
def box8141_15_gram134_run0 : Option (Grid 12) := box8141_15_gram134_run0Rows.map Grid.ofRows
theorem box8141_15_gram134_run0_eq : (box8141_15_gram133_left.bind (run row8141Orientation.signs 6 0xb0626071b19776b140717031)) = box8141_15_gram134_run0 := by decide +kernel

theorem box8141_15_gram134_run : box8141_15_gram133_left.bind (run row8141Orientation.signs 6 0xb0626071b19776b140717031) = box8141_15_gram134_run0 :=
  box8141_15_gram134_run0_eq

def box8141_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram134_run0 0 0 1 9 (134560222657433) false).map Grid.toRows)
def box8141_15_gram134_left : Option (Grid 12) := box8141_15_gram134_leftRows.map Grid.ofRows
theorem box8141_15_gram134_left_eq : splitChild? row8141Orientation.signs box8141_15_gram134_run0 0 0 1 9 (134560222657433) false = box8141_15_gram134_left := by decide +kernel

def box8141_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram134_run0 0 0 1 9 (134560222657433) true).map Grid.toRows)
def box8141_15_gram134_right : Option (Grid 12) := box8141_15_gram134_rightRows.map Grid.ofRows
theorem box8141_15_gram134_right_eq : splitChild? row8141Orientation.signs box8141_15_gram134_run0 0 0 1 9 (134560222657433) true = box8141_15_gram134_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
