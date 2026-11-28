module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box10544_2_start : Option (Grid 12) := box10544_2_startRows.map Grid.ofRows
private theorem box10544_2_start_eq : (some (angleStart row10544Pattern row10544Cuts (204526754952379, 204896190859312))) = box10544_2_start := by decide +kernel

private def box10544_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_start.bind (run row10544Orientation.signs 27 0x21303210b265403121304310321065b292314031213043103210b2657093903140312130321085b682b665b243919041403121303210))).map Grid.toRows)
private def box10544_2_gram0_run0 : Option (Grid 12) := box10544_2_gram0_run0Rows.map Grid.ofRows
private theorem box10544_2_gram0_run0_eq : (box10544_2_start.bind (run row10544Orientation.signs 27 0x21303210b265403121304310321065b292314031213043103210b2657093903140312130321085b682b665b243919041403121303210)) = box10544_2_gram0_run0 := by decide +kernel

private theorem box10544_2_gram0_run : box10544_2_start.bind (run row10544Orientation.signs 27 0x21303210b265403121304310321065b292314031213043103210b2657093903140312130321085b682b665b243919041403121303210) = box10544_2_gram0_run0 :=
  box10544_2_gram0_run0_eq

private def box10544_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram0_run0 0 0 7 8 (112690954108126) false).map Grid.toRows)
private def box10544_2_gram0_left : Option (Grid 12) := box10544_2_gram0_leftRows.map Grid.ofRows
private theorem box10544_2_gram0_left_eq : splitChild? row10544Orientation.signs box10544_2_gram0_run0 0 0 7 8 (112690954108126) false = box10544_2_gram0_left := by decide +kernel

private def box10544_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram0_run0 0 0 7 8 (112690954108126) true).map Grid.toRows)
private def box10544_2_gram0_right : Option (Grid 12) := box10544_2_gram0_rightRows.map Grid.ofRows
private theorem box10544_2_gram0_right_eq : splitChild? row10544Orientation.signs box10544_2_gram0_run0 0 0 7 8 (112690954108126) true = box10544_2_gram0_right := by decide +kernel

private def box10544_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram0_left.bind (run row10544Orientation.signs 13 0x6498b0434031431086b9b073b94340314310b387708340314310))).map Grid.toRows)
private def box10544_2_gram1_run0 : Option (Grid 12) := box10544_2_gram1_run0Rows.map Grid.ofRows
private theorem box10544_2_gram1_run0_eq : (box10544_2_gram0_left.bind (run row10544Orientation.signs 13 0x6498b0434031431086b9b073b94340314310b387708340314310)) = box10544_2_gram1_run0 := by decide +kernel

private theorem box10544_2_gram1_run : box10544_2_gram0_left.bind (run row10544Orientation.signs 13 0x6498b0434031431086b9b073b94340314310b387708340314310) = box10544_2_gram1_run0 :=
  box10544_2_gram1_run0_eq

private def box10544_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram1_run0 0 0 4 7 (-101612516993623) false).map Grid.toRows)
private def box10544_2_gram1_left : Option (Grid 12) := box10544_2_gram1_leftRows.map Grid.ofRows
private theorem box10544_2_gram1_left_eq : splitChild? row10544Orientation.signs box10544_2_gram1_run0 0 0 4 7 (-101612516993623) false = box10544_2_gram1_left := by decide +kernel

private def box10544_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram1_run0 0 0 4 7 (-101612516993623) true).map Grid.toRows)
private def box10544_2_gram1_right : Option (Grid 12) := box10544_2_gram1_rightRows.map Grid.ofRows
private theorem box10544_2_gram1_right_eq : splitChild? row10544Orientation.signs box10544_2_gram1_run0 0 0 4 7 (-101612516993623) true = box10544_2_gram1_right := by decide +kernel

private theorem box10544_2_gram2_run : box10544_2_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_2_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_2_gram1_left

private def box10544_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram1_left 0 0 7 8 (66588335732533) false).map Grid.toRows)
private def box10544_2_gram2_left : Option (Grid 12) := box10544_2_gram2_leftRows.map Grid.ofRows
private theorem box10544_2_gram2_left_eq : splitChild? row10544Orientation.signs box10544_2_gram1_left 0 0 7 8 (66588335732533) false = box10544_2_gram2_left := by decide +kernel

private def box10544_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram1_left 0 0 7 8 (66588335732533) true).map Grid.toRows)
private def box10544_2_gram2_right : Option (Grid 12) := box10544_2_gram2_rightRows.map Grid.ofRows
private theorem box10544_2_gram2_right_eq : splitChild? row10544Orientation.signs box10544_2_gram1_left 0 0 7 8 (66588335732533) true = box10544_2_gram2_right := by decide +kernel

private def box10544_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram2_left.bind (run row10544Orientation.signs 24 0x708660b48694809487b3b073906292b140b164b0b4806498b387b98660b4869487b3b183b07364b0b387b08770838173))).map Grid.toRows)
private def box10544_2_gram3_run0 : Option (Grid 12) := box10544_2_gram3_run0Rows.map Grid.ofRows
private theorem box10544_2_gram3_run0_eq : (box10544_2_gram2_left.bind (run row10544Orientation.signs 24 0x708660b48694809487b3b073906292b140b164b0b4806498b387b98660b4869487b3b183b07364b0b387b08770838173)) = box10544_2_gram3_run0 := by decide +kernel

private theorem box10544_2_gram3_run : box10544_2_gram2_left.bind (run row10544Orientation.signs 24 0x708660b48694809487b3b073906292b140b164b0b4806498b387b98660b4869487b3b183b07364b0b387b08770838173) = box10544_2_gram3_run0 :=
  box10544_2_gram3_run0_eq

def box10544_2_gram3 : Tree 12 := .close 24 0x708660b48694809487b3b073906292b140b164b0b4806498b387b98660b4869487b3b183b07364b0b387b08770838173
private theorem box10544_2_gram3_checked : box10544_2_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_2_gram3_run (by decide +kernel)

private def box10544_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram2_right.bind (run row10544Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10544_2_gram4_run0 : Option (Grid 12) := box10544_2_gram4_run0Rows.map Grid.ofRows
private theorem box10544_2_gram4_run0_eq : (box10544_2_gram2_right.bind (run row10544Orientation.signs 1 0x6487)) = box10544_2_gram4_run0 := by decide +kernel

private theorem box10544_2_gram4_run : box10544_2_gram2_right.bind (run row10544Orientation.signs 1 0x6487) = box10544_2_gram4_run0 :=
  box10544_2_gram4_run0_eq

private def box10544_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram4_run0 0 0 4 7 (-138859033877134) false).map Grid.toRows)
private def box10544_2_gram4_left : Option (Grid 12) := box10544_2_gram4_leftRows.map Grid.ofRows
private theorem box10544_2_gram4_left_eq : splitChild? row10544Orientation.signs box10544_2_gram4_run0 0 0 4 7 (-138859033877134) false = box10544_2_gram4_left := by decide +kernel

private def box10544_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram4_run0 0 0 4 7 (-138859033877134) true).map Grid.toRows)
private def box10544_2_gram4_right : Option (Grid 12) := box10544_2_gram4_rightRows.map Grid.ofRows
private theorem box10544_2_gram4_right_eq : splitChild? row10544Orientation.signs box10544_2_gram4_run0 0 0 4 7 (-138859033877134) true = box10544_2_gram4_right := by decide +kernel

private def box10544_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram4_left.bind (run row10544Orientation.signs 1 0x8174))).map Grid.toRows)
private def box10544_2_gram5_run0 : Option (Grid 12) := box10544_2_gram5_run0Rows.map Grid.ofRows
private theorem box10544_2_gram5_run0_eq : (box10544_2_gram4_left.bind (run row10544Orientation.signs 1 0x8174)) = box10544_2_gram5_run0 := by decide +kernel

private theorem box10544_2_gram5_run : box10544_2_gram4_left.bind (run row10544Orientation.signs 1 0x8174) = box10544_2_gram5_run0 :=
  box10544_2_gram5_run0_eq

def box10544_2_gram5 : Tree 12 := .close 1 0x8174
private theorem box10544_2_gram5_checked : box10544_2_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_2_gram5_run (by decide +kernel)

private def box10544_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram4_right.bind (run row10544Orientation.signs 29 0x649886944031431064988694403143106498869464988694649886944031431064988694649886946498869443919031649886949184b1748174))).map Grid.toRows)
private def box10544_2_gram6_run0 : Option (Grid 12) := box10544_2_gram6_run0Rows.map Grid.ofRows
private theorem box10544_2_gram6_run0_eq : (box10544_2_gram4_right.bind (run row10544Orientation.signs 29 0x649886944031431064988694403143106498869464988694649886944031431064988694649886946498869443919031649886949184b1748174)) = box10544_2_gram6_run0 := by decide +kernel

private theorem box10544_2_gram6_run : box10544_2_gram4_right.bind (run row10544Orientation.signs 29 0x649886944031431064988694403143106498869464988694649886944031431064988694649886946498869443919031649886949184b1748174) = box10544_2_gram6_run0 :=
  box10544_2_gram6_run0_eq

private def box10544_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram6_run0 0 0 7 8 (89639644920329) false).map Grid.toRows)
private def box10544_2_gram6_left : Option (Grid 12) := box10544_2_gram6_leftRows.map Grid.ofRows
private theorem box10544_2_gram6_left_eq : splitChild? row10544Orientation.signs box10544_2_gram6_run0 0 0 7 8 (89639644920329) false = box10544_2_gram6_left := by decide +kernel

private def box10544_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram6_run0 0 0 7 8 (89639644920329) true).map Grid.toRows)
private def box10544_2_gram6_right : Option (Grid 12) := box10544_2_gram6_rightRows.map Grid.ofRows
private theorem box10544_2_gram6_right_eq : splitChild? row10544Orientation.signs box10544_2_gram6_run0 0 0 7 8 (89639644920329) true = box10544_2_gram6_right := by decide +kernel

private def box10544_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram6_left.bind (run row10544Orientation.signs 29 0x304140988094906292b143914031b9409130931043104098b9868694906292b164b06498b98660b48694b183b073b94364986487b38786947083))).map Grid.toRows)
private def box10544_2_gram7_run0 : Option (Grid 12) := box10544_2_gram7_run0Rows.map Grid.ofRows
private theorem box10544_2_gram7_run0_eq : (box10544_2_gram6_left.bind (run row10544Orientation.signs 29 0x304140988094906292b143914031b9409130931043104098b9868694906292b164b06498b98660b48694b183b073b94364986487b38786947083)) = box10544_2_gram7_run0 := by decide +kernel

private theorem box10544_2_gram7_run : box10544_2_gram6_left.bind (run row10544Orientation.signs 29 0x304140988094906292b143914031b9409130931043104098b9868694906292b164b06498b98660b48694b183b073b94364986487b38786947083) = box10544_2_gram7_run0 :=
  box10544_2_gram7_run0_eq

def box10544_2_gram7 : Tree 12 := .close 29 0x304140988094906292b143914031b9409130931043104098b9868694906292b164b06498b98660b48694b183b073b94364986487b38786947083
private theorem box10544_2_gram7_checked : box10544_2_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box10544_2_gram7_run (by decide +kernel)

private def box10544_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram6_right.bind (run row10544Orientation.signs 12 0x906292319031324042b64296927164879784918460848174))).map Grid.toRows)
private def box10544_2_gram8_run0 : Option (Grid 12) := box10544_2_gram8_run0Rows.map Grid.ofRows
private theorem box10544_2_gram8_run0_eq : (box10544_2_gram6_right.bind (run row10544Orientation.signs 12 0x906292319031324042b64296927164879784918460848174)) = box10544_2_gram8_run0 := by decide +kernel

private theorem box10544_2_gram8_run : box10544_2_gram6_right.bind (run row10544Orientation.signs 12 0x906292319031324042b64296927164879784918460848174) = box10544_2_gram8_run0 :=
  box10544_2_gram8_run0_eq

def box10544_2_gram8 : Tree 12 := .close 12 0x906292319031324042b64296927164879784918460848174
private theorem box10544_2_gram8_checked : box10544_2_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_2_gram8_run (by decide +kernel)

def box10544_2_gram6 : Tree 12 := .split 29 0x649886944031431064988694403143106498869464988694649886944031431064988694649886946498869443919031649886949184b1748174 7 8 (89639644920329) box10544_2_gram7 box10544_2_gram8
private theorem box10544_2_gram6_checked : box10544_2_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_2_gram6_run box10544_2_gram6_left_eq box10544_2_gram6_right_eq box10544_2_gram7_checked box10544_2_gram8_checked

def box10544_2_gram4 : Tree 12 := .split 1 0x6487 4 7 (-138859033877134) box10544_2_gram5 box10544_2_gram6
private theorem box10544_2_gram4_checked : box10544_2_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_2_gram4_run box10544_2_gram4_left_eq box10544_2_gram4_right_eq box10544_2_gram5_checked box10544_2_gram6_checked

def box10544_2_gram2 : Tree 12 := .split 0 0x0 7 8 (66588335732533) box10544_2_gram3 box10544_2_gram4
private theorem box10544_2_gram2_checked : box10544_2_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_2_gram2_run box10544_2_gram2_left_eq box10544_2_gram2_right_eq box10544_2_gram3_checked box10544_2_gram4_checked

private theorem box10544_2_gram9_run : box10544_2_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_2_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_2_gram1_right

private def box10544_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram1_right 0 0 7 8 (66588335732533) false).map Grid.toRows)
private def box10544_2_gram9_left : Option (Grid 12) := box10544_2_gram9_leftRows.map Grid.ofRows
private theorem box10544_2_gram9_left_eq : splitChild? row10544Orientation.signs box10544_2_gram1_right 0 0 7 8 (66588335732533) false = box10544_2_gram9_left := by decide +kernel

private def box10544_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram1_right 0 0 7 8 (66588335732533) true).map Grid.toRows)
private def box10544_2_gram9_right : Option (Grid 12) := box10544_2_gram9_rightRows.map Grid.ofRows
private theorem box10544_2_gram9_right_eq : splitChild? row10544Orientation.signs box10544_2_gram1_right 0 0 7 8 (66588335732533) true = box10544_2_gram9_right := by decide +kernel

private def box10544_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram9_left.bind (run row10544Orientation.signs 18 0x907660b497849084976440b164b0b48064988694b183b07364b07480b387b08770838173))).map Grid.toRows)
private def box10544_2_gram10_run0 : Option (Grid 12) := box10544_2_gram10_run0Rows.map Grid.ofRows
private theorem box10544_2_gram10_run0_eq : (box10544_2_gram9_left.bind (run row10544Orientation.signs 18 0x907660b497849084976440b164b0b48064988694b183b07364b07480b387b08770838173)) = box10544_2_gram10_run0 := by decide +kernel

private theorem box10544_2_gram10_run : box10544_2_gram9_left.bind (run row10544Orientation.signs 18 0x907660b497849084976440b164b0b48064988694b183b07364b07480b387b08770838173) = box10544_2_gram10_run0 :=
  box10544_2_gram10_run0_eq

def box10544_2_gram10 : Tree 12 := .close 18 0x907660b497849084976440b164b0b48064988694b183b07364b07480b387b08770838173
private theorem box10544_2_gram10_checked : box10544_2_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_2_gram10_run (by decide +kernel)

private def box10544_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram9_right.bind (run row10544Orientation.signs 1 0xb387))).map Grid.toRows)
private def box10544_2_gram11_run0 : Option (Grid 12) := box10544_2_gram11_run0Rows.map Grid.ofRows
private theorem box10544_2_gram11_run0_eq : (box10544_2_gram9_right.bind (run row10544Orientation.signs 1 0xb387)) = box10544_2_gram11_run0 := by decide +kernel

private theorem box10544_2_gram11_run : box10544_2_gram9_right.bind (run row10544Orientation.signs 1 0xb387) = box10544_2_gram11_run0 :=
  box10544_2_gram11_run0_eq

private def box10544_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram11_run0 0 0 4 7 (-58683023458755) false).map Grid.toRows)
private def box10544_2_gram11_left : Option (Grid 12) := box10544_2_gram11_leftRows.map Grid.ofRows
private theorem box10544_2_gram11_left_eq : splitChild? row10544Orientation.signs box10544_2_gram11_run0 0 0 4 7 (-58683023458755) false = box10544_2_gram11_left := by decide +kernel

private def box10544_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram11_run0 0 0 4 7 (-58683023458755) true).map Grid.toRows)
private def box10544_2_gram11_right : Option (Grid 12) := box10544_2_gram11_rightRows.map Grid.ofRows
private theorem box10544_2_gram11_right_eq : splitChild? row10544Orientation.signs box10544_2_gram11_run0 0 0 4 7 (-58683023458755) true = box10544_2_gram11_right := by decide +kernel

private theorem box10544_2_gram12_run : box10544_2_gram11_left.bind (run row10544Orientation.signs 0 0x0) = box10544_2_gram11_left :=
  run_from_zero row10544Orientation.signs 0 box10544_2_gram11_left

private def box10544_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram11_left 0 0 7 8 (89639644920329) false).map Grid.toRows)
private def box10544_2_gram12_left : Option (Grid 12) := box10544_2_gram12_leftRows.map Grid.ofRows
private theorem box10544_2_gram12_left_eq : splitChild? row10544Orientation.signs box10544_2_gram11_left 0 0 7 8 (89639644920329) false = box10544_2_gram12_left := by decide +kernel

private def box10544_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram11_left 0 0 7 8 (89639644920329) true).map Grid.toRows)
private def box10544_2_gram12_right : Option (Grid 12) := box10544_2_gram12_rightRows.map Grid.ofRows
private theorem box10544_2_gram12_right_eq : splitChild? row10544Orientation.signs box10544_2_gram11_left 0 0 7 8 (89639644920329) true = box10544_2_gram12_right := by decide +kernel

private def box10544_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram12_left.bind (run row10544Orientation.signs 28 0x4098809490629271976161b0613063b8729661b460b4927161306498729660b4869492b16498b986869464b0b183b073b387978470838173))).map Grid.toRows)
private def box10544_2_gram13_run0 : Option (Grid 12) := box10544_2_gram13_run0Rows.map Grid.ofRows
private theorem box10544_2_gram13_run0_eq : (box10544_2_gram12_left.bind (run row10544Orientation.signs 28 0x4098809490629271976161b0613063b8729661b460b4927161306498729660b4869492b16498b986869464b0b183b073b387978470838173)) = box10544_2_gram13_run0 := by decide +kernel

private theorem box10544_2_gram13_run : box10544_2_gram12_left.bind (run row10544Orientation.signs 28 0x4098809490629271976161b0613063b8729661b460b4927161306498729660b4869492b16498b986869464b0b183b073b387978470838173) = box10544_2_gram13_run0 :=
  box10544_2_gram13_run0_eq

def box10544_2_gram13 : Tree 12 := .close 28 0x4098809490629271976161b0613063b8729661b460b4927161306498729660b4869492b16498b986869464b0b183b073b387978470838173
private theorem box10544_2_gram13_checked : box10544_2_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box10544_2_gram13_run (by decide +kernel)

private def box10544_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram12_right.bind (run row10544Orientation.signs 7 0x649886b9b073b9439271b3879784))).map Grid.toRows)
private def box10544_2_gram14_run0 : Option (Grid 12) := box10544_2_gram14_run0Rows.map Grid.ofRows
private theorem box10544_2_gram14_run0_eq : (box10544_2_gram12_right.bind (run row10544Orientation.signs 7 0x649886b9b073b9439271b3879784)) = box10544_2_gram14_run0 := by decide +kernel

private theorem box10544_2_gram14_run : box10544_2_gram12_right.bind (run row10544Orientation.signs 7 0x649886b9b073b9439271b3879784) = box10544_2_gram14_run0 :=
  box10544_2_gram14_run0_eq

private def box10544_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram14_run0 0 0 4 7 (-80147770226189) false).map Grid.toRows)
private def box10544_2_gram14_left : Option (Grid 12) := box10544_2_gram14_leftRows.map Grid.ofRows
private theorem box10544_2_gram14_left_eq : splitChild? row10544Orientation.signs box10544_2_gram14_run0 0 0 4 7 (-80147770226189) false = box10544_2_gram14_left := by decide +kernel

private def box10544_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram14_run0 0 0 4 7 (-80147770226189) true).map Grid.toRows)
private def box10544_2_gram14_right : Option (Grid 12) := box10544_2_gram14_rightRows.map Grid.ofRows
private theorem box10544_2_gram14_right_eq : splitChild? row10544Orientation.signs box10544_2_gram14_run0 0 0 4 7 (-80147770226189) true = box10544_2_gram14_right := by decide +kernel

private def box10544_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram14_left.bind (run row10544Orientation.signs 16 0x304140988094906292b1b9868694608464988694b183649864878674b1748174))).map Grid.toRows)
private def box10544_2_gram15_run0 : Option (Grid 12) := box10544_2_gram15_run0Rows.map Grid.ofRows
private theorem box10544_2_gram15_run0_eq : (box10544_2_gram14_left.bind (run row10544Orientation.signs 16 0x304140988094906292b1b9868694608464988694b183649864878674b1748174)) = box10544_2_gram15_run0 := by decide +kernel

private theorem box10544_2_gram15_run : box10544_2_gram14_left.bind (run row10544Orientation.signs 16 0x304140988094906292b1b9868694608464988694b183649864878674b1748174) = box10544_2_gram15_run0 :=
  box10544_2_gram15_run0_eq

def box10544_2_gram15 : Tree 12 := .close 16 0x304140988094906292b1b9868694608464988694b183649864878674b1748174
private theorem box10544_2_gram15_checked : box10544_2_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box10544_2_gram15_run (by decide +kernel)

private def box10544_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram14_right.bind (run row10544Orientation.signs 16 0x409880949062927140314310729660b4918481439271403143b7729697848174))).map Grid.toRows)
private def box10544_2_gram16_run0 : Option (Grid 12) := box10544_2_gram16_run0Rows.map Grid.ofRows
private theorem box10544_2_gram16_run0_eq : (box10544_2_gram14_right.bind (run row10544Orientation.signs 16 0x409880949062927140314310729660b4918481439271403143b7729697848174)) = box10544_2_gram16_run0 := by decide +kernel

private theorem box10544_2_gram16_run : box10544_2_gram14_right.bind (run row10544Orientation.signs 16 0x409880949062927140314310729660b4918481439271403143b7729697848174) = box10544_2_gram16_run0 :=
  box10544_2_gram16_run0_eq

def box10544_2_gram16 : Tree 12 := .close 16 0x409880949062927140314310729660b4918481439271403143b7729697848174
private theorem box10544_2_gram16_checked : box10544_2_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box10544_2_gram16_run (by decide +kernel)

def box10544_2_gram14 : Tree 12 := .split 7 0x649886b9b073b9439271b3879784 4 7 (-80147770226189) box10544_2_gram15 box10544_2_gram16
private theorem box10544_2_gram14_checked : box10544_2_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box10544_2_gram14_run box10544_2_gram14_left_eq box10544_2_gram14_right_eq box10544_2_gram15_checked box10544_2_gram16_checked

def box10544_2_gram12 : Tree 12 := .split 0 0x0 7 8 (89639644920329) box10544_2_gram13 box10544_2_gram14
private theorem box10544_2_gram12_checked : box10544_2_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box10544_2_gram12_run box10544_2_gram12_left_eq box10544_2_gram12_right_eq box10544_2_gram13_checked box10544_2_gram14_checked

private def box10544_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram11_right.bind (run row10544Orientation.signs 9 0x907660b49784908470848041403143b78174))).map Grid.toRows)
private def box10544_2_gram17_run0 : Option (Grid 12) := box10544_2_gram17_run0Rows.map Grid.ofRows
private theorem box10544_2_gram17_run0_eq : (box10544_2_gram11_right.bind (run row10544Orientation.signs 9 0x907660b49784908470848041403143b78174)) = box10544_2_gram17_run0 := by decide +kernel

private theorem box10544_2_gram17_run : box10544_2_gram11_right.bind (run row10544Orientation.signs 9 0x907660b49784908470848041403143b78174) = box10544_2_gram17_run0 :=
  box10544_2_gram17_run0_eq

def box10544_2_gram17 : Tree 12 := .close 9 0x907660b49784908470848041403143b78174
private theorem box10544_2_gram17_checked : box10544_2_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box10544_2_gram17_run (by decide +kernel)

def box10544_2_gram11 : Tree 12 := .split 1 0xb387 4 7 (-58683023458755) box10544_2_gram12 box10544_2_gram17
private theorem box10544_2_gram11_checked : box10544_2_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box10544_2_gram11_run box10544_2_gram11_left_eq box10544_2_gram11_right_eq box10544_2_gram12_checked box10544_2_gram17_checked

def box10544_2_gram9 : Tree 12 := .split 0 0x0 7 8 (66588335732533) box10544_2_gram10 box10544_2_gram11
private theorem box10544_2_gram9_checked : box10544_2_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_2_gram9_run box10544_2_gram9_left_eq box10544_2_gram9_right_eq box10544_2_gram10_checked box10544_2_gram11_checked

def box10544_2_gram1 : Tree 12 := .split 13 0x6498b0434031431086b9b073b94340314310b387708340314310 4 7 (-101612516993623) box10544_2_gram2 box10544_2_gram9
private theorem box10544_2_gram1_checked : box10544_2_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_2_gram1_run box10544_2_gram1_left_eq box10544_2_gram1_right_eq box10544_2_gram2_checked box10544_2_gram9_checked

private def box10544_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram0_right.bind (run row10544Orientation.signs 12 0x4310649881434031431086b9b9434031431075a840314310))).map Grid.toRows)
private def box10544_2_gram18_run0 : Option (Grid 12) := box10544_2_gram18_run0Rows.map Grid.ofRows
private theorem box10544_2_gram18_run0_eq : (box10544_2_gram0_right.bind (run row10544Orientation.signs 12 0x4310649881434031431086b9b9434031431075a840314310)) = box10544_2_gram18_run0 := by decide +kernel

private theorem box10544_2_gram18_run : box10544_2_gram0_right.bind (run row10544Orientation.signs 12 0x4310649881434031431086b9b9434031431075a840314310) = box10544_2_gram18_run0 :=
  box10544_2_gram18_run0_eq

private def box10544_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram18_run0 0 0 4 7 (-76270723244975) false).map Grid.toRows)
private def box10544_2_gram18_left : Option (Grid 12) := box10544_2_gram18_leftRows.map Grid.ofRows
private theorem box10544_2_gram18_left_eq : splitChild? row10544Orientation.signs box10544_2_gram18_run0 0 0 4 7 (-76270723244975) false = box10544_2_gram18_left := by decide +kernel

private def box10544_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram18_run0 0 0 4 7 (-76270723244975) true).map Grid.toRows)
private def box10544_2_gram18_right : Option (Grid 12) := box10544_2_gram18_rightRows.map Grid.ofRows
private theorem box10544_2_gram18_right_eq : splitChild? row10544Orientation.signs box10544_2_gram18_run0 0 0 4 7 (-76270723244975) true = box10544_2_gram18_right := by decide +kernel

private def box10544_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram18_left.bind (run row10544Orientation.signs 23 0x2096609490629231903140313240649842b642968694608443919271649864879784918486748174718387417480))).map Grid.toRows)
private def box10544_2_gram19_run0 : Option (Grid 12) := box10544_2_gram19_run0Rows.map Grid.ofRows
private theorem box10544_2_gram19_run0_eq : (box10544_2_gram18_left.bind (run row10544Orientation.signs 23 0x2096609490629231903140313240649842b642968694608443919271649864879784918486748174718387417480)) = box10544_2_gram19_run0 := by decide +kernel

private theorem box10544_2_gram19_run : box10544_2_gram18_left.bind (run row10544Orientation.signs 23 0x2096609490629231903140313240649842b642968694608443919271649864879784918486748174718387417480) = box10544_2_gram19_run0 :=
  box10544_2_gram19_run0_eq

def box10544_2_gram19 : Tree 12 := .close 23 0x2096609490629231903140313240649842b642968694608443919271649864879784918486748174718387417480
private theorem box10544_2_gram19_checked : box10544_2_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box10544_2_gram19_run (by decide +kernel)

private def box10544_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram18_right.bind (run row10544Orientation.signs 2 0x71838794))).map Grid.toRows)
private def box10544_2_gram20_run0 : Option (Grid 12) := box10544_2_gram20_run0Rows.map Grid.ofRows
private theorem box10544_2_gram20_run0_eq : (box10544_2_gram18_right.bind (run row10544Orientation.signs 2 0x71838794)) = box10544_2_gram20_run0 := by decide +kernel

private theorem box10544_2_gram20_run : box10544_2_gram18_right.bind (run row10544Orientation.signs 2 0x71838794) = box10544_2_gram20_run0 :=
  box10544_2_gram20_run0_eq

private def box10544_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram20_run0 0 0 7 8 (147190551790691) false).map Grid.toRows)
private def box10544_2_gram20_left : Option (Grid 12) := box10544_2_gram20_leftRows.map Grid.ofRows
private theorem box10544_2_gram20_left_eq : splitChild? row10544Orientation.signs box10544_2_gram20_run0 0 0 7 8 (147190551790691) false = box10544_2_gram20_left := by decide +kernel

private def box10544_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram20_run0 0 0 7 8 (147190551790691) true).map Grid.toRows)
private def box10544_2_gram20_right : Option (Grid 12) := box10544_2_gram20_rightRows.map Grid.ofRows
private theorem box10544_2_gram20_right_eq : splitChild? row10544Orientation.signs box10544_2_gram20_run0 0 0 7 8 (147190551790691) true = box10544_2_gram20_right := by decide +kernel

private def box10544_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram20_left.bind (run row10544Orientation.signs 9 0x649886b9b98686b9b971b174b183b943b387))).map Grid.toRows)
private def box10544_2_gram21_run0 : Option (Grid 12) := box10544_2_gram21_run0Rows.map Grid.ofRows
private theorem box10544_2_gram21_run0_eq : (box10544_2_gram20_left.bind (run row10544Orientation.signs 9 0x649886b9b98686b9b971b174b183b943b387)) = box10544_2_gram21_run0 := by decide +kernel

private theorem box10544_2_gram21_run : box10544_2_gram20_left.bind (run row10544Orientation.signs 9 0x649886b9b98686b9b971b174b183b943b387) = box10544_2_gram21_run0 :=
  box10544_2_gram21_run0_eq

private def box10544_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram21_run0 0 0 4 7 (-46012126584431) false).map Grid.toRows)
private def box10544_2_gram21_left : Option (Grid 12) := box10544_2_gram21_leftRows.map Grid.ofRows
private theorem box10544_2_gram21_left_eq : splitChild? row10544Orientation.signs box10544_2_gram21_run0 0 0 4 7 (-46012126584431) false = box10544_2_gram21_left := by decide +kernel

private def box10544_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram21_run0 0 0 4 7 (-46012126584431) true).map Grid.toRows)
private def box10544_2_gram21_right : Option (Grid 12) := box10544_2_gram21_rightRows.map Grid.ofRows
private theorem box10544_2_gram21_right_eq : splitChild? row10544Orientation.signs box10544_2_gram21_run0 0 0 4 7 (-46012126584431) true = box10544_2_gram21_right := by decide +kernel

private def box10544_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram21_left.bind (run row10544Orientation.signs 18 0x649886946084649886946498869464988694649886946498869464988694927164879784))).map Grid.toRows)
private def box10544_2_gram22_run0 : Option (Grid 12) := box10544_2_gram22_run0Rows.map Grid.ofRows
private theorem box10544_2_gram22_run0_eq : (box10544_2_gram21_left.bind (run row10544Orientation.signs 18 0x649886946084649886946498869464988694649886946498869464988694927164879784)) = box10544_2_gram22_run0 := by decide +kernel

private theorem box10544_2_gram22_run : box10544_2_gram21_left.bind (run row10544Orientation.signs 18 0x649886946084649886946498869464988694649886946498869464988694927164879784) = box10544_2_gram22_run0 :=
  box10544_2_gram22_run0_eq

private def box10544_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram22_run0 0 0 7 8 (129940752949408) false).map Grid.toRows)
private def box10544_2_gram22_left : Option (Grid 12) := box10544_2_gram22_leftRows.map Grid.ofRows
private theorem box10544_2_gram22_left_eq : splitChild? row10544Orientation.signs box10544_2_gram22_run0 0 0 7 8 (129940752949408) false = box10544_2_gram22_left := by decide +kernel

private def box10544_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_2_gram22_run0 0 0 7 8 (129940752949408) true).map Grid.toRows)
private def box10544_2_gram22_right : Option (Grid 12) := box10544_2_gram22_rightRows.map Grid.ofRows
private theorem box10544_2_gram22_right_eq : splitChild? row10544Orientation.signs box10544_2_gram22_run0 0 0 7 8 (129940752949408) true = box10544_2_gram22_right := by decide +kernel

private def box10544_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram22_left.bind (run row10544Orientation.signs 32 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7908460847183b94381439062927140314310b498b98660847183b9438143403143b7b387))).map Grid.toRows)
private def box10544_2_gram23_run0 : Option (Grid 12) := box10544_2_gram23_run0Rows.map Grid.ofRows
private theorem box10544_2_gram23_run0_eq : (box10544_2_gram22_left.bind (run row10544Orientation.signs 32 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7908460847183b94381439062927140314310b498b98660847183b9438143403143b7b387)) = box10544_2_gram23_run0 := by decide +kernel

private def box10544_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram23_run0.bind (run row10544Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box10544_2_gram23_run32 : Option (Grid 12) := box10544_2_gram23_run32Rows.map Grid.ofRows
private theorem box10544_2_gram23_run32_eq : (box10544_2_gram23_run0.bind (run row10544Orientation.signs 2 0x43104098)) = box10544_2_gram23_run32 := by decide +kernel

private theorem box10544_2_gram23_run : box10544_2_gram22_left.bind (run row10544Orientation.signs 34 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7908460847183b94381439062927140314310b498b98660847183b9438143403143b7b387) = box10544_2_gram23_run32 :=
  run_from_eq row10544Orientation.signs 32 2 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7908460847183b94381439062927140314310b498b98660847183b9438143403143b7b387 box10544_2_gram23_run0_eq (box10544_2_gram23_run32_eq)

def box10544_2_gram23 : Tree 12 := .close 34 0x4310409843b7809480739062709192719741903140319130431093b8b49843b7908460847183b94381439062927140314310b498b98660847183b9438143403143b7b387
private theorem box10544_2_gram23_checked : box10544_2_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_2_gram23_run (by decide +kernel)

private def box10544_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram22_right.bind (run row10544Orientation.signs 17 0x90848073906270919271403143b872a8b498b387b986978460848674917471839062))).map Grid.toRows)
private def box10544_2_gram24_run0 : Option (Grid 12) := box10544_2_gram24_run0Rows.map Grid.ofRows
private theorem box10544_2_gram24_run0_eq : (box10544_2_gram22_right.bind (run row10544Orientation.signs 17 0x90848073906270919271403143b872a8b498b387b986978460848674917471839062)) = box10544_2_gram24_run0 := by decide +kernel

private theorem box10544_2_gram24_run : box10544_2_gram22_right.bind (run row10544Orientation.signs 17 0x90848073906270919271403143b872a8b498b387b986978460848674917471839062) = box10544_2_gram24_run0 :=
  box10544_2_gram24_run0_eq

def box10544_2_gram24 : Tree 12 := .close 17 0x90848073906270919271403143b872a8b498b387b986978460848674917471839062
private theorem box10544_2_gram24_checked : box10544_2_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_2_gram24_run (by decide +kernel)

def box10544_2_gram22 : Tree 12 := .split 18 0x649886946084649886946498869464988694649886946498869464988694927164879784 7 8 (129940752949408) box10544_2_gram23 box10544_2_gram24
private theorem box10544_2_gram22_checked : box10544_2_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box10544_2_gram22_run box10544_2_gram22_left_eq box10544_2_gram22_right_eq box10544_2_gram23_checked box10544_2_gram24_checked

private def box10544_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram21_right.bind (run row10544Orientation.signs 27 0x705272909740709490848074807370439062923140313240431042106084917464b371838143403186b963b843b742a79784b974b374))).map Grid.toRows)
private def box10544_2_gram25_run0 : Option (Grid 12) := box10544_2_gram25_run0Rows.map Grid.ofRows
private theorem box10544_2_gram25_run0_eq : (box10544_2_gram21_right.bind (run row10544Orientation.signs 27 0x705272909740709490848074807370439062923140313240431042106084917464b371838143403186b963b843b742a79784b974b374)) = box10544_2_gram25_run0 := by decide +kernel

private theorem box10544_2_gram25_run : box10544_2_gram21_right.bind (run row10544Orientation.signs 27 0x705272909740709490848074807370439062923140313240431042106084917464b371838143403186b963b843b742a79784b974b374) = box10544_2_gram25_run0 :=
  box10544_2_gram25_run0_eq

def box10544_2_gram25 : Tree 12 := .close 27 0x705272909740709490848074807370439062923140313240431042106084917464b371838143403186b963b843b742a79784b974b374
private theorem box10544_2_gram25_checked : box10544_2_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box10544_2_gram25_run (by decide +kernel)

def box10544_2_gram21 : Tree 12 := .split 9 0x649886b9b98686b9b971b174b183b943b387 4 7 (-46012126584431) box10544_2_gram22 box10544_2_gram25
private theorem box10544_2_gram21_checked : box10544_2_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box10544_2_gram21_run box10544_2_gram21_left_eq box10544_2_gram21_right_eq box10544_2_gram22_checked box10544_2_gram25_checked

private def box10544_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_2_gram20_right.bind (run row10544Orientation.signs 13 0x9062927197b872a690846084b943403143b8649886a7a687b387))).map Grid.toRows)
private def box10544_2_gram26_run0 : Option (Grid 12) := box10544_2_gram26_run0Rows.map Grid.ofRows
private theorem box10544_2_gram26_run0_eq : (box10544_2_gram20_right.bind (run row10544Orientation.signs 13 0x9062927197b872a690846084b943403143b8649886a7a687b387)) = box10544_2_gram26_run0 := by decide +kernel

private theorem box10544_2_gram26_run : box10544_2_gram20_right.bind (run row10544Orientation.signs 13 0x9062927197b872a690846084b943403143b8649886a7a687b387) = box10544_2_gram26_run0 :=
  box10544_2_gram26_run0_eq

def box10544_2_gram26 : Tree 12 := .close 13 0x9062927197b872a690846084b943403143b8649886a7a687b387
private theorem box10544_2_gram26_checked : box10544_2_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box10544_2_gram26_run (by decide +kernel)

def box10544_2_gram20 : Tree 12 := .split 2 0x71838794 7 8 (147190551790691) box10544_2_gram21 box10544_2_gram26
private theorem box10544_2_gram20_checked : box10544_2_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box10544_2_gram20_run box10544_2_gram20_left_eq box10544_2_gram20_right_eq box10544_2_gram21_checked box10544_2_gram26_checked

def box10544_2_gram18 : Tree 12 := .split 12 0x4310649881434031431086b9b9434031431075a840314310 4 7 (-76270723244975) box10544_2_gram19 box10544_2_gram20
private theorem box10544_2_gram18_checked : box10544_2_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_2_gram18_run box10544_2_gram18_left_eq box10544_2_gram18_right_eq box10544_2_gram19_checked box10544_2_gram20_checked

def box10544_2_gram0 : Tree 12 := .split 27 0x21303210b265403121304310321065b292314031213043103210b2657093903140312130321085b682b665b243919041403121303210 7 8 (112690954108126) box10544_2_gram1 box10544_2_gram18
private theorem box10544_2_gram0_checked : box10544_2_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_2_start = true :=
  Tree.checkToFrom_split_eq box10544_2_gram0_run box10544_2_gram0_left_eq box10544_2_gram0_right_eq box10544_2_gram1_checked box10544_2_gram18_checked

def box10544_2 : CoherenceTree 12 := .box box10544_2_gram0

theorem box10544_2_checked : box10544_2.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box10544_2_gram0)
    box10544_2_start_eq box10544_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
