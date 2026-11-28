module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box01.Bounds

/-! # Gram checks for row 22839 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram0_right.bind (run row22839Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box22839_1_gram16_run0 : Option (Grid 12) := box22839_1_gram16_run0Rows.map Grid.ofRows
private theorem box22839_1_gram16_run0_eq : (box22839_1_gram0_right.bind (run row22839Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box22839_1_gram16_run0 := by decide +kernel

private theorem box22839_1_gram16_run : box22839_1_gram0_right.bind (run row22839Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box22839_1_gram16_run0 :=
  box22839_1_gram16_run0_eq

private def box22839_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram16_run0 0 0 4 5 (158265958901298) false).map Grid.toRows)
private def box22839_1_gram16_left : Option (Grid 12) := box22839_1_gram16_leftRows.map Grid.ofRows
private theorem box22839_1_gram16_left_eq : splitChild? row22839Orientation.signs box22839_1_gram16_run0 0 0 4 5 (158265958901298) false = box22839_1_gram16_left := by decide +kernel

private def box22839_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram16_run0 0 0 4 5 (158265958901298) true).map Grid.toRows)
private def box22839_1_gram16_right : Option (Grid 12) := box22839_1_gram16_rightRows.map Grid.ofRows
private theorem box22839_1_gram16_right_eq : splitChild? row22839Orientation.signs box22839_1_gram16_run0 0 0 4 5 (158265958901298) true = box22839_1_gram16_right := by decide +kernel

private theorem box22839_1_gram17_run : box22839_1_gram16_left.bind (run row22839Orientation.signs 0 0x0) = box22839_1_gram16_left :=
  run_from_zero row22839Orientation.signs 0 box22839_1_gram16_left

private def box22839_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram16_left 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box22839_1_gram17_left : Option (Grid 12) := box22839_1_gram17_leftRows.map Grid.ofRows
private theorem box22839_1_gram17_left_eq : splitChild? row22839Orientation.signs box22839_1_gram16_left 0 0 0 5 (161330786046403) false = box22839_1_gram17_left := by decide +kernel

private def box22839_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram16_left 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box22839_1_gram17_right : Option (Grid 12) := box22839_1_gram17_rightRows.map Grid.ofRows
private theorem box22839_1_gram17_right_eq : splitChild? row22839Orientation.signs box22839_1_gram16_left 0 0 0 5 (161330786046403) true = box22839_1_gram17_right := by decide +kernel

private def box22839_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram17_left.bind (run row22839Orientation.signs 32 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540213053206120531032107385b375b265b7a49853a7538053b7526152b0528532753281328271735140518531823150219560b4602150954065402130532053103210a398b3967385b265b062b05140515021649021506540853021303210b2658693635260525021649021506540213053203210605280514051502121506540))).map Grid.toRows)
private def box22839_1_gram18_run0 : Option (Grid 12) := box22839_1_gram18_run0Rows.map Grid.ofRows
private theorem box22839_1_gram18_run0_eq : (box22839_1_gram17_left.bind (run row22839Orientation.signs 32 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540213053206120531032107385b375b265b7a49853a7538053b7526152b0528532753281328271735140518531823150219560b4602150954065402130532053103210a398b3967385b265b062b05140515021649021506540853021303210b2658693635260525021649021506540213053203210605280514051502121506540)) = box22839_1_gram18_run0 := by decide +kernel

private def box22839_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram18_run0.bind (run row22839Orientation.signs 32 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540213053206120531032107385b375b265b7a49853a7538053b7526152b0528532753281328271735140518531823150219560b460215095406540213053205310))).map Grid.toRows)
private def box22839_1_gram18_run32 : Option (Grid 12) := box22839_1_gram18_run32Rows.map Grid.ofRows
private theorem box22839_1_gram18_run32_eq : (box22839_1_gram18_run0.bind (run row22839Orientation.signs 32 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540213053206120531032107385b375b265b7a49853a7538053b7526152b0528532753281328271735140518531823150219560b460215095406540213053205310)) = box22839_1_gram18_run32 := by decide +kernel

private def box22839_1_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram18_run32.bind (run row22839Orientation.signs 32 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540))).map Grid.toRows)
private def box22839_1_gram18_run64 : Option (Grid 12) := box22839_1_gram18_run64Rows.map Grid.ofRows
private theorem box22839_1_gram18_run64_eq : (box22839_1_gram18_run32.bind (run row22839Orientation.signs 32 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540)) = box22839_1_gram18_run64 := by decide +kernel

private def box22839_1_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram18_run64.bind (run row22839Orientation.signs 7 0x8432428182714351425182415321))).map Grid.toRows)
private def box22839_1_gram18_run96 : Option (Grid 12) := box22839_1_gram18_run96Rows.map Grid.ofRows
private theorem box22839_1_gram18_run96_eq : (box22839_1_gram18_run64.bind (run row22839Orientation.signs 7 0x8432428182714351425182415321)) = box22839_1_gram18_run96 := by decide +kernel

private theorem box22839_1_gram18_run : box22839_1_gram17_left.bind (run row22839Orientation.signs 103 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540213053206120531032107385b375b265b7a49853a7538053b7526152b0528532753281328271735140518531823150219560b4602150954065402130532053103210a398b3967385b265b062b05140515021649021506540853021303210b2658693635260525021649021506540213053203210605280514051502121506540) = box22839_1_gram18_run96 :=
  run_from_eq row22839Orientation.signs 32 71 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540213053206120531032107385b375b265b7a49853a7538053b7526152b0528532753281328271735140518531823150219560b4602150954065402130532053103210a398b3967385b265b062b05140515021649021506540853021303210b2658693635260525021649021506540213053203210605280514051502121506540 box22839_1_gram18_run0_eq (run_from_eq row22839Orientation.signs 32 39 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540213053206120531032107385b375b265b7a49853a7538053b7526152b0528532753281328271735140518531823150219560b460215095406540213053205310 box22839_1_gram18_run32_eq (run_from_eq row22839Orientation.signs 32 7 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540 box22839_1_gram18_run64_eq (box22839_1_gram18_run96_eq)))

def box22839_1_gram18 : Tree 12 := .close 103 0x84324281827143514251824153214321425021502130321084ba54baa587b895a7958475b86398539753b35263528532753281328271735185318231862150218690b9609560b460215095406540213053206120531032107385b375b265b7a49853a7538053b7526152b0528532753281328271735140518531823150219560b4602150954065402130532053103210a398b3967385b265b062b05140515021649021506540853021303210b2658693635260525021649021506540213053203210605280514051502121506540
private theorem box22839_1_gram18_checked : box22839_1_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram18_run (by decide +kernel)

private theorem box22839_1_gram19_run : box22839_1_gram17_right.bind (run row22839Orientation.signs 0 0x0) = box22839_1_gram17_right :=
  run_from_zero row22839Orientation.signs 0 box22839_1_gram17_right

private def box22839_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram17_right 0 0 4 5 (135135560875757) false).map Grid.toRows)
private def box22839_1_gram19_left : Option (Grid 12) := box22839_1_gram19_leftRows.map Grid.ofRows
private theorem box22839_1_gram19_left_eq : splitChild? row22839Orientation.signs box22839_1_gram17_right 0 0 4 5 (135135560875757) false = box22839_1_gram19_left := by decide +kernel

private def box22839_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram17_right 0 0 4 5 (135135560875757) true).map Grid.toRows)
private def box22839_1_gram19_right : Option (Grid 12) := box22839_1_gram19_rightRows.map Grid.ofRows
private theorem box22839_1_gram19_right_eq : splitChild? row22839Orientation.signs box22839_1_gram17_right 0 0 4 5 (135135560875757) true = box22839_1_gram19_right := by decide +kernel

private def box22839_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram19_left.bind (run row22839Orientation.signs 2 0x40519541))).map Grid.toRows)
private def box22839_1_gram20_run0 : Option (Grid 12) := box22839_1_gram20_run0Rows.map Grid.ofRows
private theorem box22839_1_gram20_run0_eq : (box22839_1_gram19_left.bind (run row22839Orientation.signs 2 0x40519541)) = box22839_1_gram20_run0 := by decide +kernel

private theorem box22839_1_gram20_run : box22839_1_gram19_left.bind (run row22839Orientation.signs 2 0x40519541) = box22839_1_gram20_run0 :=
  box22839_1_gram20_run0_eq

private def box22839_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram20_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22839_1_gram20_left : Option (Grid 12) := box22839_1_gram20_leftRows.map Grid.ofRows
private theorem box22839_1_gram20_left_eq : splitChild? row22839Orientation.signs box22839_1_gram20_run0 0 0 0 5 (182928770499391) false = box22839_1_gram20_left := by decide +kernel

private def box22839_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram20_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22839_1_gram20_right : Option (Grid 12) := box22839_1_gram20_rightRows.map Grid.ofRows
private theorem box22839_1_gram20_right_eq : splitChild? row22839Orientation.signs box22839_1_gram20_run0 0 0 0 5 (182928770499391) true = box22839_1_gram20_right := by decide +kernel

private def box22839_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram20_left.bind (run row22839Orientation.signs 26 0xb485b8a48574854184bab895b890b960b460b054b062b4608475b265b062649095406540b265b054605280514051853165405310))).map Grid.toRows)
private def box22839_1_gram21_run0 : Option (Grid 12) := box22839_1_gram21_run0Rows.map Grid.ofRows
private theorem box22839_1_gram21_run0_eq : (box22839_1_gram20_left.bind (run row22839Orientation.signs 26 0xb485b8a48574854184bab895b890b960b460b054b062b4608475b265b062649095406540b265b054605280514051853165405310)) = box22839_1_gram21_run0 := by decide +kernel

private theorem box22839_1_gram21_run : box22839_1_gram20_left.bind (run row22839Orientation.signs 26 0xb485b8a48574854184bab895b890b960b460b054b062b4608475b265b062649095406540b265b054605280514051853165405310) = box22839_1_gram21_run0 :=
  box22839_1_gram21_run0_eq

def box22839_1_gram21 : Tree 12 := .close 26 0xb485b8a48574854184bab895b890b960b460b054b062b4608475b265b062649095406540b265b054605280514051853165405310
private theorem box22839_1_gram21_checked : box22839_1_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram21_run (by decide +kernel)

private def box22839_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram20_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_1_gram22_run0 : Option (Grid 12) := box22839_1_gram22_run0Rows.map Grid.ofRows
private theorem box22839_1_gram22_run0_eq : (box22839_1_gram20_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_1_gram22_run0 := by decide +kernel

private theorem box22839_1_gram22_run : box22839_1_gram20_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_1_gram22_run0 :=
  box22839_1_gram22_run0_eq

private def box22839_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram22_run0 0 0 4 5 (123570361862987) false).map Grid.toRows)
private def box22839_1_gram22_left : Option (Grid 12) := box22839_1_gram22_leftRows.map Grid.ofRows
private theorem box22839_1_gram22_left_eq : splitChild? row22839Orientation.signs box22839_1_gram22_run0 0 0 4 5 (123570361862987) false = box22839_1_gram22_left := by decide +kernel

private def box22839_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram22_run0 0 0 4 5 (123570361862987) true).map Grid.toRows)
private def box22839_1_gram22_right : Option (Grid 12) := box22839_1_gram22_rightRows.map Grid.ofRows
private theorem box22839_1_gram22_right_eq : splitChild? row22839Orientation.signs box22839_1_gram22_run0 0 0 4 5 (123570361862987) true = box22839_1_gram22_right := by decide +kernel

private def box22839_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram22_left.bind (run row22839Orientation.signs 2 0xa1544051))).map Grid.toRows)
private def box22839_1_gram23_run0 : Option (Grid 12) := box22839_1_gram23_run0Rows.map Grid.ofRows
private theorem box22839_1_gram23_run0_eq : (box22839_1_gram22_left.bind (run row22839Orientation.signs 2 0xa1544051)) = box22839_1_gram23_run0 := by decide +kernel

private theorem box22839_1_gram23_run : box22839_1_gram22_left.bind (run row22839Orientation.signs 2 0xa1544051) = box22839_1_gram23_run0 :=
  box22839_1_gram23_run0_eq

private def box22839_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram23_run0 0 0 0 5 (193727762725885) false).map Grid.toRows)
private def box22839_1_gram23_left : Option (Grid 12) := box22839_1_gram23_leftRows.map Grid.ofRows
private theorem box22839_1_gram23_left_eq : splitChild? row22839Orientation.signs box22839_1_gram23_run0 0 0 0 5 (193727762725885) false = box22839_1_gram23_left := by decide +kernel

private def box22839_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram23_run0 0 0 0 5 (193727762725885) true).map Grid.toRows)
private def box22839_1_gram23_right : Option (Grid 12) := box22839_1_gram23_rightRows.map Grid.ofRows
private theorem box22839_1_gram23_right_eq : splitChild? row22839Orientation.signs box22839_1_gram23_run0 0 0 0 5 (193727762725885) true = box22839_1_gram23_right := by decide +kernel

private def box22839_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram23_left.bind (run row22839Orientation.signs 27 0x854185ba84baa5b9b895a5b4a532b960b460a240a274b0544253b062a04164903210a795b26560524351405185312150954065405310))).map Grid.toRows)
private def box22839_1_gram24_run0 : Option (Grid 12) := box22839_1_gram24_run0Rows.map Grid.ofRows
private theorem box22839_1_gram24_run0_eq : (box22839_1_gram23_left.bind (run row22839Orientation.signs 27 0x854185ba84baa5b9b895a5b4a532b960b460a240a274b0544253b062a04164903210a795b26560524351405185312150954065405310)) = box22839_1_gram24_run0 := by decide +kernel

private theorem box22839_1_gram24_run : box22839_1_gram23_left.bind (run row22839Orientation.signs 27 0x854185ba84baa5b9b895a5b4a532b960b460a240a274b0544253b062a04164903210a795b26560524351405185312150954065405310) = box22839_1_gram24_run0 :=
  box22839_1_gram24_run0_eq

def box22839_1_gram24 : Tree 12 := .close 27 0x854185ba84baa5b9b895a5b4a532b960b460a240a274b0544253b062a04164903210a795b26560524351405185312150954065405310
private theorem box22839_1_gram24_checked : box22839_1_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram24_run (by decide +kernel)

private def box22839_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram23_right.bind (run row22839Orientation.signs 32 0xa38585a4a574a354a753a5b6a6b5a640a5406540a5b6a054a0836052a5328432a0418021a640a095a274a354a15484303210a398a5b6a6406540a240a0839853425321538532a041802164903210a398a7959754a354735498532153954380328271435140513250215095405310))).map Grid.toRows)
private def box22839_1_gram25_run0 : Option (Grid 12) := box22839_1_gram25_run0Rows.map Grid.ofRows
private theorem box22839_1_gram25_run0_eq : (box22839_1_gram23_right.bind (run row22839Orientation.signs 32 0xa38585a4a574a354a753a5b6a6b5a640a5406540a5b6a054a0836052a5328432a0418021a640a095a274a354a15484303210a398a5b6a6406540a240a0839853425321538532a041802164903210a398a7959754a354735498532153954380328271435140513250215095405310)) = box22839_1_gram25_run0 := by decide +kernel

private def box22839_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram25_run0.bind (run row22839Orientation.signs 23 0xa38585a4a574a354a753a5b6a6b5a640a5406540a5b6a054a0836052a5328432a0418021a640a095a274a354a154))).map Grid.toRows)
private def box22839_1_gram25_run32 : Option (Grid 12) := box22839_1_gram25_run32Rows.map Grid.ofRows
private theorem box22839_1_gram25_run32_eq : (box22839_1_gram25_run0.bind (run row22839Orientation.signs 23 0xa38585a4a574a354a753a5b6a6b5a640a5406540a5b6a054a0836052a5328432a0418021a640a095a274a354a154)) = box22839_1_gram25_run32 := by decide +kernel

private theorem box22839_1_gram25_run : box22839_1_gram23_right.bind (run row22839Orientation.signs 55 0xa38585a4a574a354a753a5b6a6b5a640a5406540a5b6a054a0836052a5328432a0418021a640a095a274a354a15484303210a398a5b6a6406540a240a0839853425321538532a041802164903210a398a7959754a354735498532153954380328271435140513250215095405310) = box22839_1_gram25_run32 :=
  run_from_eq row22839Orientation.signs 32 23 0xa38585a4a574a354a753a5b6a6b5a640a5406540a5b6a054a0836052a5328432a0418021a640a095a274a354a15484303210a398a5b6a6406540a240a0839853425321538532a041802164903210a398a7959754a354735498532153954380328271435140513250215095405310 box22839_1_gram25_run0_eq (box22839_1_gram25_run32_eq)

def box22839_1_gram25 : Tree 12 := .close 55 0xa38585a4a574a354a753a5b6a6b5a640a5406540a5b6a054a0836052a5328432a0418021a640a095a274a354a15484303210a398a5b6a6406540a240a0839853425321538532a041802164903210a398a7959754a354735498532153954380328271435140513250215095405310
private theorem box22839_1_gram25_checked : box22839_1_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box22839_1_gram25_run (by decide +kernel)

def box22839_1_gram23 : Tree 12 := .split 2 0xa1544051 0 5 (193727762725885) box22839_1_gram24 box22839_1_gram25
private theorem box22839_1_gram23_checked : box22839_1_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box22839_1_gram23_run box22839_1_gram23_left_eq box22839_1_gram23_right_eq box22839_1_gram24_checked box22839_1_gram25_checked

private def box22839_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram22_right.bind (run row22839Orientation.signs 7 0xa3989541a041a354a15491434351))).map Grid.toRows)
private def box22839_1_gram26_run0 : Option (Grid 12) := box22839_1_gram26_run0Rows.map Grid.ofRows
private theorem box22839_1_gram26_run0_eq : (box22839_1_gram22_right.bind (run row22839Orientation.signs 7 0xa3989541a041a354a15491434351)) = box22839_1_gram26_run0 := by decide +kernel

private theorem box22839_1_gram26_run : box22839_1_gram22_right.bind (run row22839Orientation.signs 7 0xa3989541a041a354a15491434351) = box22839_1_gram26_run0 :=
  box22839_1_gram26_run0_eq

private def box22839_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram26_run0 0 0 0 5 (193727762725885) false).map Grid.toRows)
private def box22839_1_gram26_left : Option (Grid 12) := box22839_1_gram26_leftRows.map Grid.ofRows
private theorem box22839_1_gram26_left_eq : splitChild? row22839Orientation.signs box22839_1_gram26_run0 0 0 0 5 (193727762725885) false = box22839_1_gram26_left := by decide +kernel

private def box22839_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram26_run0 0 0 0 5 (193727762725885) true).map Grid.toRows)
private def box22839_1_gram26_right : Option (Grid 12) := box22839_1_gram26_rightRows.map Grid.ofRows
private theorem box22839_1_gram26_right_eq : splitChild? row22839Orientation.signs box22839_1_gram26_run0 0 0 0 5 (193727762725885) true = box22839_1_gram26_right := by decide +kernel

private def box22839_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram26_left.bind (run row22839Orientation.signs 24 0x65baa5b6a6b5a640a5406540a054a083a0418021a5909540a354a0839043605280328271435140513250215065405310))).map Grid.toRows)
private def box22839_1_gram27_run0 : Option (Grid 12) := box22839_1_gram27_run0Rows.map Grid.ofRows
private theorem box22839_1_gram27_run0_eq : (box22839_1_gram26_left.bind (run row22839Orientation.signs 24 0x65baa5b6a6b5a640a5406540a054a083a0418021a5909540a354a0839043605280328271435140513250215065405310)) = box22839_1_gram27_run0 := by decide +kernel

private theorem box22839_1_gram27_run : box22839_1_gram26_left.bind (run row22839Orientation.signs 24 0x65baa5b6a6b5a640a5406540a054a083a0418021a5909540a354a0839043605280328271435140513250215065405310) = box22839_1_gram27_run0 :=
  box22839_1_gram27_run0_eq

def box22839_1_gram27 : Tree 12 := .close 24 0x65baa5b6a6b5a640a5406540a054a083a0418021a5909540a354a0839043605280328271435140513250215065405310
private theorem box22839_1_gram27_checked : box22839_1_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram27_run (by decide +kernel)

private def box22839_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram26_right.bind (run row22839Orientation.signs 32 0x53a8a5b6a6b585a4a354a5408430a5b6a6b5a590a6406593a0836352a04180216490a354659321539543904363528432803282714351405142503250215065405310))).map Grid.toRows)
private def box22839_1_gram28_run0 : Option (Grid 12) := box22839_1_gram28_run0Rows.map Grid.ofRows
private theorem box22839_1_gram28_run0_eq : (box22839_1_gram26_right.bind (run row22839Orientation.signs 32 0x53a8a5b6a6b585a4a354a5408430a5b6a6b5a590a6406593a0836352a04180216490a354659321539543904363528432803282714351405142503250215065405310)) = box22839_1_gram28_run0 := by decide +kernel

private def box22839_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram28_run0.bind (run row22839Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box22839_1_gram28_run32 : Option (Grid 12) := box22839_1_gram28_run32Rows.map Grid.ofRows
private theorem box22839_1_gram28_run32_eq : (box22839_1_gram28_run0.bind (run row22839Orientation.signs 1 0x53a8)) = box22839_1_gram28_run32 := by decide +kernel

private theorem box22839_1_gram28_run : box22839_1_gram26_right.bind (run row22839Orientation.signs 33 0x53a8a5b6a6b585a4a354a5408430a5b6a6b5a590a6406593a0836352a04180216490a354659321539543904363528432803282714351405142503250215065405310) = box22839_1_gram28_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0x53a8a5b6a6b585a4a354a5408430a5b6a6b5a590a6406593a0836352a04180216490a354659321539543904363528432803282714351405142503250215065405310 box22839_1_gram28_run0_eq (box22839_1_gram28_run32_eq)

def box22839_1_gram28 : Tree 12 := .close 33 0x53a8a5b6a6b585a4a354a5408430a5b6a6b5a590a6406593a0836352a04180216490a354659321539543904363528432803282714351405142503250215065405310
private theorem box22839_1_gram28_checked : box22839_1_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box22839_1_gram28_run (by decide +kernel)

def box22839_1_gram26 : Tree 12 := .split 7 0xa3989541a041a354a15491434351 0 5 (193727762725885) box22839_1_gram27 box22839_1_gram28
private theorem box22839_1_gram26_checked : box22839_1_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram26_run box22839_1_gram26_left_eq box22839_1_gram26_right_eq box22839_1_gram27_checked box22839_1_gram28_checked

def box22839_1_gram22 : Tree 12 := .split 1 0x5310 4 5 (123570361862987) box22839_1_gram23 box22839_1_gram26
private theorem box22839_1_gram22_checked : box22839_1_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram22_run box22839_1_gram22_left_eq box22839_1_gram22_right_eq box22839_1_gram23_checked box22839_1_gram26_checked

def box22839_1_gram20 : Tree 12 := .split 2 0x40519541 0 5 (182928770499391) box22839_1_gram21 box22839_1_gram22
private theorem box22839_1_gram20_checked : box22839_1_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box22839_1_gram20_run box22839_1_gram20_left_eq box22839_1_gram20_right_eq box22839_1_gram21_checked box22839_1_gram22_checked

private def box22839_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram19_right.bind (run row22839Orientation.signs 4 0xb396635265404375))).map Grid.toRows)
private def box22839_1_gram29_run0 : Option (Grid 12) := box22839_1_gram29_run0Rows.map Grid.ofRows
private theorem box22839_1_gram29_run0_eq : (box22839_1_gram19_right.bind (run row22839Orientation.signs 4 0xb396635265404375)) = box22839_1_gram29_run0 := by decide +kernel

private theorem box22839_1_gram29_run : box22839_1_gram19_right.bind (run row22839Orientation.signs 4 0xb396635265404375) = box22839_1_gram29_run0 :=
  box22839_1_gram29_run0_eq

private def box22839_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram29_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22839_1_gram29_left : Option (Grid 12) := box22839_1_gram29_leftRows.map Grid.ofRows
private theorem box22839_1_gram29_left_eq : splitChild? row22839Orientation.signs box22839_1_gram29_run0 0 0 0 5 (182928770499391) false = box22839_1_gram29_left := by decide +kernel

private def box22839_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram29_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22839_1_gram29_right : Option (Grid 12) := box22839_1_gram29_rightRows.map Grid.ofRows
private theorem box22839_1_gram29_right_eq : splitChild? row22839Orientation.signs box22839_1_gram29_run0 0 0 0 5 (182928770499391) true = box22839_1_gram29_right := by decide +kernel

private def box22839_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram29_left.bind (run row22839Orientation.signs 8 0x91436490605243514051853165405310))).map Grid.toRows)
private def box22839_1_gram30_run0 : Option (Grid 12) := box22839_1_gram30_run0Rows.map Grid.ofRows
private theorem box22839_1_gram30_run0_eq : (box22839_1_gram29_left.bind (run row22839Orientation.signs 8 0x91436490605243514051853165405310)) = box22839_1_gram30_run0 := by decide +kernel

private theorem box22839_1_gram30_run : box22839_1_gram29_left.bind (run row22839Orientation.signs 8 0x91436490605243514051853165405310) = box22839_1_gram30_run0 :=
  box22839_1_gram30_run0_eq

private def box22839_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram30_run0 0 0 4 5 (146700759888527) false).map Grid.toRows)
private def box22839_1_gram30_left : Option (Grid 12) := box22839_1_gram30_leftRows.map Grid.ofRows
private theorem box22839_1_gram30_left_eq : splitChild? row22839Orientation.signs box22839_1_gram30_run0 0 0 4 5 (146700759888527) false = box22839_1_gram30_left := by decide +kernel

private def box22839_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram30_run0 0 0 4 5 (146700759888527) true).map Grid.toRows)
private def box22839_1_gram30_right : Option (Grid 12) := box22839_1_gram30_rightRows.map Grid.ofRows
private theorem box22839_1_gram30_right_eq : splitChild? row22839Orientation.signs box22839_1_gram30_run0 0 0 4 5 (146700759888527) true = box22839_1_gram30_right := by decide +kernel

private def box22839_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram30_left.bind (run row22839Orientation.signs 18 0x84bab895b8a4b890b960b4608430b095b054b06280958475b26598534351954195406540))).map Grid.toRows)
private def box22839_1_gram31_run0 : Option (Grid 12) := box22839_1_gram31_run0Rows.map Grid.ofRows
private theorem box22839_1_gram31_run0_eq : (box22839_1_gram30_left.bind (run row22839Orientation.signs 18 0x84bab895b8a4b890b960b4608430b095b054b06280958475b26598534351954195406540)) = box22839_1_gram31_run0 := by decide +kernel

private theorem box22839_1_gram31_run : box22839_1_gram30_left.bind (run row22839Orientation.signs 18 0x84bab895b8a4b890b960b4608430b095b054b06280958475b26598534351954195406540) = box22839_1_gram31_run0 :=
  box22839_1_gram31_run0_eq

def box22839_1_gram31 : Tree 12 := .close 18 0x84bab895b8a4b890b960b4608430b095b054b06280958475b26598534351954195406540
private theorem box22839_1_gram31_checked : box22839_1_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram31_run (by decide +kernel)

private def box22839_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram30_right.bind (run row22839Orientation.signs 21 0xa5b995a8a5b6b9a6a6b5a940a640a540a054a083a0416540a3988095a354a15498534351a54195419540))).map Grid.toRows)
private def box22839_1_gram32_run0 : Option (Grid 12) := box22839_1_gram32_run0Rows.map Grid.ofRows
private theorem box22839_1_gram32_run0_eq : (box22839_1_gram30_right.bind (run row22839Orientation.signs 21 0xa5b995a8a5b6b9a6a6b5a940a640a540a054a083a0416540a3988095a354a15498534351a54195419540)) = box22839_1_gram32_run0 := by decide +kernel

private theorem box22839_1_gram32_run : box22839_1_gram30_right.bind (run row22839Orientation.signs 21 0xa5b995a8a5b6b9a6a6b5a940a640a540a054a083a0416540a3988095a354a15498534351a54195419540) = box22839_1_gram32_run0 :=
  box22839_1_gram32_run0_eq

def box22839_1_gram32 : Tree 12 := .close 21 0xa5b995a8a5b6b9a6a6b5a940a640a540a054a083a0416540a3988095a354a15498534351a54195419540
private theorem box22839_1_gram32_checked : box22839_1_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box22839_1_gram32_run (by decide +kernel)

def box22839_1_gram30 : Tree 12 := .split 8 0x91436490605243514051853165405310 4 5 (146700759888527) box22839_1_gram31 box22839_1_gram32
private theorem box22839_1_gram30_checked : box22839_1_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box22839_1_gram30_run box22839_1_gram30_left_eq box22839_1_gram30_right_eq box22839_1_gram31_checked box22839_1_gram32_checked

private def box22839_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram29_right.bind (run row22839Orientation.signs 17 0x65936352827143906593215391439043954143906340321021539143435121505310))).map Grid.toRows)
private def box22839_1_gram33_run0 : Option (Grid 12) := box22839_1_gram33_run0Rows.map Grid.ofRows
private theorem box22839_1_gram33_run0_eq : (box22839_1_gram29_right.bind (run row22839Orientation.signs 17 0x65936352827143906593215391439043954143906340321021539143435121505310)) = box22839_1_gram33_run0 := by decide +kernel

private theorem box22839_1_gram33_run : box22839_1_gram29_right.bind (run row22839Orientation.signs 17 0x65936352827143906593215391439043954143906340321021539143435121505310) = box22839_1_gram33_run0 :=
  box22839_1_gram33_run0_eq

private def box22839_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram33_run0 0 0 4 5 (146700759888527) false).map Grid.toRows)
private def box22839_1_gram33_left : Option (Grid 12) := box22839_1_gram33_leftRows.map Grid.ofRows
private theorem box22839_1_gram33_left_eq : splitChild? row22839Orientation.signs box22839_1_gram33_run0 0 0 4 5 (146700759888527) false = box22839_1_gram33_left := by decide +kernel

private def box22839_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram33_run0 0 0 4 5 (146700759888527) true).map Grid.toRows)
private def box22839_1_gram33_right : Option (Grid 12) := box22839_1_gram33_rightRows.map Grid.ofRows
private theorem box22839_1_gram33_right_eq : splitChild? row22839Orientation.signs box22839_1_gram33_run0 0 0 4 5 (146700759888527) true = box22839_1_gram33_right := by decide +kernel

private def box22839_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram33_left.bind (run row22839Orientation.signs 32 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a7819541a640843073a8a5b6a795a354a1546593a083635280328271a6403240a398a5b6a3546593a08398534253215391436352803282719541a59064904390a64063403240a398a3546593a08398534253215391439043635280329541a0416490439063403240a3988475a354a154659398534253914390436352435140519541))).map Grid.toRows)
private def box22839_1_gram34_run0 : Option (Grid 12) := box22839_1_gram34_run0Rows.map Grid.ofRows
private theorem box22839_1_gram34_run0_eq : (box22839_1_gram33_left.bind (run row22839Orientation.signs 32 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a7819541a640843073a8a5b6a795a354a1546593a083635280328271a6403240a398a5b6a3546593a08398534253215391436352803282719541a59064904390a64063403240a398a3546593a08398534253215391439043635280329541a0416490439063403240a3988475a354a154659398534253914390436352435140519541)) = box22839_1_gram34_run0 := by decide +kernel

private def box22839_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram34_run0.bind (run row22839Orientation.signs 32 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a7819541a640843073a8a5b6a795a354a1546593a083635280328271a6403240a398a5b6a3546593a08398534253215391436352803282719541a59064904390a640))).map Grid.toRows)
private def box22839_1_gram34_run32 : Option (Grid 12) := box22839_1_gram34_run32Rows.map Grid.ofRows
private theorem box22839_1_gram34_run32_eq : (box22839_1_gram34_run0.bind (run row22839Orientation.signs 32 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a7819541a640843073a8a5b6a795a354a1546593a083635280328271a6403240a398a5b6a3546593a08398534253215391436352803282719541a59064904390a640)) = box22839_1_gram34_run32 := by decide +kernel

private def box22839_1_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram34_run32.bind (run row22839Orientation.signs 26 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a781))).map Grid.toRows)
private def box22839_1_gram34_run64 : Option (Grid 12) := box22839_1_gram34_run64Rows.map Grid.ofRows
private theorem box22839_1_gram34_run64_eq : (box22839_1_gram34_run32.bind (run row22839Orientation.signs 26 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a781)) = box22839_1_gram34_run64 := by decide +kernel

private theorem box22839_1_gram34_run : box22839_1_gram33_left.bind (run row22839Orientation.signs 90 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a7819541a640843073a8a5b6a795a354a1546593a083635280328271a6403240a398a5b6a3546593a08398534253215391436352803282719541a59064904390a64063403240a398a3546593a08398534253215391439043635280329541a0416490439063403240a3988475a354a154659398534253914390436352435140519541) = box22839_1_gram34_run64 :=
  run_from_eq row22839Orientation.signs 32 58 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a7819541a640843073a8a5b6a795a354a1546593a083635280328271a6403240a398a5b6a3546593a08398534253215391436352803282719541a59064904390a64063403240a398a3546593a08398534253215391439043635280329541a0416490439063403240a3988475a354a154659398534253914390436352435140519541 box22839_1_gram34_run0_eq (run_from_eq row22839Orientation.signs 32 26 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a7819541a640843073a8a5b6a795a354a1546593a083635280328271a6403240a398a5b6a3546593a08398534253215391436352803282719541a59064904390a640 box22839_1_gram34_run32_eq (box22839_1_gram34_run64_eq))

def box22839_1_gram34 : Tree 12 := .close 90 0xa78585a475a4a75375328451a5403240843085a973a8a398a5b6a6b5a79580a4a354a05498a36593a083a573425363527532a7819541a640843073a8a5b6a795a354a1546593a083635280328271a6403240a398a5b6a3546593a08398534253215391436352803282719541a59064904390a64063403240a398a3546593a08398534253215391439043635280329541a0416490439063403240a3988475a354a154659398534253914390436352435140519541
private theorem box22839_1_gram34_checked : box22839_1_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram34_run (by decide +kernel)

private def box22839_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram33_right.bind (run row22839Orientation.signs 32 0x60bab0a9a0b6a6b5b095a083b0436042803282719541a590b960b460a6403240b9a6a6b5b0956593a083425321539143b043904363526042803295415341a041649043903240a598a398b354a354a154659398534253954391439043635243514051a541))).map Grid.toRows)
private def box22839_1_gram35_run0 : Option (Grid 12) := box22839_1_gram35_run0Rows.map Grid.ofRows
private theorem box22839_1_gram35_run0_eq : (box22839_1_gram33_right.bind (run row22839Orientation.signs 32 0x60bab0a9a0b6a6b5b095a083b0436042803282719541a590b960b460a6403240b9a6a6b5b0956593a083425321539143b043904363526042803295415341a041649043903240a598a398b354a354a154659398534253954391439043635243514051a541)) = box22839_1_gram35_run0 := by decide +kernel

private def box22839_1_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram35_run0.bind (run row22839Orientation.signs 18 0x60bab0a9a0b6a6b5b095a083b0436042803282719541a590b960b460a6403240b9a6a6b5))).map Grid.toRows)
private def box22839_1_gram35_run32 : Option (Grid 12) := box22839_1_gram35_run32Rows.map Grid.ofRows
private theorem box22839_1_gram35_run32_eq : (box22839_1_gram35_run0.bind (run row22839Orientation.signs 18 0x60bab0a9a0b6a6b5b095a083b0436042803282719541a590b960b460a6403240b9a6a6b5)) = box22839_1_gram35_run32 := by decide +kernel

private theorem box22839_1_gram35_run : box22839_1_gram33_right.bind (run row22839Orientation.signs 50 0x60bab0a9a0b6a6b5b095a083b0436042803282719541a590b960b460a6403240b9a6a6b5b0956593a083425321539143b043904363526042803295415341a041649043903240a598a398b354a354a154659398534253954391439043635243514051a541) = box22839_1_gram35_run32 :=
  run_from_eq row22839Orientation.signs 32 18 0x60bab0a9a0b6a6b5b095a083b0436042803282719541a590b960b460a6403240b9a6a6b5b0956593a083425321539143b043904363526042803295415341a041649043903240a598a398b354a354a154659398534253954391439043635243514051a541 box22839_1_gram35_run0_eq (box22839_1_gram35_run32_eq)

def box22839_1_gram35 : Tree 12 := .close 50 0x60bab0a9a0b6a6b5b095a083b0436042803282719541a590b960b460a6403240b9a6a6b5b0956593a083425321539143b043904363526042803295415341a041649043903240a598a398b354a354a154659398534253954391439043635243514051a541
private theorem box22839_1_gram35_checked : box22839_1_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box22839_1_gram35_run (by decide +kernel)

def box22839_1_gram33 : Tree 12 := .split 17 0x65936352827143906593215391439043954143906340321021539143435121505310 4 5 (146700759888527) box22839_1_gram34 box22839_1_gram35
private theorem box22839_1_gram33_checked : box22839_1_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram33_run box22839_1_gram33_left_eq box22839_1_gram33_right_eq box22839_1_gram34_checked box22839_1_gram35_checked

def box22839_1_gram29 : Tree 12 := .split 4 0xb396635265404375 0 5 (182928770499391) box22839_1_gram30 box22839_1_gram33
private theorem box22839_1_gram29_checked : box22839_1_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram29_run box22839_1_gram29_left_eq box22839_1_gram29_right_eq box22839_1_gram30_checked box22839_1_gram33_checked

def box22839_1_gram19 : Tree 12 := .split 0 0x0 4 5 (135135560875757) box22839_1_gram20 box22839_1_gram29
private theorem box22839_1_gram19_checked : box22839_1_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram19_run box22839_1_gram19_left_eq box22839_1_gram19_right_eq box22839_1_gram20_checked box22839_1_gram29_checked

def box22839_1_gram17 : Tree 12 := .split 0 0x0 0 5 (161330786046403) box22839_1_gram18 box22839_1_gram19
private theorem box22839_1_gram17_checked : box22839_1_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box22839_1_gram17_run box22839_1_gram17_left_eq box22839_1_gram17_right_eq box22839_1_gram18_checked box22839_1_gram19_checked

private def box22839_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram16_right.bind (run row22839Orientation.signs 3 0x4375a154a541))).map Grid.toRows)
private def box22839_1_gram36_run0 : Option (Grid 12) := box22839_1_gram36_run0Rows.map Grid.ofRows
private theorem box22839_1_gram36_run0_eq : (box22839_1_gram16_right.bind (run row22839Orientation.signs 3 0x4375a154a541)) = box22839_1_gram36_run0 := by decide +kernel

private theorem box22839_1_gram36_run : box22839_1_gram16_right.bind (run row22839Orientation.signs 3 0x4375a154a541) = box22839_1_gram36_run0 :=
  box22839_1_gram36_run0_eq

private def box22839_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram36_run0 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box22839_1_gram36_left : Option (Grid 12) := box22839_1_gram36_leftRows.map Grid.ofRows
private theorem box22839_1_gram36_left_eq : splitChild? row22839Orientation.signs box22839_1_gram36_run0 0 0 0 5 (161330786046403) false = box22839_1_gram36_left := by decide +kernel

private def box22839_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram36_run0 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box22839_1_gram36_right : Option (Grid 12) := box22839_1_gram36_rightRows.map Grid.ofRows
private theorem box22839_1_gram36_right_eq : splitChild? row22839Orientation.signs box22839_1_gram36_run0 0 0 0 5 (161330786046403) true = box22839_1_gram36_right := by decide +kernel

private def box22839_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram36_left.bind (run row22839Orientation.signs 32 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a1549853a753a2534253805391436142853254328132827173514251b051a0514051a541823143215021649021509540a24095302130532053103210a398a198a09561939853425391436352605243215021215095406540953021305420531032104251a05140515021649043902150213054203210604242518051405150212150))).map Grid.toRows)
private def box22839_1_gram37_run0 : Option (Grid 12) := box22839_1_gram37_run0Rows.map Grid.ofRows
private theorem box22839_1_gram37_run0_eq : (box22839_1_gram36_left.bind (run row22839Orientation.signs 32 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a1549853a753a2534253805391436142853254328132827173514251b051a0514051a541823143215021649021509540a24095302130532053103210a398a198a09561939853425391436352605243215021215095406540953021305420531032104251a05140515021649043902150213054203210604242518051405150212150)) = box22839_1_gram37_run0 := by decide +kernel

private def box22839_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram37_run0.bind (run row22839Orientation.signs 32 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a1549853a753a2534253805391436142853254328132827173514251b051a0514051a541823143215021649021509540a24095302130532053103210a398a198a095))).map Grid.toRows)
private def box22839_1_gram37_run32 : Option (Grid 12) := box22839_1_gram37_run32Rows.map Grid.ofRows
private theorem box22839_1_gram37_run32_eq : (box22839_1_gram37_run0.bind (run row22839Orientation.signs 32 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a1549853a753a2534253805391436142853254328132827173514251b051a0514051a541823143215021649021509540a24095302130532053103210a398a198a095)) = box22839_1_gram37_run32 := by decide +kernel

private def box22839_1_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram37_run32.bind (run row22839Orientation.signs 32 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a154))).map Grid.toRows)
private def box22839_1_gram37_run64 : Option (Grid 12) := box22839_1_gram37_run64Rows.map Grid.ofRows
private theorem box22839_1_gram37_run64_eq : (box22839_1_gram37_run32.bind (run row22839Orientation.signs 32 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a154)) = box22839_1_gram37_run64 := by decide +kernel

private def box22839_1_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram37_run64.bind (run row22839Orientation.signs 5 0x60b5b095b0a4a0546593))).map Grid.toRows)
private def box22839_1_gram37_run96 : Option (Grid 12) := box22839_1_gram37_run96Rows.map Grid.ofRows
private theorem box22839_1_gram37_run96_eq : (box22839_1_gram37_run64.bind (run row22839Orientation.signs 5 0x60b5b095b0a4a0546593)) = box22839_1_gram37_run96 := by decide +kernel

private theorem box22839_1_gram37_run : box22839_1_gram36_left.bind (run row22839Orientation.signs 101 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a1549853a753a2534253805391436142853254328132827173514251b051a0514051a541823143215021649021509540a24095302130532053103210a398a198a09561939853425391436352605243215021215095406540953021305420531032104251a05140515021649043902150213054203210604242518051405150212150) = box22839_1_gram37_run96 :=
  run_from_eq row22839Orientation.signs 32 69 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a1549853a753a2534253805391436142853254328132827173514251b051a0514051a541823143215021649021509540a24095302130532053103210a398a198a09561939853425391436352605243215021215095406540953021305420531032104251a05140515021649043902150213054203210604242518051405150212150 box22839_1_gram37_run0_eq (run_from_eq row22839Orientation.signs 32 37 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a1549853a753a2534253805391436142853254328132827173514251b051a0514051a541823143215021649021509540a24095302130532053103210a398a198a095 box22839_1_gram37_run32_eq (run_from_eq row22839Orientation.signs 32 5 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a154 box22839_1_gram37_run64_eq (box22839_1_gram37_run96_eq)))

def box22839_1_gram37 : Tree 12 := .close 101 0x60b5b095b0a4a0546593905395436352b0526342604295325432b2a1a281b2614251405192318231432150214390b960b46021506540a2402130532053103210a198a098a287b1a5a1549853a753a2534253805391436142853254328132827173514251b051a0514051a541823143215021649021509540a24095302130532053103210a398a198a09561939853425391436352605243215021215095406540953021305420531032104251a05140515021649043902150213054203210604242518051405150212150
private theorem box22839_1_gram37_checked : box22839_1_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram37_run (by decide +kernel)

private def box22839_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram36_right.bind (run row22839Orientation.signs 2 0x42535310))).map Grid.toRows)
private def box22839_1_gram38_run0 : Option (Grid 12) := box22839_1_gram38_run0Rows.map Grid.ofRows
private theorem box22839_1_gram38_run0_eq : (box22839_1_gram36_right.bind (run row22839Orientation.signs 2 0x42535310)) = box22839_1_gram38_run0 := by decide +kernel

private theorem box22839_1_gram38_run : box22839_1_gram36_right.bind (run row22839Orientation.signs 2 0x42535310) = box22839_1_gram38_run0 :=
  box22839_1_gram38_run0_eq

private def box22839_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram38_run0 0 0 4 5 (181396356926838) false).map Grid.toRows)
private def box22839_1_gram38_left : Option (Grid 12) := box22839_1_gram38_leftRows.map Grid.ofRows
private theorem box22839_1_gram38_left_eq : splitChild? row22839Orientation.signs box22839_1_gram38_run0 0 0 4 5 (181396356926838) false = box22839_1_gram38_left := by decide +kernel

private def box22839_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram38_run0 0 0 4 5 (181396356926838) true).map Grid.toRows)
private def box22839_1_gram38_right : Option (Grid 12) := box22839_1_gram38_rightRows.map Grid.ofRows
private theorem box22839_1_gram38_right_eq : splitChild? row22839Orientation.signs box22839_1_gram38_run0 0 0 4 5 (181396356926838) true = box22839_1_gram38_right := by decide +kernel

private def box22839_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram38_left.bind (run row22839Orientation.signs 10 0x42539541649032404390914343514051a5414321))).map Grid.toRows)
private def box22839_1_gram39_run0 : Option (Grid 12) := box22839_1_gram39_run0Rows.map Grid.ofRows
private theorem box22839_1_gram39_run0_eq : (box22839_1_gram38_left.bind (run row22839Orientation.signs 10 0x42539541649032404390914343514051a5414321)) = box22839_1_gram39_run0 := by decide +kernel

private theorem box22839_1_gram39_run : box22839_1_gram38_left.bind (run row22839Orientation.signs 10 0x42539541649032404390914343514051a5414321) = box22839_1_gram39_run0 :=
  box22839_1_gram39_run0_eq

private def box22839_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram39_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22839_1_gram39_left : Option (Grid 12) := box22839_1_gram39_leftRows.map Grid.ofRows
private theorem box22839_1_gram39_left_eq : splitChild? row22839Orientation.signs box22839_1_gram39_run0 0 0 0 5 (182928770499391) false = box22839_1_gram39_left := by decide +kernel

private def box22839_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_1_gram39_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22839_1_gram39_right : Option (Grid 12) := box22839_1_gram39_rightRows.map Grid.ofRows
private theorem box22839_1_gram39_right_eq : splitChild? row22839Orientation.signs box22839_1_gram39_run0 0 0 0 5 (182928770499391) true = box22839_1_gram39_right := by decide +kernel

private def box22839_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram39_left.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5a354a15465936193a08361426042a5906490a64063402130a5b680a471949754a05465936193a08360429541a5906490a6406340a398a09573858475a3548093a08398539753425391436042753280328271a0519541649043903240843021303210a598a398a354985342539543914360427351435180514051853121505310))).map Grid.toRows)
private def box22839_1_gram40_run0 : Option (Grid 12) := box22839_1_gram40_run0Rows.map Grid.ofRows
private theorem box22839_1_gram40_run0_eq : (box22839_1_gram39_left.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5a354a15465936193a08361426042a5906490a64063402130a5b680a471949754a05465936193a08360429541a5906490a6406340a398a09573858475a3548093a08398539753425391436042753280328271a0519541649043903240843021303210a598a398a354985342539543914360427351435180514051853121505310)) = box22839_1_gram40_run0 := by decide +kernel

private def box22839_1_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram40_run0.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5a354a15465936193a08361426042a5906490a64063402130a5b680a471949754a05465936193a08360429541a5906490a6406340a398a09573858475a3548093))).map Grid.toRows)
private def box22839_1_gram40_run32 : Option (Grid 12) := box22839_1_gram40_run32Rows.map Grid.ofRows
private theorem box22839_1_gram40_run32_eq : (box22839_1_gram40_run0.bind (run row22839Orientation.signs 32 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5a354a15465936193a08361426042a5906490a64063402130a5b680a471949754a05465936193a08360429541a5906490a6406340a398a09573858475a3548093)) = box22839_1_gram40_run32 := by decide +kernel

private def box22839_1_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram40_run32.bind (run row22839Orientation.signs 20 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5))).map Grid.toRows)
private def box22839_1_gram40_run64 : Option (Grid 12) := box22839_1_gram40_run64Rows.map Grid.ofRows
private theorem box22839_1_gram40_run64_eq : (box22839_1_gram40_run32.bind (run row22839Orientation.signs 20 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5)) = box22839_1_gram40_run64 := by decide +kernel

private theorem box22839_1_gram40_run : box22839_1_gram39_left.bind (run row22839Orientation.signs 84 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5a354a15465936193a08361426042a5906490a64063402130a5b680a471949754a05465936193a08360429541a5906490a6406340a398a09573858475a3548093a08398539753425391436042753280328271a0519541649043903240843021303210a598a398a354985342539543914360427351435180514051853121505310) = box22839_1_gram40_run64 :=
  run_from_eq row22839Orientation.signs 32 52 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5a354a15465936193a08361426042a5906490a64063402130a5b680a471949754a05465936193a08360429541a5906490a6406340a398a09573858475a3548093a08398539753425391436042753280328271a0519541649043903240843021303210a598a398a354985342539543914360427351435180514051853121505310 box22839_1_gram40_run0_eq (run_from_eq row22839Orientation.signs 32 20 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5a354a15465936193a08361426042a5906490a64063402130a5b680a471949754a05465936193a08360429541a5906490a6406340a398a09573858475a3548093 box22839_1_gram40_run32_eq (box22839_1_gram40_run64_eq))

def box22839_1_gram40 : Tree 12 := .close 84 0x53a7a5b6a6b5738585a4a354a573a7537532a781845165416490a6403240843065ba85a9a5b6a6b5a354a15465936193a08361426042a5906490a64063402130a5b680a471949754a05465936193a08360429541a5906490a6406340a398a09573858475a3548093a08398539753425391436042753280328271a0519541649043903240843021303210a598a398a354985342539543914360427351435180514051853121505310
private theorem box22839_1_gram40_checked : box22839_1_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box22839_1_gram40_run (by decide +kernel)

private def box22839_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram39_right.bind (run row22839Orientation.signs 31 0x64a06490a098a096a6b5659380939853954360424351a051a54153419531543140314390634085a9a598a198409398534253954391439043435140515310))).map Grid.toRows)
private def box22839_1_gram41_run0 : Option (Grid 12) := box22839_1_gram41_run0Rows.map Grid.ofRows
private theorem box22839_1_gram41_run0_eq : (box22839_1_gram39_right.bind (run row22839Orientation.signs 31 0x64a06490a098a096a6b5659380939853954360424351a051a54153419531543140314390634085a9a598a198409398534253954391439043435140515310)) = box22839_1_gram41_run0 := by decide +kernel

private theorem box22839_1_gram41_run : box22839_1_gram39_right.bind (run row22839Orientation.signs 31 0x64a06490a098a096a6b5659380939853954360424351a051a54153419531543140314390634085a9a598a198409398534253954391439043435140515310) = box22839_1_gram41_run0 :=
  box22839_1_gram41_run0_eq

def box22839_1_gram41 : Tree 12 := .close 31 0x64a06490a098a096a6b5659380939853954360424351a051a54153419531543140314390634085a9a598a198409398534253954391439043435140515310
private theorem box22839_1_gram41_checked : box22839_1_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box22839_1_gram41_run (by decide +kernel)

def box22839_1_gram39 : Tree 12 := .split 10 0x42539541649032404390914343514051a5414321 0 5 (182928770499391) box22839_1_gram40 box22839_1_gram41
private theorem box22839_1_gram39_checked : box22839_1_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box22839_1_gram39_run box22839_1_gram39_left_eq box22839_1_gram39_right_eq box22839_1_gram40_checked box22839_1_gram41_checked

private def box22839_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_1_gram38_right.bind (run row22839Orientation.signs 1 0x5174))).map Grid.toRows)
private def box22839_1_gram42_run0 : Option (Grid 12) := box22839_1_gram42_run0Rows.map Grid.ofRows
private theorem box22839_1_gram42_run0_eq : (box22839_1_gram38_right.bind (run row22839Orientation.signs 1 0x5174)) = box22839_1_gram42_run0 := by decide +kernel

private theorem box22839_1_gram42_run : box22839_1_gram38_right.bind (run row22839Orientation.signs 1 0x5174) = box22839_1_gram42_run0 :=
  box22839_1_gram42_run0_eq

def box22839_1_gram42 : Tree 12 := .close 1 0x5174
private theorem box22839_1_gram42_checked : box22839_1_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box22839_1_gram42_run (by decide +kernel)

def box22839_1_gram38 : Tree 12 := .split 2 0x42535310 4 5 (181396356926838) box22839_1_gram39 box22839_1_gram42
private theorem box22839_1_gram38_checked : box22839_1_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram38_run box22839_1_gram38_left_eq box22839_1_gram38_right_eq box22839_1_gram39_checked box22839_1_gram42_checked

def box22839_1_gram36 : Tree 12 := .split 3 0x4375a154a541 0 5 (161330786046403) box22839_1_gram37 box22839_1_gram38
private theorem box22839_1_gram36_checked : box22839_1_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram36_run box22839_1_gram36_left_eq box22839_1_gram36_right_eq box22839_1_gram37_checked box22839_1_gram38_checked

def box22839_1_gram16 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 4 5 (158265958901298) box22839_1_gram17 box22839_1_gram36
theorem box22839_1_gram16_checked : box22839_1_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_1_gram16_run box22839_1_gram16_left_eq box22839_1_gram16_right_eq box22839_1_gram17_checked box22839_1_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
