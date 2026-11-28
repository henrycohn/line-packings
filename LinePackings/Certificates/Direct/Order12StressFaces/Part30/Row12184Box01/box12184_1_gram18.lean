module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box01.Bounds

/-! # Gram checks for row 12184 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_1_gram18_run : box12184_1_gram6_right.bind (run row12184Orientation.signs 0 0x0) = box12184_1_gram6_right :=
  run_from_zero row12184Orientation.signs 0 box12184_1_gram6_right

private def box12184_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram6_right 0 0 0 5 (157065249771694) false).map Grid.toRows)
private def box12184_1_gram18_left : Option (Grid 12) := box12184_1_gram18_leftRows.map Grid.ofRows
private theorem box12184_1_gram18_left_eq : splitChild? row12184Orientation.signs box12184_1_gram6_right 0 0 0 5 (157065249771694) false = box12184_1_gram18_left := by decide +kernel

private def box12184_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram6_right 0 0 0 5 (157065249771694) true).map Grid.toRows)
private def box12184_1_gram18_right : Option (Grid 12) := box12184_1_gram18_rightRows.map Grid.ofRows
private theorem box12184_1_gram18_right_eq : splitChild? row12184Orientation.signs box12184_1_gram6_right 0 0 0 5 (157065249771694) true = box12184_1_gram18_right := by decide +kernel

private theorem box12184_1_gram19_run : box12184_1_gram18_left.bind (run row12184Orientation.signs 0 0x0) = box12184_1_gram18_left :=
  run_from_zero row12184Orientation.signs 0 box12184_1_gram18_left

private def box12184_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram18_left 0 0 0 7 (158265958901298) false).map Grid.toRows)
private def box12184_1_gram19_left : Option (Grid 12) := box12184_1_gram19_leftRows.map Grid.ofRows
private theorem box12184_1_gram19_left_eq : splitChild? row12184Orientation.signs box12184_1_gram18_left 0 0 0 7 (158265958901298) false = box12184_1_gram19_left := by decide +kernel

private def box12184_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram18_left 0 0 0 7 (158265958901298) true).map Grid.toRows)
private def box12184_1_gram19_right : Option (Grid 12) := box12184_1_gram19_rightRows.map Grid.ofRows
private theorem box12184_1_gram19_right_eq : splitChild? row12184Orientation.signs box12184_1_gram18_left 0 0 0 7 (158265958901298) true = box12184_1_gram19_right := by decide +kernel

private theorem box12184_1_gram20_run : box12184_1_gram19_left.bind (run row12184Orientation.signs 0 0x0) = box12184_1_gram19_left :=
  run_from_zero row12184Orientation.signs 0 box12184_1_gram19_left

private def box12184_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram19_left 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box12184_1_gram20_left : Option (Grid 12) := box12184_1_gram20_leftRows.map Grid.ofRows
private theorem box12184_1_gram20_left_eq : splitChild? row12184Orientation.signs box12184_1_gram19_left 0 0 0 5 (133334497181351) false = box12184_1_gram20_left := by decide +kernel

private def box12184_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram19_left 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box12184_1_gram20_right : Option (Grid 12) := box12184_1_gram20_rightRows.map Grid.ofRows
private theorem box12184_1_gram20_right_eq : splitChild? row12184Orientation.signs box12184_1_gram19_left 0 0 0 5 (133334497181351) true = box12184_1_gram20_right := by decide +kernel

private def box12184_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram20_left.bind (run row12184Orientation.signs 3 0x705353705310))).map Grid.toRows)
private def box12184_1_gram21_run0 : Option (Grid 12) := box12184_1_gram21_run0Rows.map Grid.ofRows
private theorem box12184_1_gram21_run0_eq : (box12184_1_gram20_left.bind (run row12184Orientation.signs 3 0x705353705310)) = box12184_1_gram21_run0 := by decide +kernel

private theorem box12184_1_gram21_run : box12184_1_gram20_left.bind (run row12184Orientation.signs 3 0x705353705310) = box12184_1_gram21_run0 :=
  box12184_1_gram21_run0_eq

def box12184_1_gram21 : Tree 12 := .close 3 0x705353705310
private theorem box12184_1_gram21_checked : box12184_1_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram21_run (by decide +kernel)

private def box12184_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram20_right.bind (run row12184Orientation.signs 16 0x30755073705353705310518785b787b0b073b3a5b0755310b0a5a075a0525120))).map Grid.toRows)
private def box12184_1_gram22_run0 : Option (Grid 12) := box12184_1_gram22_run0Rows.map Grid.ofRows
private theorem box12184_1_gram22_run0_eq : (box12184_1_gram20_right.bind (run row12184Orientation.signs 16 0x30755073705353705310518785b787b0b073b3a5b0755310b0a5a075a0525120)) = box12184_1_gram22_run0 := by decide +kernel

private theorem box12184_1_gram22_run : box12184_1_gram20_right.bind (run row12184Orientation.signs 16 0x30755073705353705310518785b787b0b073b3a5b0755310b0a5a075a0525120) = box12184_1_gram22_run0 :=
  box12184_1_gram22_run0_eq

def box12184_1_gram22 : Tree 12 := .close 16 0x30755073705353705310518785b787b0b073b3a5b0755310b0a5a075a0525120
private theorem box12184_1_gram22_checked : box12184_1_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box12184_1_gram22_run (by decide +kernel)

def box12184_1_gram20 : Tree 12 := .split 0 0x0 0 5 (133334497181351) box12184_1_gram21 box12184_1_gram22
private theorem box12184_1_gram20_checked : box12184_1_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box12184_1_gram20_run box12184_1_gram20_left_eq box12184_1_gram20_right_eq box12184_1_gram21_checked box12184_1_gram22_checked

private theorem box12184_1_gram23_run : box12184_1_gram19_right.bind (run row12184Orientation.signs 0 0x0) = box12184_1_gram19_right :=
  run_from_zero row12184Orientation.signs 0 box12184_1_gram19_right

private def box12184_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram19_right 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box12184_1_gram23_left : Option (Grid 12) := box12184_1_gram23_leftRows.map Grid.ofRows
private theorem box12184_1_gram23_left_eq : splitChild? row12184Orientation.signs box12184_1_gram19_right 0 0 0 5 (133334497181351) false = box12184_1_gram23_left := by decide +kernel

private def box12184_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram19_right 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box12184_1_gram23_right : Option (Grid 12) := box12184_1_gram23_rightRows.map Grid.ofRows
private theorem box12184_1_gram23_right_eq : splitChild? row12184Orientation.signs box12184_1_gram19_right 0 0 0 5 (133334497181351) true = box12184_1_gram23_right := by decide +kernel

private def box12184_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram23_left.bind (run row12184Orientation.signs 32 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a0537093b892b8a3b7b6a7b986b2a5b0a5b675a675b3756375b175a07582a380a3b173b0735073a653a253a05370536053653286b0b2a032a0713053203210b375637580a3b073a253a0537053653232a063702150513021305320a3b753b7b0a5b3756073a253a053705332a051a05310a253a05332a051a0a250a130b3a5a0755310))).map Grid.toRows)
private def box12184_1_gram24_run0 : Option (Grid 12) := box12184_1_gram24_run0Rows.map Grid.ofRows
private theorem box12184_1_gram24_run0_eq : (box12184_1_gram23_left.bind (run row12184Orientation.signs 32 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a0537093b892b8a3b7b6a7b986b2a5b0a5b675a675b3756375b175a07582a380a3b173b0735073a653a253a05370536053653286b0b2a032a0713053203210b375637580a3b073a253a0537053653232a063702150513021305320a3b753b7b0a5b3756073a253a053705332a051a05310a253a05332a051a0a250a130b3a5a0755310)) = box12184_1_gram24_run0 := by decide +kernel

private def box12184_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram24_run0.bind (run row12184Orientation.signs 32 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a0537093b892b8a3b7b6a7b986b2a5b0a5b675a675b3756375b175a07582a380a3b173b0735073a653a253a05370536053653286b0b2a032a0713053203210b3756375))).map Grid.toRows)
private def box12184_1_gram24_run32 : Option (Grid 12) := box12184_1_gram24_run32Rows.map Grid.ofRows
private theorem box12184_1_gram24_run32_eq : (box12184_1_gram24_run0.bind (run row12184Orientation.signs 32 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a0537093b892b8a3b7b6a7b986b2a5b0a5b675a675b3756375b175a07582a380a3b173b0735073a653a253a05370536053653286b0b2a032a0713053203210b3756375)) = box12184_1_gram24_run32 := by decide +kernel

private def box12184_1_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram24_run32.bind (run row12184Orientation.signs 20 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a05370))).map Grid.toRows)
private def box12184_1_gram24_run64 : Option (Grid 12) := box12184_1_gram24_run64Rows.map Grid.ofRows
private theorem box12184_1_gram24_run64_eq : (box12184_1_gram24_run32.bind (run row12184Orientation.signs 20 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a05370)) = box12184_1_gram24_run64 := by decide +kernel

private theorem box12184_1_gram24_run : box12184_1_gram23_left.bind (run row12184Orientation.signs 84 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a0537093b892b8a3b7b6a7b986b2a5b0a5b675a675b3756375b175a07582a380a3b173b0735073a653a253a05370536053653286b0b2a032a0713053203210b375637580a3b073a253a0537053653232a063702150513021305320a3b753b7b0a5b3756073a253a053705332a051a05310a253a05332a051a0a250a130b3a5a0755310) = box12184_1_gram24_run64 :=
  run_from_eq row12184Orientation.signs 32 52 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a0537093b892b8a3b7b6a7b986b2a5b0a5b675a675b3756375b175a07582a380a3b173b0735073a653a253a05370536053653286b0b2a032a0713053203210b375637580a3b073a253a0537053653232a063702150513021305320a3b753b7b0a5b3756073a253a053705332a051a05310a253a05332a051a0a250a130b3a5a0755310 box12184_1_gram24_run0_eq (run_from_eq row12184Orientation.signs 32 20 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a0537093b892b8a3b7b6a7b986b2a5b0a5b675a675b3756375b175a07582a380a3b173b0735073a653a253a05370536053653286b0b2a032a0713053203210b3756375 box12184_1_gram24_run32_eq (box12184_1_gram24_run64_eq))

def box12184_1_gram24 : Tree 12 := .close 84 0x8096908686b5b675607590a485a380a3a983a053605363b293629062653240b14051a8b032a0537093b892b8a3b7b6a7b986b2a5b0a5b675a675b3756375b175a07582a380a3b173b0735073a653a253a05370536053653286b0b2a032a0713053203210b375637580a3b073a253a0537053653232a063702150513021305320a3b753b7b0a5b3756073a253a053705332a051a05310a253a05332a051a0a250a130b3a5a0755310
private theorem box12184_1_gram24_checked : box12184_1_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram24_run (by decide +kernel)

private def box12184_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram23_right.bind (run row12184Orientation.signs 32 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a460539062653292b854b6b986637582a380a3a25360536532a132904186b064b053a032a0213086b9a3b7b6a7b2a5a675b3756375b0736073a253653240a153a032a0a3b76375a253a6326532b3756375653253a032a0a3b753b7b3756375a253b3a2653232a05310b26580a3a25332a051a06370a250a1305310b0a5a0756075a05260525120))).map Grid.toRows)
private def box12184_1_gram25_run0 : Option (Grid 12) := box12184_1_gram25_run0Rows.map Grid.ofRows
private theorem box12184_1_gram25_run0_eq : (box12184_1_gram23_right.bind (run row12184Orientation.signs 32 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a460539062653292b854b6b986637582a380a3a25360536532a132904186b064b053a032a0213086b9a3b7b6a7b2a5a675b3756375b0736073a253653240a153a032a0a3b76375a253a6326532b3756375653253a032a0a3b753b7b3756375a253b3a2653232a05310b26580a3a25332a051a06370a250a1305310b0a5a0756075a05260525120)) = box12184_1_gram25_run0 := by decide +kernel

private def box12184_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram25_run0.bind (run row12184Orientation.signs 32 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a460539062653292b854b6b986637582a380a3a25360536532a132904186b064b053a032a0213086b9a3b7b6a7b2a5a675b3756375b0736073a253653240a153a032a0a3b76375))).map Grid.toRows)
private def box12184_1_gram25_run32 : Option (Grid 12) := box12184_1_gram25_run32Rows.map Grid.ofRows
private theorem box12184_1_gram25_run32_eq : (box12184_1_gram25_run0.bind (run row12184Orientation.signs 32 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a460539062653292b854b6b986637582a380a3a25360536532a132904186b064b053a032a0213086b9a3b7b6a7b2a5a675b3756375b0736073a253653240a153a032a0a3b76375)) = box12184_1_gram25_run32 := by decide +kernel

private def box12184_1_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram25_run32.bind (run row12184Orientation.signs 32 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a4605390626532))).map Grid.toRows)
private def box12184_1_gram25_run64 : Option (Grid 12) := box12184_1_gram25_run64Rows.map Grid.ofRows
private theorem box12184_1_gram25_run64_eq : (box12184_1_gram25_run32.bind (run row12184Orientation.signs 32 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a4605390626532)) = box12184_1_gram25_run64 := by decide +kernel

private def box12184_1_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram25_run64.bind (run row12184Orientation.signs 32 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0))).map Grid.toRows)
private def box12184_1_gram25_run96 : Option (Grid 12) := box12184_1_gram25_run96Rows.map Grid.ofRows
private theorem box12184_1_gram25_run96_eq : (box12184_1_gram25_run64.bind (run row12184Orientation.signs 32 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0)) = box12184_1_gram25_run96 := by decide +kernel

private def box12184_1_gram25_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram25_run96.bind (run row12184Orientation.signs 13 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980))).map Grid.toRows)
private def box12184_1_gram25_run128 : Option (Grid 12) := box12184_1_gram25_run128Rows.map Grid.ofRows
private theorem box12184_1_gram25_run128_eq : (box12184_1_gram25_run96.bind (run row12184Orientation.signs 13 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980)) = box12184_1_gram25_run128 := by decide +kernel

private theorem box12184_1_gram25_run : box12184_1_gram23_right.bind (run row12184Orientation.signs 141 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a460539062653292b854b6b986637582a380a3a25360536532a132904186b064b053a032a0213086b9a3b7b6a7b2a5a675b3756375b0736073a253653240a153a032a0a3b76375a253a6326532b3756375653253a032a0a3b753b7b3756375a253b3a2653232a05310b26580a3a25332a051a06370a250a1305310b0a5a0756075a05260525120) = box12184_1_gram25_run128 :=
  run_from_eq row12184Orientation.signs 32 109 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a460539062653292b854b6b986637582a380a3a25360536532a132904186b064b053a032a0213086b9a3b7b6a7b2a5a675b3756375b0736073a253653240a153a032a0a3b76375a253a6326532b3756375653253a032a0a3b753b7b3756375a253b3a2653232a05310b26580a3a25332a051a06370a250a1305310b0a5a0756075a05260525120 box12184_1_gram25_run0_eq (run_from_eq row12184Orientation.signs 32 77 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a460539062653292b854b6b986637582a380a3a25360536532a132904186b064b053a032a0213086b9a3b7b6a7b2a5a675b3756375b0736073a253653240a153a032a0a3b76375 box12184_1_gram25_run32_eq (run_from_eq row12184Orientation.signs 32 45 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a4605390626532 box12184_1_gram25_run64_eq (run_from_eq row12184Orientation.signs 32 13 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0 box12184_1_gram25_run96_eq (box12184_1_gram25_run128_eq))))

private def box12184_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram25_run128 0 0 0 7 (181396356926838) false).map Grid.toRows)
private def box12184_1_gram25_left : Option (Grid 12) := box12184_1_gram25_leftRows.map Grid.ofRows
private theorem box12184_1_gram25_left_eq : splitChild? row12184Orientation.signs box12184_1_gram25_run128 0 0 0 7 (181396356926838) false = box12184_1_gram25_left := by decide +kernel

private def box12184_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram25_run128 0 0 0 7 (181396356926838) true).map Grid.toRows)
private def box12184_1_gram25_right : Option (Grid 12) := box12184_1_gram25_rightRows.map Grid.ofRows
private theorem box12184_1_gram25_right_eq : splitChild? row12184Orientation.signs box12184_1_gram25_run128 0 0 0 7 (181396356926838) true = box12184_1_gram25_right := by decide +kernel

private def box12184_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram25_left.bind (run row12184Orientation.signs 1 0x6310))).map Grid.toRows)
private def box12184_1_gram26_run0 : Option (Grid 12) := box12184_1_gram26_run0Rows.map Grid.ofRows
private theorem box12184_1_gram26_run0_eq : (box12184_1_gram25_left.bind (run row12184Orientation.signs 1 0x6310)) = box12184_1_gram26_run0 := by decide +kernel

private theorem box12184_1_gram26_run : box12184_1_gram25_left.bind (run row12184Orientation.signs 1 0x6310) = box12184_1_gram26_run0 :=
  box12184_1_gram26_run0_eq

def box12184_1_gram26 : Tree 12 := .close 1 0x6310
private theorem box12184_1_gram26_checked : box12184_1_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram26_run (by decide +kernel)

private def box12184_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram25_right.bind (run row12184Orientation.signs 1 0x6310))).map Grid.toRows)
private def box12184_1_gram27_run0 : Option (Grid 12) := box12184_1_gram27_run0Rows.map Grid.ofRows
private theorem box12184_1_gram27_run0_eq : (box12184_1_gram25_right.bind (run row12184Orientation.signs 1 0x6310)) = box12184_1_gram27_run0 := by decide +kernel

private theorem box12184_1_gram27_run : box12184_1_gram25_right.bind (run row12184Orientation.signs 1 0x6310) = box12184_1_gram27_run0 :=
  box12184_1_gram27_run0_eq

def box12184_1_gram27 : Tree 12 := .close 1 0x6310
private theorem box12184_1_gram27_checked : box12184_1_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box12184_1_gram27_run (by decide +kernel)

def box12184_1_gram25 : Tree 12 := .split 141 0x61b9b6a7a6756375b16561b491a460536532a13264b132a0b980a9806130213090b66375b165b06561b4a2536053653264b1903132a0b980b6a7a6756375b175b06591a461a480a3b173b073a253605390626532a132903132a0a98021506130513093b892b8a3b7b6a7b986b2a5a675b375637591a482a3a253605390626532a132513286b032a0a9802130531086b9637551a460539062653292b854b6b986637582a380a3a25360536532a132904186b064b053a032a0213086b9a3b7b6a7b2a5a675b3756375b0736073a253653240a153a032a0a3b76375a253a6326532b3756375653253a032a0a3b753b7b3756375a253b3a2653232a05310b26580a3a25332a051a06370a250a1305310b0a5a0756075a05260525120 0 7 (181396356926838) box12184_1_gram26 box12184_1_gram27
private theorem box12184_1_gram25_checked : box12184_1_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram25_run box12184_1_gram25_left_eq box12184_1_gram25_right_eq box12184_1_gram26_checked box12184_1_gram27_checked

def box12184_1_gram23 : Tree 12 := .split 0 0x0 0 5 (133334497181351) box12184_1_gram24 box12184_1_gram25
private theorem box12184_1_gram23_checked : box12184_1_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram23_run box12184_1_gram23_left_eq box12184_1_gram23_right_eq box12184_1_gram24_checked box12184_1_gram25_checked

def box12184_1_gram19 : Tree 12 := .split 0 0x0 0 7 (158265958901298) box12184_1_gram20 box12184_1_gram23
private theorem box12184_1_gram19_checked : box12184_1_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box12184_1_gram19_run box12184_1_gram19_left_eq box12184_1_gram19_right_eq box12184_1_gram20_checked box12184_1_gram23_checked

private def box12184_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram18_right.bind (run row12184Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12184_1_gram28_run0 : Option (Grid 12) := box12184_1_gram28_run0Rows.map Grid.ofRows
private theorem box12184_1_gram28_run0_eq : (box12184_1_gram18_right.bind (run row12184Orientation.signs 1 0x5120)) = box12184_1_gram28_run0 := by decide +kernel

private theorem box12184_1_gram28_run : box12184_1_gram18_right.bind (run row12184Orientation.signs 1 0x5120) = box12184_1_gram28_run0 :=
  box12184_1_gram28_run0_eq

private def box12184_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram28_run0 0 0 0 7 (158265958901298) false).map Grid.toRows)
private def box12184_1_gram28_left : Option (Grid 12) := box12184_1_gram28_leftRows.map Grid.ofRows
private theorem box12184_1_gram28_left_eq : splitChild? row12184Orientation.signs box12184_1_gram28_run0 0 0 0 7 (158265958901298) false = box12184_1_gram28_left := by decide +kernel

private def box12184_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram28_run0 0 0 0 7 (158265958901298) true).map Grid.toRows)
private def box12184_1_gram28_right : Option (Grid 12) := box12184_1_gram28_rightRows.map Grid.ofRows
private theorem box12184_1_gram28_right_eq : splitChild? row12184Orientation.signs box12184_1_gram28_run0 0 0 0 7 (158265958901298) true = box12184_1_gram28_right := by decide +kernel

private theorem box12184_1_gram29_run : box12184_1_gram28_left.bind (run row12184Orientation.signs 0 0x0) = box12184_1_gram28_left :=
  run_from_zero row12184Orientation.signs 0 box12184_1_gram28_left

private def box12184_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram28_left 0 0 0 5 (180796002362036) false).map Grid.toRows)
private def box12184_1_gram29_left : Option (Grid 12) := box12184_1_gram29_leftRows.map Grid.ofRows
private theorem box12184_1_gram29_left_eq : splitChild? row12184Orientation.signs box12184_1_gram28_left 0 0 0 5 (180796002362036) false = box12184_1_gram29_left := by decide +kernel

private def box12184_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram28_left 0 0 0 5 (180796002362036) true).map Grid.toRows)
private def box12184_1_gram29_right : Option (Grid 12) := box12184_1_gram29_rightRows.map Grid.ofRows
private theorem box12184_1_gram29_right_eq : splitChild? row12184Orientation.signs box12184_1_gram28_left 0 0 0 5 (180796002362036) true = box12184_1_gram29_right := by decide +kernel

private def box12184_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram29_left.bind (run row12184Orientation.signs 16 0x40b6403164b043104031431040b664b06052b0a5b073a0524031b3a5a0755310))).map Grid.toRows)
private def box12184_1_gram30_run0 : Option (Grid 12) := box12184_1_gram30_run0Rows.map Grid.ofRows
private theorem box12184_1_gram30_run0_eq : (box12184_1_gram29_left.bind (run row12184Orientation.signs 16 0x40b6403164b043104031431040b664b06052b0a5b073a0524031b3a5a0755310)) = box12184_1_gram30_run0 := by decide +kernel

private theorem box12184_1_gram30_run : box12184_1_gram29_left.bind (run row12184Orientation.signs 16 0x40b6403164b043104031431040b664b06052b0a5b073a0524031b3a5a0755310) = box12184_1_gram30_run0 :=
  box12184_1_gram30_run0_eq

private def box12184_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram30_run0 0 0 0 7 (135135560875757) false).map Grid.toRows)
private def box12184_1_gram30_left : Option (Grid 12) := box12184_1_gram30_leftRows.map Grid.ofRows
private theorem box12184_1_gram30_left_eq : splitChild? row12184Orientation.signs box12184_1_gram30_run0 0 0 0 7 (135135560875757) false = box12184_1_gram30_left := by decide +kernel

private def box12184_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram30_run0 0 0 0 7 (135135560875757) true).map Grid.toRows)
private def box12184_1_gram30_right : Option (Grid 12) := box12184_1_gram30_rightRows.map Grid.ofRows
private theorem box12184_1_gram30_right_eq : splitChild? row12184Orientation.signs box12184_1_gram30_run0 0 0 0 7 (135135560875757) true = box12184_1_gram30_right := by decide +kernel

private def box12184_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram30_left.bind (run row12184Orientation.signs 32 0xb0646052653240b164b03210649884966375b175b075b1838173b073507360526532403187b086b084b064b06370327021704310321053b7b3a740b6a375b075b073507372514031537051702170725071304310))).map Grid.toRows)
private def box12184_1_gram31_run0 : Option (Grid 12) := box12184_1_gram31_run0Rows.map Grid.ofRows
private theorem box12184_1_gram31_run0_eq : (box12184_1_gram30_left.bind (run row12184Orientation.signs 32 0xb0646052653240b164b03210649884966375b175b075b1838173b073507360526532403187b086b084b064b06370327021704310321053b7b3a740b6a375b075b073507372514031537051702170725071304310)) = box12184_1_gram31_run0 := by decide +kernel

private def box12184_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram31_run0.bind (run row12184Orientation.signs 10 0xb0646052653240b164b03210649884966375b175))).map Grid.toRows)
private def box12184_1_gram31_run32 : Option (Grid 12) := box12184_1_gram31_run32Rows.map Grid.ofRows
private theorem box12184_1_gram31_run32_eq : (box12184_1_gram31_run0.bind (run row12184Orientation.signs 10 0xb0646052653240b164b03210649884966375b175)) = box12184_1_gram31_run32 := by decide +kernel

private theorem box12184_1_gram31_run : box12184_1_gram30_left.bind (run row12184Orientation.signs 42 0xb0646052653240b164b03210649884966375b175b075b1838173b073507360526532403187b086b084b064b06370327021704310321053b7b3a740b6a375b075b073507372514031537051702170725071304310) = box12184_1_gram31_run32 :=
  run_from_eq row12184Orientation.signs 32 10 0xb0646052653240b164b03210649884966375b175b075b1838173b073507360526532403187b086b084b064b06370327021704310321053b7b3a740b6a375b075b073507372514031537051702170725071304310 box12184_1_gram31_run0_eq (box12184_1_gram31_run32_eq)

def box12184_1_gram31 : Tree 12 := .close 42 0xb0646052653240b164b03210649884966375b175b075b1838173b073507360526532403187b086b084b064b06370327021704310321053b7b3a740b6a375b075b073507372514031537051702170725071304310
private theorem box12184_1_gram31_checked : box12184_1_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram31_run (by decide +kernel)

private def box12184_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram30_right.bind (run row12184Orientation.signs 32 0x40b660526532403164b0431040b6b073b3a2403164b032a06370431040b6b2a56375b073a25360526532403132a06370a2505310431040b6b0a5a075607551707130))).map Grid.toRows)
private def box12184_1_gram32_run0 : Option (Grid 12) := box12184_1_gram32_run0Rows.map Grid.ofRows
private theorem box12184_1_gram32_run0_eq : (box12184_1_gram30_right.bind (run row12184Orientation.signs 32 0x40b660526532403164b0431040b6b073b3a2403164b032a06370431040b6b2a56375b073a25360526532403132a06370a2505310431040b6b0a5a075607551707130)) = box12184_1_gram32_run0 := by decide +kernel

private def box12184_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram32_run0.bind (run row12184Orientation.signs 1 0x40b6))).map Grid.toRows)
private def box12184_1_gram32_run32 : Option (Grid 12) := box12184_1_gram32_run32Rows.map Grid.ofRows
private theorem box12184_1_gram32_run32_eq : (box12184_1_gram32_run0.bind (run row12184Orientation.signs 1 0x40b6)) = box12184_1_gram32_run32 := by decide +kernel

private theorem box12184_1_gram32_run : box12184_1_gram30_right.bind (run row12184Orientation.signs 33 0x40b660526532403164b0431040b6b073b3a2403164b032a06370431040b6b2a56375b073a25360526532403132a06370a2505310431040b6b0a5a075607551707130) = box12184_1_gram32_run32 :=
  run_from_eq row12184Orientation.signs 32 1 0x40b660526532403164b0431040b6b073b3a2403164b032a06370431040b6b2a56375b073a25360526532403132a06370a2505310431040b6b0a5a075607551707130 box12184_1_gram32_run0_eq (box12184_1_gram32_run32_eq)

private def box12184_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram32_run32 0 0 0 5 (168930626066865) false).map Grid.toRows)
private def box12184_1_gram32_left : Option (Grid 12) := box12184_1_gram32_leftRows.map Grid.ofRows
private theorem box12184_1_gram32_left_eq : splitChild? row12184Orientation.signs box12184_1_gram32_run32 0 0 0 5 (168930626066865) false = box12184_1_gram32_left := by decide +kernel

private def box12184_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram32_run32 0 0 0 5 (168930626066865) true).map Grid.toRows)
private def box12184_1_gram32_right : Option (Grid 12) := box12184_1_gram32_rightRows.map Grid.ofRows
private theorem box12184_1_gram32_right_eq : splitChild? row12184Orientation.signs box12184_1_gram32_run32 0 0 0 5 (168930626066865) true = box12184_1_gram32_right := by decide +kernel

private def box12184_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram32_left.bind (run row12184Orientation.signs 32 0x409890b6b986b675607560b490a490626532405186b084b03250513086b992b853b7b6a7b986b2a5a6756375b075a07554a3b073a653a253b3a26532513286b054a082a0537051702170a2507250325053104310))).map Grid.toRows)
private def box12184_1_gram33_run0 : Option (Grid 12) := box12184_1_gram33_run0Rows.map Grid.ofRows
private theorem box12184_1_gram33_run0_eq : (box12184_1_gram32_left.bind (run row12184Orientation.signs 32 0x409890b6b986b675607560b490a490626532405186b084b03250513086b992b853b7b6a7b986b2a5a6756375b075a07554a3b073a653a253b3a26532513286b054a082a0537051702170a2507250325053104310)) = box12184_1_gram33_run0 := by decide +kernel

private def box12184_1_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram33_run0.bind (run row12184Orientation.signs 10 0x409890b6b986b675607560b490a4906265324051))).map Grid.toRows)
private def box12184_1_gram33_run32 : Option (Grid 12) := box12184_1_gram33_run32Rows.map Grid.ofRows
private theorem box12184_1_gram33_run32_eq : (box12184_1_gram33_run0.bind (run row12184Orientation.signs 10 0x409890b6b986b675607560b490a4906265324051)) = box12184_1_gram33_run32 := by decide +kernel

private theorem box12184_1_gram33_run : box12184_1_gram32_left.bind (run row12184Orientation.signs 42 0x409890b6b986b675607560b490a490626532405186b084b03250513086b992b853b7b6a7b986b2a5a6756375b075a07554a3b073a653a253b3a26532513286b054a082a0537051702170a2507250325053104310) = box12184_1_gram33_run32 :=
  run_from_eq row12184Orientation.signs 32 10 0x409890b6b986b675607560b490a490626532405186b084b03250513086b992b853b7b6a7b986b2a5a6756375b075a07554a3b073a653a253b3a26532513286b054a082a0537051702170a2507250325053104310 box12184_1_gram33_run0_eq (box12184_1_gram33_run32_eq)

def box12184_1_gram33 : Tree 12 := .close 42 0x409890b6b986b675607560b490a490626532405186b084b03250513086b992b853b7b6a7b986b2a5a6756375b075a07554a3b073a653a253b3a26532513286b054a082a0537051702170a2507250325053104310
private theorem box12184_1_gram33_checked : box12184_1_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram33_run (by decide +kernel)

private def box12184_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram32_right.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403186b032a063705370a2504310))).map Grid.toRows)
private def box12184_1_gram34_run0 : Option (Grid 12) := box12184_1_gram34_run0Rows.map Grid.ofRows
private theorem box12184_1_gram34_run0_eq : (box12184_1_gram32_right.bind (run row12184Orientation.signs 32 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403186b032a063705370a2504310)) = box12184_1_gram34_run0 := by decide +kernel

private def box12184_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram34_run0.bind (run row12184Orientation.signs 7 0xb6406498b6a78496a675b0736052))).map Grid.toRows)
private def box12184_1_gram34_run32 : Option (Grid 12) := box12184_1_gram34_run32Rows.map Grid.ofRows
private theorem box12184_1_gram34_run32_eq : (box12184_1_gram34_run0.bind (run row12184Orientation.signs 7 0xb6406498b6a78496a675b0736052)) = box12184_1_gram34_run32 := by decide +kernel

private theorem box12184_1_gram34_run : box12184_1_gram32_right.bind (run row12184Orientation.signs 39 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403186b032a063705370a2504310) = box12184_1_gram34_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403186b032a063705370a2504310 box12184_1_gram34_run0_eq (box12184_1_gram34_run32_eq)

def box12184_1_gram34 : Tree 12 := .close 39 0xb6406498b6a78496a675b07360526532403186b084b064b032a0431086b953b7b6a740b6b986b0a5a675b3756375a0756075b073a653a253b3a2a05260526532403186b032a063705370a2504310
private theorem box12184_1_gram34_checked : box12184_1_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box12184_1_gram34_run (by decide +kernel)

def box12184_1_gram32 : Tree 12 := .split 33 0x40b660526532403164b0431040b6b073b3a2403164b032a06370431040b6b2a56375b073a25360526532403132a06370a2505310431040b6b0a5a075607551707130 0 5 (168930626066865) box12184_1_gram33 box12184_1_gram34
private theorem box12184_1_gram32_checked : box12184_1_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram32_run box12184_1_gram32_left_eq box12184_1_gram32_right_eq box12184_1_gram33_checked box12184_1_gram34_checked

def box12184_1_gram30 : Tree 12 := .split 16 0x40b6403164b043104031431040b664b06052b0a5b073a0524031b3a5a0755310 0 7 (135135560875757) box12184_1_gram31 box12184_1_gram32
private theorem box12184_1_gram30_checked : box12184_1_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box12184_1_gram30_run box12184_1_gram30_left_eq box12184_1_gram30_right_eq box12184_1_gram31_checked box12184_1_gram32_checked

private def box12184_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram29_right.bind (run row12184Orientation.signs 6 0xa052a250a0756075a0525120))).map Grid.toRows)
private def box12184_1_gram35_run0 : Option (Grid 12) := box12184_1_gram35_run0Rows.map Grid.ofRows
private theorem box12184_1_gram35_run0_eq : (box12184_1_gram29_right.bind (run row12184Orientation.signs 6 0xa052a250a0756075a0525120)) = box12184_1_gram35_run0 := by decide +kernel

private theorem box12184_1_gram35_run : box12184_1_gram29_right.bind (run row12184Orientation.signs 6 0xa052a250a0756075a0525120) = box12184_1_gram35_run0 :=
  box12184_1_gram35_run0_eq

private def box12184_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram35_run0 0 0 0 7 (135135560875757) false).map Grid.toRows)
private def box12184_1_gram35_left : Option (Grid 12) := box12184_1_gram35_leftRows.map Grid.ofRows
private theorem box12184_1_gram35_left_eq : splitChild? row12184Orientation.signs box12184_1_gram35_run0 0 0 0 7 (135135560875757) false = box12184_1_gram35_left := by decide +kernel

private def box12184_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram35_run0 0 0 0 7 (135135560875757) true).map Grid.toRows)
private def box12184_1_gram35_right : Option (Grid 12) := box12184_1_gram35_rightRows.map Grid.ofRows
private theorem box12184_1_gram35_right_eq : splitChild? row12184Orientation.signs box12184_1_gram35_run0 0 0 0 7 (135135560875757) true = box12184_1_gram35_right := by decide +kernel

private def box12184_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram35_left.bind (run row12184Orientation.signs 8 0x63706120a052605243712170a2507130))).map Grid.toRows)
private def box12184_1_gram36_run0 : Option (Grid 12) := box12184_1_gram36_run0Rows.map Grid.ofRows
private theorem box12184_1_gram36_run0_eq : (box12184_1_gram35_left.bind (run row12184Orientation.signs 8 0x63706120a052605243712170a2507130)) = box12184_1_gram36_run0 := by decide +kernel

private theorem box12184_1_gram36_run : box12184_1_gram35_left.bind (run row12184Orientation.signs 8 0x63706120a052605243712170a2507130) = box12184_1_gram36_run0 :=
  box12184_1_gram36_run0_eq

private def box12184_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram36_run0 0 0 0 5 (192661378657207) false).map Grid.toRows)
private def box12184_1_gram36_left : Option (Grid 12) := box12184_1_gram36_leftRows.map Grid.ofRows
private theorem box12184_1_gram36_left_eq : splitChild? row12184Orientation.signs box12184_1_gram36_run0 0 0 0 5 (192661378657207) false = box12184_1_gram36_left := by decide +kernel

private def box12184_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram36_run0 0 0 0 5 (192661378657207) true).map Grid.toRows)
private def box12184_1_gram36_right : Option (Grid 12) := box12184_1_gram36_rightRows.map Grid.ofRows
private theorem box12184_1_gram36_right_eq : splitChild? row12184Orientation.signs box12184_1_gram36_run0 0 0 0 5 (192661378657207) true = box12184_1_gram36_right := by decide +kernel

private def box12184_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram36_left.bind (run row12184Orientation.signs 23 0x7210217661b461a4b183817387b0a6b064b0b37540b14031b3a5b1a5b0a5b175a175b075a0755370517072505310))).map Grid.toRows)
private def box12184_1_gram37_run0 : Option (Grid 12) := box12184_1_gram37_run0Rows.map Grid.ofRows
private theorem box12184_1_gram37_run0_eq : (box12184_1_gram36_left.bind (run row12184Orientation.signs 23 0x7210217661b461a4b183817387b0a6b064b0b37540b14031b3a5b1a5b0a5b175a175b075a0755370517072505310)) = box12184_1_gram37_run0 := by decide +kernel

private theorem box12184_1_gram37_run : box12184_1_gram36_left.bind (run row12184Orientation.signs 23 0x7210217661b461a4b183817387b0a6b064b0b37540b14031b3a5b1a5b0a5b175a175b075a0755370517072505310) = box12184_1_gram37_run0 :=
  box12184_1_gram37_run0_eq

def box12184_1_gram37 : Tree 12 := .close 23 0x7210217661b461a4b183817387b0a6b064b0b37540b14031b3a5b1a5b0a5b175a175b075a0755370517072505310
private theorem box12184_1_gram37_checked : box12184_1_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram37_run (by decide +kernel)

private def box12184_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram36_right.bind (run row12184Orientation.signs 32 0x64988496869486b084b064b06498b6a78496a675807360526532403187b0a6b086b084b064b032a06370431040b6b075a05260526532403164b032a063705370a2505310431040b6b0a5a0756075a0526052653240313270a250725051205310))).map Grid.toRows)
private def box12184_1_gram38_run0 : Option (Grid 12) := box12184_1_gram38_run0Rows.map Grid.ofRows
private theorem box12184_1_gram38_run0_eq : (box12184_1_gram36_right.bind (run row12184Orientation.signs 32 0x64988496869486b084b064b06498b6a78496a675807360526532403187b0a6b086b084b064b032a06370431040b6b075a05260526532403164b032a063705370a2505310431040b6b0a5a0756075a0526052653240313270a250725051205310)) = box12184_1_gram38_run0 := by decide +kernel

private def box12184_1_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram38_run0.bind (run row12184Orientation.signs 16 0x64988496869486b084b064b06498b6a78496a675807360526532403187b0a6b0))).map Grid.toRows)
private def box12184_1_gram38_run32 : Option (Grid 12) := box12184_1_gram38_run32Rows.map Grid.ofRows
private theorem box12184_1_gram38_run32_eq : (box12184_1_gram38_run0.bind (run row12184Orientation.signs 16 0x64988496869486b084b064b06498b6a78496a675807360526532403187b0a6b0)) = box12184_1_gram38_run32 := by decide +kernel

private theorem box12184_1_gram38_run : box12184_1_gram36_right.bind (run row12184Orientation.signs 48 0x64988496869486b084b064b06498b6a78496a675807360526532403187b0a6b086b084b064b032a06370431040b6b075a05260526532403164b032a063705370a2505310431040b6b0a5a0756075a0526052653240313270a250725051205310) = box12184_1_gram38_run32 :=
  run_from_eq row12184Orientation.signs 32 16 0x64988496869486b084b064b06498b6a78496a675807360526532403187b0a6b086b084b064b032a06370431040b6b075a05260526532403164b032a063705370a2505310431040b6b0a5a0756075a0526052653240313270a250725051205310 box12184_1_gram38_run0_eq (box12184_1_gram38_run32_eq)

def box12184_1_gram38 : Tree 12 := .close 48 0x64988496869486b084b064b06498b6a78496a675807360526532403187b0a6b086b084b064b032a06370431040b6b075a05260526532403164b032a063705370a2505310431040b6b0a5a0756075a0526052653240313270a250725051205310
private theorem box12184_1_gram38_checked : box12184_1_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box12184_1_gram38_run (by decide +kernel)

def box12184_1_gram36 : Tree 12 := .split 8 0x63706120a052605243712170a2507130 0 5 (192661378657207) box12184_1_gram37 box12184_1_gram38
private theorem box12184_1_gram36_checked : box12184_1_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box12184_1_gram36_run box12184_1_gram36_left_eq box12184_1_gram36_right_eq box12184_1_gram37_checked box12184_1_gram38_checked

private def box12184_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram35_right.bind (run row12184Orientation.signs 32 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403186b064b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a05260526532403164b0b2a032a063706170431040b6a6b5a2b5b2a5b0a5a253a052605265324031b2a032a06370a25061305310b0a5b1756175b075a0756075a0526052437163705170a2507130))).map Grid.toRows)
private def box12184_1_gram39_run0 : Option (Grid 12) := box12184_1_gram39_run0Rows.map Grid.ofRows
private theorem box12184_1_gram39_run0_eq : (box12184_1_gram35_right.bind (run row12184Orientation.signs 32 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403186b064b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a05260526532403164b0b2a032a063706170431040b6a6b5a2b5b2a5b0a5a253a052605265324031b2a032a06370a25061305310b0a5b1756175b075a0756075a0526052437163705170a2507130)) = box12184_1_gram39_run0 := by decide +kernel

private def box12184_1_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram39_run0.bind (run row12184Orientation.signs 32 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403186b064b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a05260526532403164b0b2a032a0))).map Grid.toRows)
private def box12184_1_gram39_run32 : Option (Grid 12) := box12184_1_gram39_run32Rows.map Grid.ofRows
private theorem box12184_1_gram39_run32_eq : (box12184_1_gram39_run0.bind (run row12184Orientation.signs 32 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403186b064b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a05260526532403164b0b2a032a0)) = box12184_1_gram39_run32 := by decide +kernel

private def box12184_1_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram39_run32.bind (run row12184Orientation.signs 32 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5))).map Grid.toRows)
private def box12184_1_gram39_run64 : Option (Grid 12) := box12184_1_gram39_run64Rows.map Grid.ofRows
private theorem box12184_1_gram39_run64_eq : (box12184_1_gram39_run32.bind (run row12184Orientation.signs 32 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5)) = box12184_1_gram39_run64 := by decide +kernel

private def box12184_1_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram39_run64.bind (run row12184Orientation.signs 32 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a05260526532))).map Grid.toRows)
private def box12184_1_gram39_run96 : Option (Grid 12) := box12184_1_gram39_run96Rows.map Grid.ofRows
private theorem box12184_1_gram39_run96_eq : (box12184_1_gram39_run64.bind (run row12184Orientation.signs 32 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a05260526532)) = box12184_1_gram39_run96 := by decide +kernel

private def box12184_1_gram39_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram39_run96.bind (run row12184Orientation.signs 3 0xa64364b043a0))).map Grid.toRows)
private def box12184_1_gram39_run128 : Option (Grid 12) := box12184_1_gram39_run128Rows.map Grid.ofRows
private theorem box12184_1_gram39_run128_eq : (box12184_1_gram39_run96.bind (run row12184Orientation.signs 3 0xa64364b043a0)) = box12184_1_gram39_run128 := by decide +kernel

private theorem box12184_1_gram39_run : box12184_1_gram35_right.bind (run row12184Orientation.signs 131 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403186b064b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a05260526532403164b0b2a032a063706170431040b6a6b5a2b5b2a5b0a5a253a052605265324031b2a032a06370a25061305310b0a5b1756175b075a0756075a0526052437163705170a2507130) = box12184_1_gram39_run128 :=
  run_from_eq row12184Orientation.signs 32 99 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403186b064b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a05260526532403164b0b2a032a063706170431040b6a6b5a2b5b2a5b0a5a253a052605265324031b2a032a06370a25061305310b0a5b1756175b075a0756075a0526052437163705170a2507130 box12184_1_gram39_run0_eq (run_from_eq row12184Orientation.signs 32 67 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403186b064b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a05260526532403164b0b2a032a0 box12184_1_gram39_run32_eq (run_from_eq row12184Orientation.signs 32 35 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5 box12184_1_gram39_run64_eq (run_from_eq row12184Orientation.signs 32 3 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a05260526532 box12184_1_gram39_run96_eq (box12184_1_gram39_run128_eq))))

def box12184_1_gram39 : Tree 12 := .close 131 0xa64364b043a06370a34043106498b6a740b68496b0a5a6756375869464a36052a041403186b084a043a06370a140a13065204310b6a740b68496b0a5a67564a3a052605265326071403186b032a06370431086b953b7b6a740b6a2b5b2a5b0a5a67561b4b3a2a052605265326071403164b0b2a032a06370431053b7b6a740b6b986b176a2b5b2a5b0a5a67561b461a4b3a2a05260526532403186b064b0b2a032a063706170a1304310b6a740b6b176a2b5b2a5b0a5a675a05260526532403164b0b2a032a063706170431040b6a6b5a2b5b2a5b0a5a253a052605265324031b2a032a06370a25061305310b0a5b1756175b075a0756075a0526052437163705170a2507130
private theorem box12184_1_gram39_checked : box12184_1_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box12184_1_gram39_run (by decide +kernel)

def box12184_1_gram35 : Tree 12 := .split 6 0xa052a250a0756075a0525120 0 7 (135135560875757) box12184_1_gram36 box12184_1_gram39
private theorem box12184_1_gram35_checked : box12184_1_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram35_run box12184_1_gram35_left_eq box12184_1_gram35_right_eq box12184_1_gram36_checked box12184_1_gram39_checked

def box12184_1_gram29 : Tree 12 := .split 0 0x0 0 5 (180796002362036) box12184_1_gram30 box12184_1_gram35
private theorem box12184_1_gram29_checked : box12184_1_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box12184_1_gram29_run box12184_1_gram29_left_eq box12184_1_gram29_right_eq box12184_1_gram30_checked box12184_1_gram35_checked

private def box12184_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram28_right.bind (run row12184Orientation.signs 7 0xa05260526370652060526075a073))).map Grid.toRows)
private def box12184_1_gram40_run0 : Option (Grid 12) := box12184_1_gram40_run0Rows.map Grid.ofRows
private theorem box12184_1_gram40_run0_eq : (box12184_1_gram28_right.bind (run row12184Orientation.signs 7 0xa05260526370652060526075a073)) = box12184_1_gram40_run0 := by decide +kernel

private theorem box12184_1_gram40_run : box12184_1_gram28_right.bind (run row12184Orientation.signs 7 0xa05260526370652060526075a073) = box12184_1_gram40_run0 :=
  box12184_1_gram40_run0_eq

private def box12184_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram40_run0 0 0 0 5 (180796002362036) false).map Grid.toRows)
private def box12184_1_gram40_left : Option (Grid 12) := box12184_1_gram40_leftRows.map Grid.ofRows
private theorem box12184_1_gram40_left_eq : splitChild? row12184Orientation.signs box12184_1_gram40_run0 0 0 0 5 (180796002362036) false = box12184_1_gram40_left := by decide +kernel

private def box12184_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram40_run0 0 0 0 5 (180796002362036) true).map Grid.toRows)
private def box12184_1_gram40_right : Option (Grid 12) := box12184_1_gram40_rightRows.map Grid.ofRows
private theorem box12184_1_gram40_right_eq : splitChild? row12184Orientation.signs box12184_1_gram40_run0 0 0 0 5 (180796002362036) true = box12184_1_gram40_right := by decide +kernel

private def box12184_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram40_left.bind (run row12184Orientation.signs 32 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a740b6b0a5a675b375637590a49062a0526052653240a164b032a0a9805360a13092b8b6a7b2a5b0a5a675637580a3a2539062a0526052653240a1904182a032a0531092b8a3b753b7b986a6b5b2a5b375637580a3a253b3a2a052653240a186b082a032a051a05360a250a130b2a5b0a56375a075a05260525360a25065205310))).map Grid.toRows)
private def box12184_1_gram41_run0 : Option (Grid 12) := box12184_1_gram41_run0Rows.map Grid.ofRows
private theorem box12184_1_gram41_run0_eq : (box12184_1_gram40_left.bind (run row12184Orientation.signs 32 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a740b6b0a5a675b375637590a49062a0526052653240a164b032a0a9805360a13092b8b6a7b2a5b0a5a675637580a3a2539062a0526052653240a1904182a032a0531092b8a3b753b7b986a6b5b2a5b375637580a3a253b3a2a052653240a186b082a032a051a05360a250a130b2a5b0a56375a075a05260525360a25065205310)) = box12184_1_gram41_run0 := by decide +kernel

private def box12184_1_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram41_run0.bind (run row12184Orientation.signs 32 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a740b6b0a5a675b375637590a49062a0526052653240a164b032a0a9805360a13092b8b6a7b2a5b0a5a675637580a3a2539062a0526052653240a1904182a032a0))).map Grid.toRows)
private def box12184_1_gram41_run32 : Option (Grid 12) := box12184_1_gram41_run32Rows.map Grid.ofRows
private theorem box12184_1_gram41_run32_eq : (box12184_1_gram41_run0.bind (run row12184Orientation.signs 32 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a740b6b0a5a675b375637590a49062a0526052653240a164b032a0a9805360a13092b8b6a7b2a5b0a5a675637580a3a2539062a0526052653240a1904182a032a0)) = box12184_1_gram41_run32 := by decide +kernel

private def box12184_1_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram41_run32.bind (run row12184Orientation.signs 18 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a7))).map Grid.toRows)
private def box12184_1_gram41_run64 : Option (Grid 12) := box12184_1_gram41_run64Rows.map Grid.ofRows
private theorem box12184_1_gram41_run64_eq : (box12184_1_gram41_run32.bind (run row12184Orientation.signs 18 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a7)) = box12184_1_gram41_run64 := by decide +kernel

private theorem box12184_1_gram41_run : box12184_1_gram40_left.bind (run row12184Orientation.signs 82 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a740b6b0a5a675b375637590a49062a0526052653240a164b032a0a9805360a13092b8b6a7b2a5b0a5a675637580a3a2539062a0526052653240a1904182a032a0531092b8a3b753b7b986a6b5b2a5b375637580a3a253b3a2a052653240a186b082a032a051a05360a250a130b2a5b0a56375a075a05260525360a25065205310) = box12184_1_gram41_run64 :=
  run_from_eq row12184Orientation.signs 32 50 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a740b6b0a5a675b375637590a49062a0526052653240a164b032a0a9805360a13092b8b6a7b2a5b0a5a675637580a3a2539062a0526052653240a1904182a032a0531092b8a3b753b7b986a6b5b2a5b375637580a3a253b3a2a052653240a186b082a032a051a05360a250a130b2a5b0a56375a075a05260525360a25065205310 box12184_1_gram41_run0_eq (run_from_eq row12184Orientation.signs 32 18 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a740b6b0a5a675b375637590a49062a0526052653240a164b032a0a9805360a13092b8b6a7b2a5b0a5a675637580a3a2539062a0526052653240a1904182a032a0 box12184_1_gram41_run32_eq (box12184_1_gram41_run64_eq))

def box12184_1_gram41 : Tree 12 := .close 82 0xa190a940a140409890b691a490a480a360526532403184a043a0b980a9804310a3b7b6a740b6b0a5a675b375637590a49062a0526052653240a164b032a0a9805360a13092b8b6a7b2a5b0a5a675637580a3a2539062a0526052653240a1904182a032a0531092b8a3b753b7b986a6b5b2a5b375637580a3a253b3a2a052653240a186b082a032a051a05360a250a130b2a5b0a56375a075a05260525360a25065205310
private theorem box12184_1_gram41_checked : box12184_1_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram41_run (by decide +kernel)

private def box12184_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram40_right.bind (run row12184Orientation.signs 9 0xa041a13040b6b076b075a075a05260526570))).map Grid.toRows)
private def box12184_1_gram42_run0 : Option (Grid 12) := box12184_1_gram42_run0Rows.map Grid.ofRows
private theorem box12184_1_gram42_run0_eq : (box12184_1_gram40_right.bind (run row12184Orientation.signs 9 0xa041a13040b6b076b075a075a05260526570)) = box12184_1_gram42_run0 := by decide +kernel

private theorem box12184_1_gram42_run : box12184_1_gram40_right.bind (run row12184Orientation.signs 9 0xa041a13040b6b076b075a075a05260526570) = box12184_1_gram42_run0 :=
  box12184_1_gram42_run0_eq

def box12184_1_gram42 : Tree 12 := .close 9 0xa041a13040b6b076b075a075a05260526570
private theorem box12184_1_gram42_checked : box12184_1_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box12184_1_gram42_run (by decide +kernel)

def box12184_1_gram40 : Tree 12 := .split 7 0xa05260526370652060526075a073 0 5 (180796002362036) box12184_1_gram41 box12184_1_gram42
private theorem box12184_1_gram40_checked : box12184_1_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram40_run box12184_1_gram40_left_eq box12184_1_gram40_right_eq box12184_1_gram41_checked box12184_1_gram42_checked

def box12184_1_gram28 : Tree 12 := .split 1 0x5120 0 7 (158265958901298) box12184_1_gram29 box12184_1_gram40
private theorem box12184_1_gram28_checked : box12184_1_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram28_run box12184_1_gram28_left_eq box12184_1_gram28_right_eq box12184_1_gram29_checked box12184_1_gram40_checked

def box12184_1_gram18 : Tree 12 := .split 0 0x0 0 5 (157065249771694) box12184_1_gram19 box12184_1_gram28
theorem box12184_1_gram18_checked : box12184_1_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram18_run box12184_1_gram18_left_eq box12184_1_gram18_right_eq box12184_1_gram19_checked box12184_1_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
