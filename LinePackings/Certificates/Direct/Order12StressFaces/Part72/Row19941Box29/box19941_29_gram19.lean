module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_29_gram19_run : box19941_29_gram18_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram18_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram18_left

private def box19941_29_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram18_left 0 0 3 11 (-130578416770590) false).map Grid.toRows)
private def box19941_29_gram19_left : Option (Grid 12) := box19941_29_gram19_leftRows.map Grid.ofRows
private theorem box19941_29_gram19_left_eq : splitChild? row19941Orientation.signs box19941_29_gram18_left 0 0 3 11 (-130578416770590) false = box19941_29_gram19_left := by decide +kernel

private def box19941_29_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram18_left 0 0 3 11 (-130578416770590) true).map Grid.toRows)
private def box19941_29_gram19_right : Option (Grid 12) := box19941_29_gram19_rightRows.map Grid.ofRows
private theorem box19941_29_gram19_right_eq : splitChild? row19941Orientation.signs box19941_29_gram18_left 0 0 3 11 (-130578416770590) true = box19941_29_gram19_right := by decide +kernel

private def box19941_29_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram19_left.bind (run row19941Orientation.signs 3 0x817393b887b3))).map Grid.toRows)
private def box19941_29_gram20_run0 : Option (Grid 12) := box19941_29_gram20_run0Rows.map Grid.ofRows
private theorem box19941_29_gram20_run0_eq : (box19941_29_gram19_left.bind (run row19941Orientation.signs 3 0x817393b887b3)) = box19941_29_gram20_run0 := by decide +kernel

private theorem box19941_29_gram20_run : box19941_29_gram19_left.bind (run row19941Orientation.signs 3 0x817393b887b3) = box19941_29_gram20_run0 :=
  box19941_29_gram20_run0_eq

private def box19941_29_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram20_run0 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram20_left : Option (Grid 12) := box19941_29_gram20_leftRows.map Grid.ofRows
private theorem box19941_29_gram20_left_eq : splitChild? row19941Orientation.signs box19941_29_gram20_run0 0 0 1 11 (40577268231256) false = box19941_29_gram20_left := by decide +kernel

private def box19941_29_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram20_run0 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram20_right : Option (Grid 12) := box19941_29_gram20_rightRows.map Grid.ofRows
private theorem box19941_29_gram20_right_eq : splitChild? row19941Orientation.signs box19941_29_gram20_run0 0 0 1 11 (40577268231256) true = box19941_29_gram20_right := by decide +kernel

private def box19941_29_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram20_left.bind (run row19941Orientation.signs 7 0x6153803143b081b340b1b731b031))).map Grid.toRows)
private def box19941_29_gram21_run0 : Option (Grid 12) := box19941_29_gram21_run0Rows.map Grid.ofRows
private theorem box19941_29_gram21_run0_eq : (box19941_29_gram20_left.bind (run row19941Orientation.signs 7 0x6153803143b081b340b1b731b031)) = box19941_29_gram21_run0 := by decide +kernel

private theorem box19941_29_gram21_run : box19941_29_gram20_left.bind (run row19941Orientation.signs 7 0x6153803143b081b340b1b731b031) = box19941_29_gram21_run0 :=
  box19941_29_gram21_run0_eq

private def box19941_29_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram21_run0 0 0 4 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram21_left : Option (Grid 12) := box19941_29_gram21_leftRows.map Grid.ofRows
private theorem box19941_29_gram21_left_eq : splitChild? row19941Orientation.signs box19941_29_gram21_run0 0 0 4 11 (40577268231256) false = box19941_29_gram21_left := by decide +kernel

private def box19941_29_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram21_run0 0 0 4 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram21_right : Option (Grid 12) := box19941_29_gram21_rightRows.map Grid.ofRows
private theorem box19941_29_gram21_right_eq : splitChild? row19941Orientation.signs box19941_29_gram21_run0 0 0 4 11 (40577268231256) true = box19941_29_gram21_right := by decide +kernel

private def box19941_29_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram21_left.bind (run row19941Orientation.signs 32 0x81308094906260949243904390626052653263b142b1903164b061b0213093b850b44253b9439243b65242b1b671b251321093b82153b943534154baa5b49384918484b3425354b143b140b184b0))).map Grid.toRows)
private def box19941_29_gram22_run0 : Option (Grid 12) := box19941_29_gram22_run0Rows.map Grid.ofRows
private theorem box19941_29_gram22_run0_eq : (box19941_29_gram21_left.bind (run row19941Orientation.signs 32 0x81308094906260949243904390626052653263b142b1903164b061b0213093b850b44253b9439243b65242b1b671b251321093b82153b943534154baa5b49384918484b3425354b143b140b184b0)) = box19941_29_gram22_run0 := by decide +kernel

private def box19941_29_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram22_run0.bind (run row19941Orientation.signs 7 0x8130809490626094924390439062))).map Grid.toRows)
private def box19941_29_gram22_run32 : Option (Grid 12) := box19941_29_gram22_run32Rows.map Grid.ofRows
private theorem box19941_29_gram22_run32_eq : (box19941_29_gram22_run0.bind (run row19941Orientation.signs 7 0x8130809490626094924390439062)) = box19941_29_gram22_run32 := by decide +kernel

private theorem box19941_29_gram22_run : box19941_29_gram21_left.bind (run row19941Orientation.signs 39 0x81308094906260949243904390626052653263b142b1903164b061b0213093b850b44253b9439243b65242b1b671b251321093b82153b943534154baa5b49384918484b3425354b143b140b184b0) = box19941_29_gram22_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x81308094906260949243904390626052653263b142b1903164b061b0213093b850b44253b9439243b65242b1b671b251321093b82153b943534154baa5b49384918484b3425354b143b140b184b0 box19941_29_gram22_run0_eq (box19941_29_gram22_run32_eq)

def box19941_29_gram22 : Tree 12 := .close 39 0x81308094906260949243904390626052653263b142b1903164b061b0213093b850b44253b9439243b65242b1b671b251321093b82153b943534154baa5b49384918484b3425354b143b140b184b0
private theorem box19941_29_gram22_checked : box19941_29_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram22_run (by decide +kernel)

private def box19941_29_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram21_right.bind (run row19941Orientation.signs 6 0xb65242b1b671b251425354b1))).map Grid.toRows)
private def box19941_29_gram23_run0 : Option (Grid 12) := box19941_29_gram23_run0Rows.map Grid.ofRows
private theorem box19941_29_gram23_run0_eq : (box19941_29_gram21_right.bind (run row19941Orientation.signs 6 0xb65242b1b671b251425354b1)) = box19941_29_gram23_run0 := by decide +kernel

private theorem box19941_29_gram23_run : box19941_29_gram21_right.bind (run row19941Orientation.signs 6 0xb65242b1b671b251425354b1) = box19941_29_gram23_run0 :=
  box19941_29_gram23_run0_eq

private def box19941_29_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram23_run0 0 0 3 11 (-136203488554299) false).map Grid.toRows)
private def box19941_29_gram23_left : Option (Grid 12) := box19941_29_gram23_leftRows.map Grid.ofRows
private theorem box19941_29_gram23_left_eq : splitChild? row19941Orientation.signs box19941_29_gram23_run0 0 0 3 11 (-136203488554299) false = box19941_29_gram23_left := by decide +kernel

private def box19941_29_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram23_run0 0 0 3 11 (-136203488554299) true).map Grid.toRows)
private def box19941_29_gram23_right : Option (Grid 12) := box19941_29_gram23_rightRows.map Grid.ofRows
private theorem box19941_29_gram23_right_eq : splitChild? row19941Orientation.signs box19941_29_gram23_run0 0 0 3 11 (-136203488554299) true = box19941_29_gram23_right := by decide +kernel

private def box19941_29_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram23_left.bind (run row19941Orientation.signs 32 0x8130809490626094908492439062605242b160b1b671b251502184b061b02130321093b861b442532153b943924342b1b671b2519041803164b061b03240213032109384918484b381b34253215353b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_29_gram24_run0 : Option (Grid 12) := box19941_29_gram24_run0Rows.map Grid.ofRows
private theorem box19941_29_gram24_run0_eq : (box19941_29_gram23_left.bind (run row19941Orientation.signs 32 0x8130809490626094908492439062605242b160b1b671b251502184b061b02130321093b861b442532153b943924342b1b671b2519041803164b061b03240213032109384918484b381b34253215353b143b140b1b671b731b031)) = box19941_29_gram24_run0 := by decide +kernel

private def box19941_29_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram24_run0.bind (run row19941Orientation.signs 13 0x8130809490626094908492439062605242b160b1b671b2515021))).map Grid.toRows)
private def box19941_29_gram24_run32 : Option (Grid 12) := box19941_29_gram24_run32Rows.map Grid.ofRows
private theorem box19941_29_gram24_run32_eq : (box19941_29_gram24_run0.bind (run row19941Orientation.signs 13 0x8130809490626094908492439062605242b160b1b671b2515021)) = box19941_29_gram24_run32 := by decide +kernel

private theorem box19941_29_gram24_run : box19941_29_gram23_left.bind (run row19941Orientation.signs 45 0x8130809490626094908492439062605242b160b1b671b251502184b061b02130321093b861b442532153b943924342b1b671b2519041803164b061b03240213032109384918484b381b34253215353b143b140b1b671b731b031) = box19941_29_gram24_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x8130809490626094908492439062605242b160b1b671b251502184b061b02130321093b861b442532153b943924342b1b671b2519041803164b061b03240213032109384918484b381b34253215353b143b140b1b671b731b031 box19941_29_gram24_run0_eq (box19941_29_gram24_run32_eq)

def box19941_29_gram24 : Tree 12 := .close 45 0x8130809490626094908492439062605242b160b1b671b251502184b061b02130321093b861b442532153b943924342b1b671b2519041803164b061b03240213032109384918484b381b34253215353b143b140b1b671b731b031
private theorem box19941_29_gram24_checked : box19941_29_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram24_run (by decide +kernel)

private def box19941_29_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram23_right.bind (run row19941Orientation.signs 29 0x409880949062609492439043906260b193b861b4b94392436052653263b1b6719031803164b061b0324050b49384918484b381b3425343b1b031))).map Grid.toRows)
private def box19941_29_gram25_run0 : Option (Grid 12) := box19941_29_gram25_run0Rows.map Grid.ofRows
private theorem box19941_29_gram25_run0_eq : (box19941_29_gram23_right.bind (run row19941Orientation.signs 29 0x409880949062609492439043906260b193b861b4b94392436052653263b1b6719031803164b061b0324050b49384918484b381b3425343b1b031)) = box19941_29_gram25_run0 := by decide +kernel

private theorem box19941_29_gram25_run : box19941_29_gram23_right.bind (run row19941Orientation.signs 29 0x409880949062609492439043906260b193b861b4b94392436052653263b1b6719031803164b061b0324050b49384918484b381b3425343b1b031) = box19941_29_gram25_run0 :=
  box19941_29_gram25_run0_eq

def box19941_29_gram25 : Tree 12 := .close 29 0x409880949062609492439043906260b193b861b4b94392436052653263b1b6719031803164b061b0324050b49384918484b381b3425343b1b031
private theorem box19941_29_gram25_checked : box19941_29_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram25_run (by decide +kernel)

def box19941_29_gram23 : Tree 12 := .split 6 0xb65242b1b671b251425354b1 3 11 (-136203488554299) box19941_29_gram24 box19941_29_gram25
private theorem box19941_29_gram23_checked : box19941_29_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram21_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram23_run box19941_29_gram23_left_eq box19941_29_gram23_right_eq box19941_29_gram24_checked box19941_29_gram25_checked

def box19941_29_gram21 : Tree 12 := .split 7 0x6153803143b081b340b1b731b031 4 11 (40577268231256) box19941_29_gram22 box19941_29_gram23
private theorem box19941_29_gram21_checked : box19941_29_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram21_run box19941_29_gram21_left_eq box19941_29_gram21_right_eq box19941_29_gram22_checked box19941_29_gram23_checked

private def box19941_29_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram20_right.bind (run row19941Orientation.signs 11 0x657161b0431040b1b671b031b073708181b3b652b731))).map Grid.toRows)
private def box19941_29_gram26_run0 : Option (Grid 12) := box19941_29_gram26_run0Rows.map Grid.ofRows
private theorem box19941_29_gram26_run0_eq : (box19941_29_gram20_right.bind (run row19941Orientation.signs 11 0x657161b0431040b1b671b031b073708181b3b652b731)) = box19941_29_gram26_run0 := by decide +kernel

private theorem box19941_29_gram26_run : box19941_29_gram20_right.bind (run row19941Orientation.signs 11 0x657161b0431040b1b671b031b073708181b3b652b731) = box19941_29_gram26_run0 :=
  box19941_29_gram26_run0_eq

private def box19941_29_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram26_run0 0 0 4 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram26_left : Option (Grid 12) := box19941_29_gram26_leftRows.map Grid.ofRows
private theorem box19941_29_gram26_left_eq : splitChild? row19941Orientation.signs box19941_29_gram26_run0 0 0 4 11 (40577268231256) false = box19941_29_gram26_left := by decide +kernel

private def box19941_29_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram26_run0 0 0 4 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram26_right : Option (Grid 12) := box19941_29_gram26_rightRows.map Grid.ofRows
private theorem box19941_29_gram26_right_eq : splitChild? row19941Orientation.signs box19941_29_gram26_run0 0 0 4 11 (40577268231256) true = box19941_29_gram26_right := by decide +kernel

private def box19941_29_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram26_left.bind (run row19941Orientation.signs 19 0x61b064b02153b67161b06052653263b150b1534184b061b050b4b65254b143b140b1b671b251))).map Grid.toRows)
private def box19941_29_gram27_run0 : Option (Grid 12) := box19941_29_gram27_run0Rows.map Grid.ofRows
private theorem box19941_29_gram27_run0_eq : (box19941_29_gram26_left.bind (run row19941Orientation.signs 19 0x61b064b02153b67161b06052653263b150b1534184b061b050b4b65254b143b140b1b671b251)) = box19941_29_gram27_run0 := by decide +kernel

private theorem box19941_29_gram27_run : box19941_29_gram26_left.bind (run row19941Orientation.signs 19 0x61b064b02153b67161b06052653263b150b1534184b061b050b4b65254b143b140b1b671b251) = box19941_29_gram27_run0 :=
  box19941_29_gram27_run0_eq

private def box19941_29_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram27_run0 0 0 1 11 (46202340014964) false).map Grid.toRows)
private def box19941_29_gram27_left : Option (Grid 12) := box19941_29_gram27_leftRows.map Grid.ofRows
private theorem box19941_29_gram27_left_eq : splitChild? row19941Orientation.signs box19941_29_gram27_run0 0 0 1 11 (46202340014964) false = box19941_29_gram27_left := by decide +kernel

private def box19941_29_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram27_run0 0 0 1 11 (46202340014964) true).map Grid.toRows)
private def box19941_29_gram27_right : Option (Grid 12) := box19941_29_gram27_rightRows.map Grid.ofRows
private theorem box19941_29_gram27_right_eq : splitChild? row19941Orientation.signs box19941_29_gram27_run0 0 0 1 11 (46202340014964) true = box19941_29_gram27_right := by decide +kernel

private def box19941_29_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram27_left.bind (run row19941Orientation.signs 18 0xb68363b161b0b680b64060b4869484b3b6526052653243b150b140b16351b251b03161b0))).map Grid.toRows)
private def box19941_29_gram28_run0 : Option (Grid 12) := box19941_29_gram28_run0Rows.map Grid.ofRows
private theorem box19941_29_gram28_run0_eq : (box19941_29_gram27_left.bind (run row19941Orientation.signs 18 0xb68363b161b0b680b64060b4869484b3b6526052653243b150b140b16351b251b03161b0)) = box19941_29_gram28_run0 := by decide +kernel

private theorem box19941_29_gram28_run : box19941_29_gram27_left.bind (run row19941Orientation.signs 18 0xb68363b161b0b680b64060b4869484b3b6526052653243b150b140b16351b251b03161b0) = box19941_29_gram28_run0 :=
  box19941_29_gram28_run0_eq

def box19941_29_gram28 : Tree 12 := .close 18 0xb68363b161b0b680b64060b4869484b3b6526052653243b150b140b16351b251b03161b0
private theorem box19941_29_gram28_checked : box19941_29_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram27_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram28_run (by decide +kernel)

private def box19941_29_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram27_right.bind (run row19941Orientation.signs 32 0x9064904390626052653264b160b1b651923161b0b68063502130321093b861b4869491849084b96481b321535062b652605265326351b2515341904184b064b081b061b0b6802130321060b48694918484b32153b6526052653254b163b143b150b140b1b671b251b731b03121303210))).map Grid.toRows)
private def box19941_29_gram29_run0 : Option (Grid 12) := box19941_29_gram29_run0Rows.map Grid.ofRows
private theorem box19941_29_gram29_run0_eq : (box19941_29_gram27_right.bind (run row19941Orientation.signs 32 0x9064904390626052653264b160b1b651923161b0b68063502130321093b861b4869491849084b96481b321535062b652605265326351b2515341904184b064b081b061b0b6802130321060b48694918484b32153b6526052653254b163b143b150b140b1b671b251b731b03121303210)) = box19941_29_gram29_run0 := by decide +kernel

private def box19941_29_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram29_run0.bind (run row19941Orientation.signs 24 0x9064904390626052653264b160b1b651923161b0b68063502130321093b861b4869491849084b96481b321535062b652))).map Grid.toRows)
private def box19941_29_gram29_run32 : Option (Grid 12) := box19941_29_gram29_run32Rows.map Grid.ofRows
private theorem box19941_29_gram29_run32_eq : (box19941_29_gram29_run0.bind (run row19941Orientation.signs 24 0x9064904390626052653264b160b1b651923161b0b68063502130321093b861b4869491849084b96481b321535062b652)) = box19941_29_gram29_run32 := by decide +kernel

private theorem box19941_29_gram29_run : box19941_29_gram27_right.bind (run row19941Orientation.signs 56 0x9064904390626052653264b160b1b651923161b0b68063502130321093b861b4869491849084b96481b321535062b652605265326351b2515341904184b064b081b061b0b6802130321060b48694918484b32153b6526052653254b163b143b150b140b1b671b251b731b03121303210) = box19941_29_gram29_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x9064904390626052653264b160b1b651923161b0b68063502130321093b861b4869491849084b96481b321535062b652605265326351b2515341904184b064b081b061b0b6802130321060b48694918484b32153b6526052653254b163b143b150b140b1b671b251b731b03121303210 box19941_29_gram29_run0_eq (box19941_29_gram29_run32_eq)

def box19941_29_gram29 : Tree 12 := .close 56 0x9064904390626052653264b160b1b651923161b0b68063502130321093b861b4869491849084b96481b321535062b652605265326351b2515341904184b064b081b061b0b6802130321060b48694918484b32153b6526052653254b163b143b150b140b1b671b251b731b03121303210
private theorem box19941_29_gram29_checked : box19941_29_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram29_run (by decide +kernel)

def box19941_29_gram27 : Tree 12 := .split 19 0x61b064b02153b67161b06052653263b150b1534184b061b050b4b65254b143b140b1b671b251 1 11 (46202340014964) box19941_29_gram28 box19941_29_gram29
private theorem box19941_29_gram27_checked : box19941_29_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram26_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram27_run box19941_29_gram27_left_eq box19941_29_gram27_right_eq box19941_29_gram28_checked box19941_29_gram29_checked

private def box19941_29_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram26_right.bind (run row19941Orientation.signs 19 0x64b042b561b4b67164b061b06052653263b150b1534161b050b4b65254b143b1b671b25184b0))).map Grid.toRows)
private def box19941_29_gram30_run0 : Option (Grid 12) := box19941_29_gram30_run0Rows.map Grid.ofRows
private theorem box19941_29_gram30_run0_eq : (box19941_29_gram26_right.bind (run row19941Orientation.signs 19 0x64b042b561b4b67164b061b06052653263b150b1534161b050b4b65254b143b1b671b25184b0)) = box19941_29_gram30_run0 := by decide +kernel

private theorem box19941_29_gram30_run : box19941_29_gram26_right.bind (run row19941Orientation.signs 19 0x64b042b561b4b67164b061b06052653263b150b1534161b050b4b65254b143b1b671b25184b0) = box19941_29_gram30_run0 :=
  box19941_29_gram30_run0_eq

private def box19941_29_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram30_run0 0 0 1 11 (46202340014964) false).map Grid.toRows)
private def box19941_29_gram30_left : Option (Grid 12) := box19941_29_gram30_leftRows.map Grid.ofRows
private theorem box19941_29_gram30_left_eq : splitChild? row19941Orientation.signs box19941_29_gram30_run0 0 0 1 11 (46202340014964) false = box19941_29_gram30_left := by decide +kernel

private def box19941_29_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram30_run0 0 0 1 11 (46202340014964) true).map Grid.toRows)
private def box19941_29_gram30_right : Option (Grid 12) := box19941_29_gram30_rightRows.map Grid.ofRows
private theorem box19941_29_gram30_right_eq : splitChild? row19941Orientation.signs box19941_29_gram30_run0 0 0 1 11 (46202340014964) true = box19941_29_gram30_right := by decide +kernel

private def box19941_29_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram30_left.bind (run row19941Orientation.signs 32 0x908686946094908486b390626052653263b160b19041b631803184b064b061b0b680b64061b48694918484b381b39243b6526052653243b160b150b140b1b6716351b251b731b03161b03210))).map Grid.toRows)
private def box19941_29_gram31_run0 : Option (Grid 12) := box19941_29_gram31_run0Rows.map Grid.ofRows
private theorem box19941_29_gram31_run0_eq : (box19941_29_gram30_left.bind (run row19941Orientation.signs 32 0x908686946094908486b390626052653263b160b19041b631803184b064b061b0b680b64061b48694918484b381b39243b6526052653243b160b150b140b1b6716351b251b731b03161b03210)) = box19941_29_gram31_run0 := by decide +kernel

private def box19941_29_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram31_run0.bind (run row19941Orientation.signs 6 0x908686946094908486b39062))).map Grid.toRows)
private def box19941_29_gram31_run32 : Option (Grid 12) := box19941_29_gram31_run32Rows.map Grid.ofRows
private theorem box19941_29_gram31_run32_eq : (box19941_29_gram31_run0.bind (run row19941Orientation.signs 6 0x908686946094908486b39062)) = box19941_29_gram31_run32 := by decide +kernel

private theorem box19941_29_gram31_run : box19941_29_gram30_left.bind (run row19941Orientation.signs 38 0x908686946094908486b390626052653263b160b19041b631803184b064b061b0b680b64061b48694918484b381b39243b6526052653243b160b150b140b1b6716351b251b731b03161b03210) = box19941_29_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x908686946094908486b390626052653263b160b19041b631803184b064b061b0b680b64061b48694918484b381b39243b6526052653243b160b150b140b1b6716351b251b731b03161b03210 box19941_29_gram31_run0_eq (box19941_29_gram31_run32_eq)

def box19941_29_gram31 : Tree 12 := .close 38 0x908686946094908486b390626052653263b160b19041b631803184b064b061b0b680b64061b48694918484b381b39243b6526052653243b160b150b140b1b6716351b251b731b03161b03210
private theorem box19941_29_gram31_checked : box19941_29_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram31_run (by decide +kernel)

private def box19941_29_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram30_right.bind (run row19941Orientation.signs 29 0x813080949062605260b481b392436532b6716351904184b081b061b0321042b5b26591842153653254b163b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_29_gram32_run0 : Option (Grid 12) := box19941_29_gram32_run0Rows.map Grid.ofRows
private theorem box19941_29_gram32_run0_eq : (box19941_29_gram30_right.bind (run row19941Orientation.signs 29 0x813080949062605260b481b392436532b6716351904184b081b061b0321042b5b26591842153653254b163b143b150b140b1b671b251b731b031)) = box19941_29_gram32_run0 := by decide +kernel

private theorem box19941_29_gram32_run : box19941_29_gram30_right.bind (run row19941Orientation.signs 29 0x813080949062605260b481b392436532b6716351904184b081b061b0321042b5b26591842153653254b163b143b150b140b1b671b251b731b031) = box19941_29_gram32_run0 :=
  box19941_29_gram32_run0_eq

def box19941_29_gram32 : Tree 12 := .close 29 0x813080949062605260b481b392436532b6716351904184b081b061b0321042b5b26591842153653254b163b143b150b140b1b671b251b731b031
private theorem box19941_29_gram32_checked : box19941_29_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram32_run (by decide +kernel)

def box19941_29_gram30 : Tree 12 := .split 19 0x64b042b561b4b67164b061b06052653263b150b1534161b050b4b65254b143b1b671b25184b0 1 11 (46202340014964) box19941_29_gram31 box19941_29_gram32
private theorem box19941_29_gram30_checked : box19941_29_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram26_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram30_run box19941_29_gram30_left_eq box19941_29_gram30_right_eq box19941_29_gram31_checked box19941_29_gram32_checked

def box19941_29_gram26 : Tree 12 := .split 11 0x657161b0431040b1b671b031b073708181b3b652b731 4 11 (40577268231256) box19941_29_gram27 box19941_29_gram30
private theorem box19941_29_gram26_checked : box19941_29_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram26_run box19941_29_gram26_left_eq box19941_29_gram26_right_eq box19941_29_gram27_checked box19941_29_gram30_checked

def box19941_29_gram20 : Tree 12 := .split 3 0x817393b887b3 1 11 (40577268231256) box19941_29_gram21 box19941_29_gram26
private theorem box19941_29_gram20_checked : box19941_29_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram20_run box19941_29_gram20_left_eq box19941_29_gram20_right_eq box19941_29_gram21_checked box19941_29_gram26_checked

private def box19941_29_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram19_right.bind (run row19941Orientation.signs 2 0x43bab031))).map Grid.toRows)
private def box19941_29_gram33_run0 : Option (Grid 12) := box19941_29_gram33_run0Rows.map Grid.ofRows
private theorem box19941_29_gram33_run0_eq : (box19941_29_gram19_right.bind (run row19941Orientation.signs 2 0x43bab031)) = box19941_29_gram33_run0 := by decide +kernel

private theorem box19941_29_gram33_run : box19941_29_gram19_right.bind (run row19941Orientation.signs 2 0x43bab031) = box19941_29_gram33_run0 :=
  box19941_29_gram33_run0_eq

private def box19941_29_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram33_run0 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram33_left : Option (Grid 12) := box19941_29_gram33_leftRows.map Grid.ofRows
private theorem box19941_29_gram33_left_eq : splitChild? row19941Orientation.signs box19941_29_gram33_run0 0 0 1 11 (40577268231256) false = box19941_29_gram33_left := by decide +kernel

private def box19941_29_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram33_run0 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram33_right : Option (Grid 12) := box19941_29_gram33_rightRows.map Grid.ofRows
private theorem box19941_29_gram33_right_eq : splitChild? row19941Orientation.signs box19941_29_gram33_run0 0 0 1 11 (40577268231256) true = box19941_29_gram33_right := by decide +kernel

private def box19941_29_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram33_left.bind (run row19941Orientation.signs 10 0x6571803161b081b3b65240b1b671b731b03181b0))).map Grid.toRows)
private def box19941_29_gram34_run0 : Option (Grid 12) := box19941_29_gram34_run0Rows.map Grid.ofRows
private theorem box19941_29_gram34_run0_eq : (box19941_29_gram33_left.bind (run row19941Orientation.signs 10 0x6571803161b081b3b65240b1b671b731b03181b0)) = box19941_29_gram34_run0 := by decide +kernel

private theorem box19941_29_gram34_run : box19941_29_gram33_left.bind (run row19941Orientation.signs 10 0x6571803161b081b3b65240b1b671b731b03181b0) = box19941_29_gram34_run0 :=
  box19941_29_gram34_run0_eq

private def box19941_29_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram34_run0 0 0 4 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram34_left : Option (Grid 12) := box19941_29_gram34_leftRows.map Grid.ofRows
private theorem box19941_29_gram34_left_eq : splitChild? row19941Orientation.signs box19941_29_gram34_run0 0 0 4 11 (40577268231256) false = box19941_29_gram34_left := by decide +kernel

private def box19941_29_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram34_run0 0 0 4 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram34_right : Option (Grid 12) := box19941_29_gram34_rightRows.map Grid.ofRows
private theorem box19941_29_gram34_right_eq : splitChild? row19941Orientation.signs box19941_29_gram34_run0 0 0 4 11 (40577268231256) true = box19941_29_gram34_right := by decide +kernel

private def box19941_29_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram34_left.bind (run row19941Orientation.signs 32 0x9043906293b86094b9439243904390626052653260329031503164b06320321093b82153b9439243605242b1b671534154ba9384918484b34253504354b143b140b1))).map Grid.toRows)
private def box19941_29_gram35_run0 : Option (Grid 12) := box19941_29_gram35_run0Rows.map Grid.ofRows
private theorem box19941_29_gram35_run0_eq : (box19941_29_gram34_left.bind (run row19941Orientation.signs 32 0x9043906293b86094b9439243904390626052653260329031503164b06320321093b82153b9439243605242b1b671534154ba9384918484b34253504354b143b140b1)) = box19941_29_gram35_run0 := by decide +kernel

private def box19941_29_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram35_run0.bind (run row19941Orientation.signs 1 0x9043))).map Grid.toRows)
private def box19941_29_gram35_run32 : Option (Grid 12) := box19941_29_gram35_run32Rows.map Grid.ofRows
private theorem box19941_29_gram35_run32_eq : (box19941_29_gram35_run0.bind (run row19941Orientation.signs 1 0x9043)) = box19941_29_gram35_run32 := by decide +kernel

private theorem box19941_29_gram35_run : box19941_29_gram34_left.bind (run row19941Orientation.signs 33 0x9043906293b86094b9439243904390626052653260329031503164b06320321093b82153b9439243605242b1b671534154ba9384918484b34253504354b143b140b1) = box19941_29_gram35_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x9043906293b86094b9439243904390626052653260329031503164b06320321093b82153b9439243605242b1b671534154ba9384918484b34253504354b143b140b1 box19941_29_gram35_run0_eq (box19941_29_gram35_run32_eq)

def box19941_29_gram35 : Tree 12 := .close 33 0x9043906293b86094b9439243904390626052653260329031503164b06320321093b82153b9439243605242b1b671534154ba9384918484b34253504354b143b140b1
private theorem box19941_29_gram35_checked : box19941_29_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram34_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram35_run (by decide +kernel)

private def box19941_29_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram34_right.bind (run row19941Orientation.signs 32 0xb38484b3b4838490439093b8b943906293b86094b943924390439062603242b1903164b03240213093b84253b94392436032b67161b0324093b84253b943b652605242b15341b24050b49384918484b3425354b143b1))).map Grid.toRows)
private def box19941_29_gram36_run0 : Option (Grid 12) := box19941_29_gram36_run0Rows.map Grid.ofRows
private theorem box19941_29_gram36_run0_eq : (box19941_29_gram34_right.bind (run row19941Orientation.signs 32 0xb38484b3b4838490439093b8b943906293b86094b943924390439062603242b1903164b03240213093b84253b94392436032b67161b0324093b84253b943b652605242b15341b24050b49384918484b3425354b143b1)) = box19941_29_gram36_run0 := by decide +kernel

private def box19941_29_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram36_run0.bind (run row19941Orientation.signs 11 0xb38484b3b4838490439093b8b943906293b86094b943))).map Grid.toRows)
private def box19941_29_gram36_run32 : Option (Grid 12) := box19941_29_gram36_run32Rows.map Grid.ofRows
private theorem box19941_29_gram36_run32_eq : (box19941_29_gram36_run0.bind (run row19941Orientation.signs 11 0xb38484b3b4838490439093b8b943906293b86094b943)) = box19941_29_gram36_run32 := by decide +kernel

private theorem box19941_29_gram36_run : box19941_29_gram34_right.bind (run row19941Orientation.signs 43 0xb38484b3b4838490439093b8b943906293b86094b943924390439062603242b1903164b03240213093b84253b94392436032b67161b0324093b84253b943b652605242b15341b24050b49384918484b3425354b143b1) = box19941_29_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xb38484b3b4838490439093b8b943906293b86094b943924390439062603242b1903164b03240213093b84253b94392436032b67161b0324093b84253b943b652605242b15341b24050b49384918484b3425354b143b1 box19941_29_gram36_run0_eq (box19941_29_gram36_run32_eq)

def box19941_29_gram36 : Tree 12 := .close 43 0xb38484b3b4838490439093b8b943906293b86094b943924390439062603242b1903164b03240213093b84253b94392436032b67161b0324093b84253b943b652605242b15341b24050b49384918484b3425354b143b1
private theorem box19941_29_gram36_checked : box19941_29_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram36_run (by decide +kernel)

def box19941_29_gram34 : Tree 12 := .split 10 0x6571803161b081b3b65240b1b671b731b03181b0 4 11 (40577268231256) box19941_29_gram35 box19941_29_gram36
private theorem box19941_29_gram34_checked : box19941_29_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram33_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram34_run box19941_29_gram34_left_eq box19941_29_gram34_right_eq box19941_29_gram35_checked box19941_29_gram36_checked

private def box19941_29_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram33_right.bind (run row19941Orientation.signs 32 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694215350626052653264b160b1b651635161b0b680213061b460b4869460526532b651635164b061b0b680321086946153b6526052653260b1b671635184b064b061b02130b21061532153605265326032b6716351803161b0321081b321536052653250b1b6716571534181b061b050b4b65254b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_29_gram37_run0 : Option (Grid 12) := box19941_29_gram37_run0Rows.map Grid.ofRows
private theorem box19941_29_gram37_run0_eq : (box19941_29_gram33_right.bind (run row19941Orientation.signs 32 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694215350626052653264b160b1b651635161b0b680213061b460b4869460526532b651635164b061b0b680321086946153b6526052653260b1b671635184b064b061b02130b21061532153605265326032b6716351803161b0321081b321536052653250b1b6716571534181b061b050b4b65254b143b140b1b671b051b731b031)) = box19941_29_gram37_run0 := by decide +kernel

private def box19941_29_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram37_run0.bind (run row19941Orientation.signs 32 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694215350626052653264b160b1b651635161b0b680213061b460b4869460526532b651635164b061b0b680321086946153b6526052653260b1b671635184b064b0))).map Grid.toRows)
private def box19941_29_gram37_run32 : Option (Grid 12) := box19941_29_gram37_run32Rows.map Grid.ofRows
private theorem box19941_29_gram37_run32_eq : (box19941_29_gram37_run0.bind (run row19941Orientation.signs 32 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694215350626052653264b160b1b651635161b0b680213061b460b4869460526532b651635164b061b0b680321086946153b6526052653260b1b671635184b064b0)) = box19941_29_gram37_run32 := by decide +kernel

private def box19941_29_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram37_run32.bind (run row19941Orientation.signs 16 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694))).map Grid.toRows)
private def box19941_29_gram37_run64 : Option (Grid 12) := box19941_29_gram37_run64Rows.map Grid.ofRows
private theorem box19941_29_gram37_run64_eq : (box19941_29_gram37_run32.bind (run row19941Orientation.signs 16 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694)) = box19941_29_gram37_run64 := by decide +kernel

private theorem box19941_29_gram37_run : box19941_29_gram33_right.bind (run row19941Orientation.signs 80 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694215350626052653264b160b1b651635161b0b680213061b460b4869460526532b651635164b061b0b680321086946153b6526052653260b1b671635184b064b061b02130b21061532153605265326032b6716351803161b0321081b321536052653250b1b6716571534181b061b050b4b65254b143b140b1b671b051b731b031) = box19941_29_gram37_run64 :=
  run_from_eq row19941Orientation.signs 32 48 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694215350626052653264b160b1b651635161b0b680213061b460b4869460526532b651635164b061b0b680321086946153b6526052653260b1b671635184b064b061b02130b21061532153605265326032b6716351803161b0321081b321536052653250b1b6716571534181b061b050b4b65254b143b140b1b671b051b731b031 box19941_29_gram37_run0_eq (run_from_eq row19941Orientation.signs 32 16 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694215350626052653264b160b1b651635161b0b680213061b460b4869460526532b651635164b061b0b680321086946153b6526052653260b1b671635184b064b0 box19941_29_gram37_run32_eq (box19941_29_gram37_run64_eq))

def box19941_29_gram37 : Tree 12 := .close 80 0x10535362506265b163b153b160b15361b05161b0b680b640321061b460b48694215350626052653264b160b1b651635161b0b680213061b460b4869460526532b651635164b061b0b680321086946153b6526052653260b1b671635184b064b061b02130b21061532153605265326032b6716351803161b0321081b321536052653250b1b6716571534181b061b050b4b65254b143b140b1b671b051b731b031
private theorem box19941_29_gram37_checked : box19941_29_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram37_run (by decide +kernel)

def box19941_29_gram33 : Tree 12 := .split 2 0x43bab031 1 11 (40577268231256) box19941_29_gram34 box19941_29_gram37
private theorem box19941_29_gram33_checked : box19941_29_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram33_run box19941_29_gram33_left_eq box19941_29_gram33_right_eq box19941_29_gram34_checked box19941_29_gram37_checked

def box19941_29_gram19 : Tree 12 := .split 0 0x0 3 11 (-130578416770590) box19941_29_gram20 box19941_29_gram33
theorem box19941_29_gram19_checked : box19941_29_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram19_run box19941_29_gram19_left_eq box19941_29_gram19_right_eq box19941_29_gram20_checked box19941_29_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
