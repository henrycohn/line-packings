module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box22837_8_start : Option (Grid 12) := box22837_8_startRows.map Grid.ofRows
private theorem box22837_8_start_eq : (some (angleStart row22837Pattern row22837Cuts (208959985835573, 209329421742506))) = box22837_8_start := by decide +kernel

private def box22837_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_start.bind (run row22837Orientation.signs 24 0x5031213032102153a532b4a1537121303210a398b17571a4a18421535371502121303210b3a9a1872153853121303210))).map Grid.toRows)
private def box22837_8_gram0_run0 : Option (Grid 12) := box22837_8_gram0_run0Rows.map Grid.ofRows
private theorem box22837_8_gram0_run0_eq : (box22837_8_start.bind (run row22837Orientation.signs 24 0x5031213032102153a532b4a1537121303210a398b17571a4a18421535371502121303210b3a9a1872153853121303210)) = box22837_8_gram0_run0 := by decide +kernel

private theorem box22837_8_gram0_run : box22837_8_start.bind (run row22837Orientation.signs 24 0x5031213032102153a532b4a1537121303210a398b17571a4a18421535371502121303210b3a9a1872153853121303210) = box22837_8_gram0_run0 :=
  box22837_8_gram0_run0_eq

private def box22837_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_8_gram0_run0 0 0 3 4 (117929211075023) false).map Grid.toRows)
private def box22837_8_gram0_left : Option (Grid 12) := box22837_8_gram0_leftRows.map Grid.ofRows
private theorem box22837_8_gram0_left_eq : splitChild? row22837Orientation.signs box22837_8_gram0_run0 0 0 3 4 (117929211075023) false = box22837_8_gram0_left := by decide +kernel

private def box22837_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_8_gram0_run0 0 0 3 4 (117929211075023) true).map Grid.toRows)
private def box22837_8_gram0_right : Option (Grid 12) := box22837_8_gram0_rightRows.map Grid.ofRows
private theorem box22837_8_gram0_right_eq : splitChild? row22837Orientation.signs box22837_8_gram0_run0 0 0 3 4 (117929211075023) true = box22837_8_gram0_right := by decide +kernel

private def box22837_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram0_left.bind (run row22837Orientation.signs 10 0x6490403185744351a051805154878574a5415431))).map Grid.toRows)
private def box22837_8_gram1_run0 : Option (Grid 12) := box22837_8_gram1_run0Rows.map Grid.ofRows
private theorem box22837_8_gram1_run0_eq : (box22837_8_gram0_left.bind (run row22837Orientation.signs 10 0x6490403185744351a051805154878574a5415431)) = box22837_8_gram1_run0 := by decide +kernel

private theorem box22837_8_gram1_run : box22837_8_gram0_left.bind (run row22837Orientation.signs 10 0x6490403185744351a051805154878574a5415431) = box22837_8_gram1_run0 :=
  box22837_8_gram1_run0_eq

private def box22837_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_8_gram1_run0 0 0 3 4 (96188248389966) false).map Grid.toRows)
private def box22837_8_gram1_left : Option (Grid 12) := box22837_8_gram1_leftRows.map Grid.ofRows
private theorem box22837_8_gram1_left_eq : splitChild? row22837Orientation.signs box22837_8_gram1_run0 0 0 3 4 (96188248389966) false = box22837_8_gram1_left := by decide +kernel

private def box22837_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_8_gram1_run0 0 0 3 4 (96188248389966) true).map Grid.toRows)
private def box22837_8_gram1_right : Option (Grid 12) := box22837_8_gram1_rightRows.map Grid.ofRows
private theorem box22837_8_gram1_right_eq : splitChild? row22837Orientation.signs box22837_8_gram1_run0 0 0 3 4 (96188248389966) true = box22837_8_gram1_right := by decide +kernel

private def box22837_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram1_left.bind (run row22837Orientation.signs 1 0x8543))).map Grid.toRows)
private def box22837_8_gram2_run0 : Option (Grid 12) := box22837_8_gram2_run0Rows.map Grid.ofRows
private theorem box22837_8_gram2_run0_eq : (box22837_8_gram1_left.bind (run row22837Orientation.signs 1 0x8543)) = box22837_8_gram2_run0 := by decide +kernel

private theorem box22837_8_gram2_run : box22837_8_gram1_left.bind (run row22837Orientation.signs 1 0x8543) = box22837_8_gram2_run0 :=
  box22837_8_gram2_run0_eq

def box22837_8_gram2 : Tree 12 := .close 1 0x8543
private theorem box22837_8_gram2_checked : box22837_8_gram2.checkToFrom row22837Orientation.signs (fun _ => false) box22837_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box22837_8_gram2_run (by decide +kernel)

private def box22837_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram1_right.bind (run row22837Orientation.signs 15 0x65baa5b6a6b5a5845483854365a25481a5418541a640a184a08481434031))).map Grid.toRows)
private def box22837_8_gram3_run0 : Option (Grid 12) := box22837_8_gram3_run0Rows.map Grid.ofRows
private theorem box22837_8_gram3_run0_eq : (box22837_8_gram1_right.bind (run row22837Orientation.signs 15 0x65baa5b6a6b5a5845483854365a25481a5418541a640a184a08481434031)) = box22837_8_gram3_run0 := by decide +kernel

private theorem box22837_8_gram3_run : box22837_8_gram1_right.bind (run row22837Orientation.signs 15 0x65baa5b6a6b5a5845483854365a25481a5418541a640a184a08481434031) = box22837_8_gram3_run0 :=
  box22837_8_gram3_run0_eq

def box22837_8_gram3 : Tree 12 := .close 15 0x65baa5b6a6b5a5845483854365a25481a5418541a640a184a08481434031
private theorem box22837_8_gram3_checked : box22837_8_gram3.checkToFrom row22837Orientation.signs (fun _ => false) box22837_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box22837_8_gram3_run (by decide +kernel)

def box22837_8_gram1 : Tree 12 := .split 10 0x6490403185744351a051805154878574a5415431 3 4 (96188248389966) box22837_8_gram2 box22837_8_gram3
private theorem box22837_8_gram1_checked : box22837_8_gram1.checkToFrom row22837Orientation.signs (fun _ => false) box22837_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22837_8_gram1_run box22837_8_gram1_left_eq box22837_8_gram1_right_eq box22837_8_gram2_checked box22837_8_gram3_checked

private def box22837_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram0_right.bind (run row22837Orientation.signs 21 0xb0513210215321303210b175215321303210215375322130321073842153213032102153a05121303210))).map Grid.toRows)
private def box22837_8_gram4_run0 : Option (Grid 12) := box22837_8_gram4_run0Rows.map Grid.ofRows
private theorem box22837_8_gram4_run0_eq : (box22837_8_gram0_right.bind (run row22837Orientation.signs 21 0xb0513210215321303210b175215321303210215375322130321073842153213032102153a05121303210)) = box22837_8_gram4_run0 := by decide +kernel

private theorem box22837_8_gram4_run : box22837_8_gram0_right.bind (run row22837Orientation.signs 21 0xb0513210215321303210b175215321303210215375322130321073842153213032102153a05121303210) = box22837_8_gram4_run0 :=
  box22837_8_gram4_run0_eq

private def box22837_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_8_gram4_run0 0 0 3 4 (140714566598727) false).map Grid.toRows)
private def box22837_8_gram4_left : Option (Grid 12) := box22837_8_gram4_leftRows.map Grid.ofRows
private theorem box22837_8_gram4_left_eq : splitChild? row22837Orientation.signs box22837_8_gram4_run0 0 0 3 4 (140714566598727) false = box22837_8_gram4_left := by decide +kernel

private def box22837_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_8_gram4_run0 0 0 3 4 (140714566598727) true).map Grid.toRows)
private def box22837_8_gram4_right : Option (Grid 12) := box22837_8_gram4_rightRows.map Grid.ofRows
private theorem box22837_8_gram4_right_eq : splitChild? row22837Orientation.signs box22837_8_gram4_run0 0 0 3 4 (140714566598727) true = box22837_8_gram4_right := by decide +kernel

private def box22837_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram4_left.bind (run row22837Orientation.signs 32 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a64065baa674b0546052b4a06490a64065bab0546052b4a0a64065baa674b054b4a06490a640b0546052b4a065bab054a532b871b4a092a0a6406540b375b175a674b054a573a2737532b4a06490a9407384a08490438043a34154314031))).map Grid.toRows)
private def box22837_8_gram5_run0 : Option (Grid 12) := box22837_8_gram5_run0Rows.map Grid.ofRows
private theorem box22837_8_gram5_run0_eq : (box22837_8_gram4_left.bind (run row22837Orientation.signs 32 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a64065baa674b0546052b4a06490a64065bab0546052b4a0a64065baa674b054b4a06490a640b0546052b4a065bab054a532b871b4a092a0a6406540b375b175a674b054a573a2737532b4a06490a9407384a08490438043a34154314031)) = box22837_8_gram5_run0 := by decide +kernel

private def box22837_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram5_run0.bind (run row22837Orientation.signs 32 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a64065baa674b0546052b4a06490a64065bab0546052b4a0a64065baa674))).map Grid.toRows)
private def box22837_8_gram5_run32 : Option (Grid 12) := box22837_8_gram5_run32Rows.map Grid.ofRows
private theorem box22837_8_gram5_run32_eq : (box22837_8_gram5_run0.bind (run row22837Orientation.signs 32 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a64065baa674b0546052b4a06490a64065bab0546052b4a0a64065baa674)) = box22837_8_gram5_run32 := by decide +kernel

private def box22837_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram5_run32.bind (run row22837Orientation.signs 25 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a0))).map Grid.toRows)
private def box22837_8_gram5_run64 : Option (Grid 12) := box22837_8_gram5_run64Rows.map Grid.ofRows
private theorem box22837_8_gram5_run64_eq : (box22837_8_gram5_run32.bind (run row22837Orientation.signs 25 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a0)) = box22837_8_gram5_run64 := by decide +kernel

private theorem box22837_8_gram5_run : box22837_8_gram4_left.bind (run row22837Orientation.signs 89 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a64065baa674b0546052b4a06490a64065bab0546052b4a0a64065baa674b054b4a06490a640b0546052b4a065bab054a532b871b4a092a0a6406540b375b175a674b054a573a2737532b4a06490a9407384a08490438043a34154314031) = box22837_8_gram5_run64 :=
  run_from_eq row22837Orientation.signs 32 57 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a64065baa674b0546052b4a06490a64065bab0546052b4a0a64065baa674b054b4a06490a640b0546052b4a065bab054a532b871b4a092a0a6406540b375b175a674b054a573a2737532b4a06490a9407384a08490438043a34154314031 box22837_8_gram5_run0_eq (run_from_eq row22837Orientation.signs 32 25 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a64065baa674b0546052b4a06490a64065bab0546052b4a0a64065baa674 box22837_8_gram5_run32_eq (box22837_8_gram5_run64_eq))

private def box22837_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_8_gram5_run64 0 0 3 4 (129321888836875) false).map Grid.toRows)
private def box22837_8_gram5_left : Option (Grid 12) := box22837_8_gram5_leftRows.map Grid.ofRows
private theorem box22837_8_gram5_left_eq : splitChild? row22837Orientation.signs box22837_8_gram5_run64 0 0 3 4 (129321888836875) false = box22837_8_gram5_left := by decide +kernel

private def box22837_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_8_gram5_run64 0 0 3 4 (129321888836875) true).map Grid.toRows)
private def box22837_8_gram5_right : Option (Grid 12) := box22837_8_gram5_rightRows.map Grid.ofRows
private theorem box22837_8_gram5_right_eq : splitChild? row22837Orientation.signs box22837_8_gram5_run64 0 0 3 4 (129321888836875) true = box22837_8_gram5_right := by decide +kernel

private def box22837_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram5_left.bind (run row22837Orientation.signs 32 0xb07676959765b0a470a497847684b0649562a0627652605275326571b06195317621b4a092a0a6906490b460a940984065ba61baa5b6a6b571a476847384a184b084a084b05481936193a2739843954391439043804365a295626052a532a541a34154314031b4a06490a64065406340))).map Grid.toRows)
private def box22837_8_gram6_run0 : Option (Grid 12) := box22837_8_gram6_run0Rows.map Grid.ofRows
private theorem box22837_8_gram6_run0_eq : (box22837_8_gram5_left.bind (run row22837Orientation.signs 32 0xb07676959765b0a470a497847684b0649562a0627652605275326571b06195317621b4a092a0a6906490b460a940984065ba61baa5b6a6b571a476847384a184b084a084b05481936193a2739843954391439043804365a295626052a532a541a34154314031b4a06490a64065406340)) = box22837_8_gram6_run0 := by decide +kernel

private def box22837_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram6_run0.bind (run row22837Orientation.signs 24 0xb07676959765b0a470a497847684b0649562a0627652605275326571b06195317621b4a092a0a6906490b460a9409840))).map Grid.toRows)
private def box22837_8_gram6_run32 : Option (Grid 12) := box22837_8_gram6_run32Rows.map Grid.ofRows
private theorem box22837_8_gram6_run32_eq : (box22837_8_gram6_run0.bind (run row22837Orientation.signs 24 0xb07676959765b0a470a497847684b0649562a0627652605275326571b06195317621b4a092a0a6906490b460a9409840)) = box22837_8_gram6_run32 := by decide +kernel

private theorem box22837_8_gram6_run : box22837_8_gram5_left.bind (run row22837Orientation.signs 56 0xb07676959765b0a470a497847684b0649562a0627652605275326571b06195317621b4a092a0a6906490b460a940984065ba61baa5b6a6b571a476847384a184b084a084b05481936193a2739843954391439043804365a295626052a532a541a34154314031b4a06490a64065406340) = box22837_8_gram6_run32 :=
  run_from_eq row22837Orientation.signs 32 24 0xb07676959765b0a470a497847684b0649562a0627652605275326571b06195317621b4a092a0a6906490b460a940984065ba61baa5b6a6b571a476847384a184b084a084b05481936193a2739843954391439043804365a295626052a532a541a34154314031b4a06490a64065406340 box22837_8_gram6_run0_eq (box22837_8_gram6_run32_eq)

def box22837_8_gram6 : Tree 12 := .close 56 0xb07676959765b0a470a497847684b0649562a0627652605275326571b06195317621b4a092a0a6906490b460a940984065ba61baa5b6a6b571a476847384a184b084a084b05481936193a2739843954391439043804365a295626052a532a541a34154314031b4a06490a64065406340
private theorem box22837_8_gram6_checked : box22837_8_gram6.checkToFrom row22837Orientation.signs (fun _ => false) box22837_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box22837_8_gram6_run (by decide +kernel)

private def box22837_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram5_right.bind (run row22837Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22837_8_gram7_run0 : Option (Grid 12) := box22837_8_gram7_run0Rows.map Grid.ofRows
private theorem box22837_8_gram7_run0_eq : (box22837_8_gram5_right.bind (run row22837Orientation.signs 1 0x8043)) = box22837_8_gram7_run0 := by decide +kernel

private theorem box22837_8_gram7_run : box22837_8_gram5_right.bind (run row22837Orientation.signs 1 0x8043) = box22837_8_gram7_run0 :=
  box22837_8_gram7_run0_eq

def box22837_8_gram7 : Tree 12 := .close 1 0x8043
private theorem box22837_8_gram7_checked : box22837_8_gram7.checkToFrom row22837Orientation.signs (fun _ => false) box22837_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box22837_8_gram7_run (by decide +kernel)

def box22837_8_gram5 : Tree 12 := .split 89 0x86ba65ba63bab3a9b9a6a674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a640654065baa674b0546052b4a06490a64065baa674b0546052b4a06490a64065bab0546052b4a0a64065baa674b054b4a06490a640b0546052b4a065bab054a532b871b4a092a0a6406540b375b175a674b054a573a2737532b4a06490a9407384a08490438043a34154314031 3 4 (129321888836875) box22837_8_gram6 box22837_8_gram7
private theorem box22837_8_gram5_checked : box22837_8_gram5.checkToFrom row22837Orientation.signs (fun _ => false) box22837_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box22837_8_gram5_run box22837_8_gram5_left_eq box22837_8_gram5_right_eq box22837_8_gram6_checked box22837_8_gram7_checked

private def box22837_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_8_gram4_right.bind (run row22837Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22837_8_gram8_run0 : Option (Grid 12) := box22837_8_gram8_run0Rows.map Grid.ofRows
private theorem box22837_8_gram8_run0_eq : (box22837_8_gram4_right.bind (run row22837Orientation.signs 1 0x8043)) = box22837_8_gram8_run0 := by decide +kernel

private theorem box22837_8_gram8_run : box22837_8_gram4_right.bind (run row22837Orientation.signs 1 0x8043) = box22837_8_gram8_run0 :=
  box22837_8_gram8_run0_eq

def box22837_8_gram8 : Tree 12 := .close 1 0x8043
private theorem box22837_8_gram8_checked : box22837_8_gram8.checkToFrom row22837Orientation.signs (fun _ => false) box22837_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box22837_8_gram8_run (by decide +kernel)

def box22837_8_gram4 : Tree 12 := .split 21 0xb0513210215321303210b175215321303210215375322130321073842153213032102153a05121303210 3 4 (140714566598727) box22837_8_gram5 box22837_8_gram8
private theorem box22837_8_gram4_checked : box22837_8_gram4.checkToFrom row22837Orientation.signs (fun _ => false) box22837_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box22837_8_gram4_run box22837_8_gram4_left_eq box22837_8_gram4_right_eq box22837_8_gram5_checked box22837_8_gram8_checked

def box22837_8_gram0 : Tree 12 := .split 24 0x5031213032102153a532b4a1537121303210a398b17571a4a18421535371502121303210b3a9a1872153853121303210 3 4 (117929211075023) box22837_8_gram1 box22837_8_gram4
private theorem box22837_8_gram0_checked : box22837_8_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_8_start = true :=
  Tree.checkToFrom_split_eq box22837_8_gram0_run box22837_8_gram0_left_eq box22837_8_gram0_right_eq box22837_8_gram1_checked box22837_8_gram4_checked

def box22837_8 : CoherenceTree 12 := .box box22837_8_gram0

theorem box22837_8_checked : box22837_8.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22837_8_gram0)
    box22837_8_start_eq box22837_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
