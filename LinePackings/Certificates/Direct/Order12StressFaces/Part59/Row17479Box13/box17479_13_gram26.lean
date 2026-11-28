module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box13.Bounds

/-! # Gram checks for row 17479 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram0_right.bind (run row17479Orientation.signs 14 0x5032425121303210518221303210b1545182213032102185ba75b581))).map Grid.toRows)
private def box17479_13_gram26_run0 : Option (Grid 12) := box17479_13_gram26_run0Rows.map Grid.ofRows
private theorem box17479_13_gram26_run0_eq : (box17479_13_gram0_right.bind (run row17479Orientation.signs 14 0x5032425121303210518221303210b1545182213032102185ba75b581)) = box17479_13_gram26_run0 := by decide +kernel

private theorem box17479_13_gram26_run : box17479_13_gram0_right.bind (run row17479Orientation.signs 14 0x5032425121303210518221303210b1545182213032102185ba75b581) = box17479_13_gram26_run0 :=
  box17479_13_gram26_run0_eq

private def box17479_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram26_run0 0 0 0 5 (121141165179092) false).map Grid.toRows)
private def box17479_13_gram26_left : Option (Grid 12) := box17479_13_gram26_leftRows.map Grid.ofRows
private theorem box17479_13_gram26_left_eq : splitChild? row17479Orientation.signs box17479_13_gram26_run0 0 0 0 5 (121141165179092) false = box17479_13_gram26_left := by decide +kernel

private def box17479_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram26_run0 0 0 0 5 (121141165179092) true).map Grid.toRows)
private def box17479_13_gram26_right : Option (Grid 12) := box17479_13_gram26_rightRows.map Grid.ofRows
private theorem box17479_13_gram26_right_eq : splitChild? row17479Orientation.signs box17479_13_gram26_run0 0 0 0 5 (121141165179092) true = box17479_13_gram26_right := by decide +kernel

private def box17479_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram26_left.bind (run row17479Orientation.signs 11 0x95629231924391434321946060524251405150215120))).map Grid.toRows)
private def box17479_13_gram27_run0 : Option (Grid 12) := box17479_13_gram27_run0Rows.map Grid.ofRows
private theorem box17479_13_gram27_run0_eq : (box17479_13_gram26_left.bind (run row17479Orientation.signs 11 0x95629231924391434321946060524251405150215120)) = box17479_13_gram27_run0 := by decide +kernel

private theorem box17479_13_gram27_run : box17479_13_gram26_left.bind (run row17479Orientation.signs 11 0x95629231924391434321946060524251405150215120) = box17479_13_gram27_run0 :=
  box17479_13_gram27_run0_eq

private def box17479_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram27_run0 0 0 0 5 (89872165235799) false).map Grid.toRows)
private def box17479_13_gram27_left : Option (Grid 12) := box17479_13_gram27_leftRows.map Grid.ofRows
private theorem box17479_13_gram27_left_eq : splitChild? row17479Orientation.signs box17479_13_gram27_run0 0 0 0 5 (89872165235799) false = box17479_13_gram27_left := by decide +kernel

private def box17479_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram27_run0 0 0 0 5 (89872165235799) true).map Grid.toRows)
private def box17479_13_gram27_right : Option (Grid 12) := box17479_13_gram27_rightRows.map Grid.ofRows
private theorem box17479_13_gram27_right_eq : splitChild? row17479Orientation.signs box17479_13_gram27_run0 0 0 0 5 (89872165235799) true = box17479_13_gram27_right := by decide +kernel

private def box17479_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram27_left.bind (run row17479Orientation.signs 6 0x215021303210502121505120))).map Grid.toRows)
private def box17479_13_gram28_run0 : Option (Grid 12) := box17479_13_gram28_run0Rows.map Grid.ofRows
private theorem box17479_13_gram28_run0_eq : (box17479_13_gram27_left.bind (run row17479Orientation.signs 6 0x215021303210502121505120)) = box17479_13_gram28_run0 := by decide +kernel

private theorem box17479_13_gram28_run : box17479_13_gram27_left.bind (run row17479Orientation.signs 6 0x215021303210502121505120) = box17479_13_gram28_run0 :=
  box17479_13_gram28_run0_eq

def box17479_13_gram28 : Tree 12 := .close 6 0x215021303210502121505120
private theorem box17479_13_gram28_checked : box17479_13_gram28.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box17479_13_gram28_run (by decide +kernel)

private def box17479_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram27_right.bind (run row17479Orientation.signs 9 0x2130321097a5a39570959560605221505310))).map Grid.toRows)
private def box17479_13_gram29_run0 : Option (Grid 12) := box17479_13_gram29_run0Rows.map Grid.ofRows
private theorem box17479_13_gram29_run0_eq : (box17479_13_gram27_right.bind (run row17479Orientation.signs 9 0x2130321097a5a39570959560605221505310)) = box17479_13_gram29_run0 := by decide +kernel

private theorem box17479_13_gram29_run : box17479_13_gram27_right.bind (run row17479Orientation.signs 9 0x2130321097a5a39570959560605221505310) = box17479_13_gram29_run0 :=
  box17479_13_gram29_run0_eq

private def box17479_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram29_run0 0 0 1 5 (144200958425496) false).map Grid.toRows)
private def box17479_13_gram29_left : Option (Grid 12) := box17479_13_gram29_leftRows.map Grid.ofRows
private theorem box17479_13_gram29_left_eq : splitChild? row17479Orientation.signs box17479_13_gram29_run0 0 0 1 5 (144200958425496) false = box17479_13_gram29_left := by decide +kernel

private def box17479_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram29_run0 0 0 1 5 (144200958425496) true).map Grid.toRows)
private def box17479_13_gram29_right : Option (Grid 12) := box17479_13_gram29_rightRows.map Grid.ofRows
private theorem box17479_13_gram29_right_eq : splitChild? row17479Orientation.signs box17479_13_gram29_run0 0 0 1 5 (144200958425496) true = box17479_13_gram29_right := by decide +kernel

private def box17479_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram29_left.bind (run row17479Orientation.signs 2 0xb0544251))).map Grid.toRows)
private def box17479_13_gram30_run0 : Option (Grid 12) := box17479_13_gram30_run0Rows.map Grid.ofRows
private theorem box17479_13_gram30_run0_eq : (box17479_13_gram29_left.bind (run row17479Orientation.signs 2 0xb0544251)) = box17479_13_gram30_run0 := by decide +kernel

private theorem box17479_13_gram30_run : box17479_13_gram29_left.bind (run row17479Orientation.signs 2 0xb0544251) = box17479_13_gram30_run0 :=
  box17479_13_gram30_run0_eq

private def box17479_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram30_run0 0 0 0 5 (105506665207445) false).map Grid.toRows)
private def box17479_13_gram30_left : Option (Grid 12) := box17479_13_gram30_leftRows.map Grid.ofRows
private theorem box17479_13_gram30_left_eq : splitChild? row17479Orientation.signs box17479_13_gram30_run0 0 0 0 5 (105506665207445) false = box17479_13_gram30_left := by decide +kernel

private def box17479_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram30_run0 0 0 0 5 (105506665207445) true).map Grid.toRows)
private def box17479_13_gram30_right : Option (Grid 12) := box17479_13_gram30_rightRows.map Grid.ofRows
private theorem box17479_13_gram30_right_eq : splitChild? row17479Orientation.signs box17479_13_gram30_run0 0 0 0 5 (105506665207445) true = box17479_13_gram30_right := by decide +kernel

private def box17479_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram30_left.bind (run row17479Orientation.signs 32 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210b9a7b2a7a29797a5a395a095ba85b685a0759265a8b4b3a4b064b0544253a543a24390437592b942ba32a8328432b681b271865142519231b5218421b32143214021956094609160975064502130532071203210b2a7a29797a5a395a09570959265a8b44253a543a24361526052843242514051923143219560975021505310))).map Grid.toRows)
private def box17479_13_gram31_run0 : Option (Grid 12) := box17479_13_gram31_run0Rows.map Grid.ofRows
private theorem box17479_13_gram31_run0_eq : (box17479_13_gram30_left.bind (run row17479Orientation.signs 32 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210b9a7b2a7a29797a5a395a095ba85b685a0759265a8b4b3a4b064b0544253a543a24390437592b942ba32a8328432b681b271865142519231b5218421b32143214021956094609160975064502130532071203210b2a7a29797a5a395a09570959265a8b44253a543a24361526052843242514051923143219560975021505310)) = box17479_13_gram31_run0 := by decide +kernel

private def box17479_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram31_run0.bind (run row17479Orientation.signs 32 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210b9a7b2a7a29797a5a395a095ba85b685a0759265a8b4b3a4b064b0544253a543a24390437592b942ba32a8328432b681b271865142519231b5218421b3214321))).map Grid.toRows)
private def box17479_13_gram31_run32 : Option (Grid 12) := box17479_13_gram31_run32Rows.map Grid.ofRows
private theorem box17479_13_gram31_run32_eq : (box17479_13_gram31_run0.bind (run row17479Orientation.signs 32 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210b9a7b2a7a29797a5a395a095ba85b685a0759265a8b4b3a4b064b0544253a543a24390437592b942ba32a8328432b681b271865142519231b5218421b3214321)) = box17479_13_gram31_run32 := by decide +kernel

private def box17479_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram31_run32.bind (run row17479Orientation.signs 18 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210))).map Grid.toRows)
private def box17479_13_gram31_run64 : Option (Grid 12) := box17479_13_gram31_run64Rows.map Grid.ofRows
private theorem box17479_13_gram31_run64_eq : (box17479_13_gram31_run32.bind (run row17479Orientation.signs 18 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210)) = box17479_13_gram31_run64 := by decide +kernel

private theorem box17479_13_gram31_run : box17479_13_gram30_left.bind (run row17479Orientation.signs 82 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210b9a7b2a7a29797a5a395a095ba85b685a0759265a8b4b3a4b064b0544253a543a24390437592b942ba32a8328432b681b271865142519231b5218421b32143214021956094609160975064502130532071203210b2a7a29797a5a395a09570959265a8b44253a543a24361526052843242514051923143219560975021505310) = box17479_13_gram31_run64 :=
  run_from_eq row17479Orientation.signs 32 50 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210b9a7b2a7a29797a5a395a095ba85b685a0759265a8b4b3a4b064b0544253a543a24390437592b942ba32a8328432b681b271865142519231b5218421b32143214021956094609160975064502130532071203210b2a7a29797a5a395a09570959265a8b44253a543a24361526052843242514051923143219560975021505310 box17479_13_gram31_run0_eq (run_from_eq row17479Orientation.signs 32 18 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210b9a7b2a7a29797a5a395a095ba85b685a0759265a8b4b3a4b064b0544253a543a24390437592b942ba32a8328432b681b271865142519231b5218421b3214321 box17479_13_gram31_run32_eq (box17479_13_gram31_run64_eq))

def box17479_13_gram31 : Tree 12 := .close 82 0x32b8b2a7b3a4ba64ba43a243b382ba32b6814251b3214321b690a6906450213051203210b9a7b2a7a29797a5a395a095ba85b685a0759265a8b4b3a4b064b0544253a543a24390437592b942ba32a8328432b681b271865142519231b5218421b32143214021956094609160975064502130532071203210b2a7a29797a5a395a09570959265a8b44253a543a24361526052843242514051923143219560975021505310
private theorem box17479_13_gram31_checked : box17479_13_gram31.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box17479_13_gram31_run (by decide +kernel)

private def box17479_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram30_right.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b960956097509250213063103210b9a797a5a395b985926561939083a543759263528132b68142514321a6909860956097509250213063103210b28797a5a395a095b685a07592658265806561939053a5436352983286514251923143219560645091506150213063103210a39570959265a0539053a543615260524251b051405143219560615021505310))).map Grid.toRows)
private def box17479_13_gram32_run0 : Option (Grid 12) := box17479_13_gram32_run0Rows.map Grid.ofRows
private theorem box17479_13_gram32_run0_eq : (box17479_13_gram30_right.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b960956097509250213063103210b9a797a5a395b985926561939083a543759263528132b68142514321a6909860956097509250213063103210b28797a5a395a095b685a07592658265806561939053a5436352983286514251923143219560645091506150213063103210a39570959265a0539053a543615260524251b051405143219560615021505310)) = box17479_13_gram32_run0 := by decide +kernel

private def box17479_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram32_run0.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b960956097509250213063103210b9a797a5a395b985926561939083a543759263528132b68142514321a6909860956097509250213063103210b28797a5a395a095b685a075926582658065))).map Grid.toRows)
private def box17479_13_gram32_run32 : Option (Grid 12) := box17479_13_gram32_run32Rows.map Grid.ofRows
private theorem box17479_13_gram32_run32_eq : (box17479_13_gram32_run0.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b960956097509250213063103210b9a797a5a395b985926561939083a543759263528132b68142514321a6909860956097509250213063103210b28797a5a395a095b685a075926582658065)) = box17479_13_gram32_run32 := by decide +kernel

private def box17479_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram32_run32.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b96095609750925021306310))).map Grid.toRows)
private def box17479_13_gram32_run64 : Option (Grid 12) := box17479_13_gram32_run64Rows.map Grid.ofRows
private theorem box17479_13_gram32_run64_eq : (box17479_13_gram32_run32.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b96095609750925021306310)) = box17479_13_gram32_run64 := by decide +kernel

private def box17479_13_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram32_run64.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193))).map Grid.toRows)
private def box17479_13_gram32_run96 : Option (Grid 12) := box17479_13_gram32_run96Rows.map Grid.ofRows
private theorem box17479_13_gram32_run96_eq : (box17479_13_gram32_run64.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193)) = box17479_13_gram32_run96 := by decide +kernel

private def box17479_13_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram32_run96.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592))).map Grid.toRows)
private def box17479_13_gram32_run128 : Option (Grid 12) := box17479_13_gram32_run128Rows.map Grid.ofRows
private theorem box17479_13_gram32_run128_eq : (box17479_13_gram32_run96.bind (run row17479Orientation.signs 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592)) = box17479_13_gram32_run128 := by decide +kernel

private theorem box17479_13_gram32_run : box17479_13_gram30_right.bind (run row17479Orientation.signs 160 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b960956097509250213063103210b9a797a5a395b985926561939083a543759263528132b68142514321a6909860956097509250213063103210b28797a5a395a095b685a07592658265806561939053a5436352983286514251923143219560645091506150213063103210a39570959265a0539053a543615260524251b051405143219560615021505310) = box17479_13_gram32_run128 :=
  run_from_eq row17479Orientation.signs 32 128 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b960956097509250213063103210b9a797a5a395b985926561939083a543759263528132b68142514321a6909860956097509250213063103210b28797a5a395a095b685a07592658265806561939053a5436352983286514251923143219560645091506150213063103210a39570959265a0539053a543615260524251b051405143219560615021505310 box17479_13_gram32_run0_eq (run_from_eq row17479Orientation.signs 32 96 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b960956097509250213063103210b9a797a5a395b985926561939083a543759263528132b68142514321a6909860956097509250213063103210b28797a5a395a095b685a075926582658065 box17479_13_gram32_run32_eq (run_from_eq row17479Orientation.signs 32 64 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b96095609750925021306310 box17479_13_gram32_run64_eq (run_from_eq row17479Orientation.signs 32 32 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193 box17479_13_gram32_run96_eq (box17479_13_gram32_run128_eq))))

private def box17479_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram32_run128 0 0 1 5 (132261416207158) false).map Grid.toRows)
private def box17479_13_gram32_left : Option (Grid 12) := box17479_13_gram32_leftRows.map Grid.ofRows
private theorem box17479_13_gram32_left_eq : splitChild? row17479Orientation.signs box17479_13_gram32_run128 0 0 1 5 (132261416207158) false = box17479_13_gram32_left := by decide +kernel

private def box17479_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram32_run128 0 0 1 5 (132261416207158) true).map Grid.toRows)
private def box17479_13_gram32_right : Option (Grid 12) := box17479_13_gram32_rightRows.map Grid.ofRows
private theorem box17479_13_gram32_right_eq : splitChild? row17479Orientation.signs box17479_13_gram32_run128 0 0 1 5 (132261416207158) true = box17479_13_gram32_right := by decide +kernel

private def box17479_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram32_left.bind (run row17479Orientation.signs 32 0x50a770a6a09676a5a685a075a865a8b4a5b4b54384b276a27592b382a832b5328432425192314321a6909750765032402130a0b7b2a7a29797a570959265a8b4b064ba43a543a2437592b3824321b690ba609560645092503240a0b7b9a7b2a797a5a395a0957095a6b4b06442539053a543a2437592ba32b681865142514051b690a69061505310))).map Grid.toRows)
private def box17479_13_gram33_run0 : Option (Grid 12) := box17479_13_gram33_run0Rows.map Grid.ofRows
private theorem box17479_13_gram33_run0_eq : (box17479_13_gram32_left.bind (run row17479Orientation.signs 32 0x50a770a6a09676a5a685a075a865a8b4a5b4b54384b276a27592b382a832b5328432425192314321a6909750765032402130a0b7b2a7a29797a570959265a8b4b064ba43a543a2437592b3824321b690ba609560645092503240a0b7b9a7b2a797a5a395a0957095a6b4b06442539053a543a2437592ba32b681865142514051b690a69061505310)) = box17479_13_gram33_run0 := by decide +kernel

private def box17479_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram33_run0.bind (run row17479Orientation.signs 32 0x50a770a6a09676a5a685a075a865a8b4a5b4b54384b276a27592b382a832b5328432425192314321a6909750765032402130a0b7b2a7a29797a570959265a8b4b064ba43a543a243))).map Grid.toRows)
private def box17479_13_gram33_run32 : Option (Grid 12) := box17479_13_gram33_run32Rows.map Grid.ofRows
private theorem box17479_13_gram33_run32_eq : (box17479_13_gram33_run0.bind (run row17479Orientation.signs 32 0x50a770a6a09676a5a685a075a865a8b4a5b4b54384b276a27592b382a832b5328432425192314321a6909750765032402130a0b7b2a7a29797a570959265a8b4b064ba43a543a243)) = box17479_13_gram33_run32 := by decide +kernel

private def box17479_13_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram33_run32.bind (run row17479Orientation.signs 4 0x50a770a6a09676a5))).map Grid.toRows)
private def box17479_13_gram33_run64 : Option (Grid 12) := box17479_13_gram33_run64Rows.map Grid.ofRows
private theorem box17479_13_gram33_run64_eq : (box17479_13_gram33_run32.bind (run row17479Orientation.signs 4 0x50a770a6a09676a5)) = box17479_13_gram33_run64 := by decide +kernel

private theorem box17479_13_gram33_run : box17479_13_gram32_left.bind (run row17479Orientation.signs 68 0x50a770a6a09676a5a685a075a865a8b4a5b4b54384b276a27592b382a832b5328432425192314321a6909750765032402130a0b7b2a7a29797a570959265a8b4b064ba43a543a2437592b3824321b690ba609560645092503240a0b7b9a7b2a797a5a395a0957095a6b4b06442539053a543a2437592ba32b681865142514051b690a69061505310) = box17479_13_gram33_run64 :=
  run_from_eq row17479Orientation.signs 32 36 0x50a770a6a09676a5a685a075a865a8b4a5b4b54384b276a27592b382a832b5328432425192314321a6909750765032402130a0b7b2a7a29797a570959265a8b4b064ba43a543a2437592b3824321b690ba609560645092503240a0b7b9a7b2a797a5a395a0957095a6b4b06442539053a543a2437592ba32b681865142514051b690a69061505310 box17479_13_gram33_run0_eq (run_from_eq row17479Orientation.signs 32 4 0x50a770a6a09676a5a685a075a865a8b4a5b4b54384b276a27592b382a832b5328432425192314321a6909750765032402130a0b7b2a7a29797a570959265a8b4b064ba43a543a243 box17479_13_gram33_run32_eq (box17479_13_gram33_run64_eq))

def box17479_13_gram33 : Tree 12 := .close 68 0x50a770a6a09676a5a685a075a865a8b4a5b4b54384b276a27592b382a832b5328432425192314321a6909750765032402130a0b7b2a7a29797a570959265a8b4b064ba43a543a2437592b3824321b690ba609560645092503240a0b7b9a7b2a797a5a395a0957095a6b4b06442539053a543a2437592ba32b681865142514051b690a69061505310
private theorem box17479_13_gram33_checked : box17479_13_gram33.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box17479_13_gram33_run (by decide +kernel)

private def box17479_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram32_right.bind (run row17479Orientation.signs 29 0x73b2b382738287b1b281213071203210b2a7ba9797a573a5a3952185b154b9839853a543a243b3828152b58182514251b5214321735021505310))).map Grid.toRows)
private def box17479_13_gram34_run0 : Option (Grid 12) := box17479_13_gram34_run0Rows.map Grid.ofRows
private theorem box17479_13_gram34_run0_eq : (box17479_13_gram32_right.bind (run row17479Orientation.signs 29 0x73b2b382738287b1b281213071203210b2a7ba9797a573a5a3952185b154b9839853a543a243b3828152b58182514251b5214321735021505310)) = box17479_13_gram34_run0 := by decide +kernel

private theorem box17479_13_gram34_run : box17479_13_gram32_right.bind (run row17479Orientation.signs 29 0x73b2b382738287b1b281213071203210b2a7ba9797a573a5a3952185b154b9839853a543a243b3828152b58182514251b5214321735021505310) = box17479_13_gram34_run0 :=
  box17479_13_gram34_run0_eq

def box17479_13_gram34 : Tree 12 := .close 29 0x73b2b382738287b1b281213071203210b2a7ba9797a573a5a3952185b154b9839853a543a243b3828152b58182514251b5214321735021505310
private theorem box17479_13_gram34_checked : box17479_13_gram34.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box17479_13_gram34_run (by decide +kernel)

def box17479_13_gram32 : Tree 12 := .split 160 0xb9a7b2a7a29797a5a075b0647592b382ba32b690b9a7b2a7a29797a57095b06461937592b382ba32b6906310b2a7a29797a5a395b3a4b0646193a543a2437592b382ba3281324321b690213063103210b9a7b2a7a29797a5a395ba32a543a2437592b382635221303210b297a29797a5a395a543759297a5a395b3a4b0646193a5437592635242514321b690ba60b96097509250213063103210b9a797a5a3959265b0646193a5437592b68142514321b690ba60b960956097509250213063103210b9a797a5a395b985926561939083a543759263528132b68142514321a6909860956097509250213063103210b28797a5a395a095b685a07592658265806561939053a5436352983286514251923143219560645091506150213063103210a39570959265a0539053a543615260524251b051405143219560615021505310 1 5 (132261416207158) box17479_13_gram33 box17479_13_gram34
private theorem box17479_13_gram32_checked : box17479_13_gram32.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box17479_13_gram32_run box17479_13_gram32_left_eq box17479_13_gram32_right_eq box17479_13_gram33_checked box17479_13_gram34_checked

def box17479_13_gram30 : Tree 12 := .split 2 0xb0544251 0 5 (105506665207445) box17479_13_gram31 box17479_13_gram32
private theorem box17479_13_gram30_checked : box17479_13_gram30.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box17479_13_gram30_run box17479_13_gram30_left_eq box17479_13_gram30_right_eq box17479_13_gram31_checked box17479_13_gram32_checked

private def box17479_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram29_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_13_gram35_run0 : Option (Grid 12) := box17479_13_gram35_run0Rows.map Grid.ofRows
private theorem box17479_13_gram35_run0_eq : (box17479_13_gram29_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_13_gram35_run0 := by decide +kernel

private theorem box17479_13_gram35_run : box17479_13_gram29_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_13_gram35_run0 :=
  box17479_13_gram35_run0_eq

def box17479_13_gram35 : Tree 12 := .close 1 0x2185
private theorem box17479_13_gram35_checked : box17479_13_gram35.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box17479_13_gram35_run (by decide +kernel)

def box17479_13_gram29 : Tree 12 := .split 9 0x2130321097a5a39570959560605221505310 1 5 (144200958425496) box17479_13_gram30 box17479_13_gram35
private theorem box17479_13_gram29_checked : box17479_13_gram29.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box17479_13_gram29_run box17479_13_gram29_left_eq box17479_13_gram29_right_eq box17479_13_gram30_checked box17479_13_gram35_checked

def box17479_13_gram27 : Tree 12 := .split 11 0x95629231924391434321946060524251405150215120 0 5 (89872165235799) box17479_13_gram28 box17479_13_gram29
private theorem box17479_13_gram27_checked : box17479_13_gram27.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box17479_13_gram27_run box17479_13_gram27_left_eq box17479_13_gram27_right_eq box17479_13_gram28_checked box17479_13_gram29_checked

private def box17479_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram26_right.bind (run row17479Orientation.signs 2 0x40314321))).map Grid.toRows)
private def box17479_13_gram36_run0 : Option (Grid 12) := box17479_13_gram36_run0Rows.map Grid.ofRows
private theorem box17479_13_gram36_run0_eq : (box17479_13_gram26_right.bind (run row17479Orientation.signs 2 0x40314321)) = box17479_13_gram36_run0 := by decide +kernel

private theorem box17479_13_gram36_run : box17479_13_gram26_right.bind (run row17479Orientation.signs 2 0x40314321) = box17479_13_gram36_run0 :=
  box17479_13_gram36_run0_eq

private def box17479_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram36_run0 0 0 0 5 (153353635974769) false).map Grid.toRows)
private def box17479_13_gram36_left : Option (Grid 12) := box17479_13_gram36_leftRows.map Grid.ofRows
private theorem box17479_13_gram36_left_eq : splitChild? row17479Orientation.signs box17479_13_gram36_run0 0 0 0 5 (153353635974769) false = box17479_13_gram36_left := by decide +kernel

private def box17479_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram36_run0 0 0 0 5 (153353635974769) true).map Grid.toRows)
private def box17479_13_gram36_right : Option (Grid 12) := box17479_13_gram36_rightRows.map Grid.ofRows
private theorem box17479_13_gram36_right_eq : splitChild? row17479Orientation.signs box17479_13_gram36_run0 0 0 0 5 (153353635974769) true = box17479_13_gram36_right := by decide +kernel

private def box17479_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram36_left.bind (run row17479Orientation.signs 6 0x914394609543605294605310))).map Grid.toRows)
private def box17479_13_gram37_run0 : Option (Grid 12) := box17479_13_gram37_run0Rows.map Grid.ofRows
private theorem box17479_13_gram37_run0_eq : (box17479_13_gram36_left.bind (run row17479Orientation.signs 6 0x914394609543605294605310)) = box17479_13_gram37_run0 := by decide +kernel

private theorem box17479_13_gram37_run : box17479_13_gram36_left.bind (run row17479Orientation.signs 6 0x914394609543605294605310) = box17479_13_gram37_run0 :=
  box17479_13_gram37_run0_eq

private def box17479_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram37_run0 0 0 1 5 (148577936964029) false).map Grid.toRows)
private def box17479_13_gram37_left : Option (Grid 12) := box17479_13_gram37_leftRows.map Grid.ofRows
private theorem box17479_13_gram37_left_eq : splitChild? row17479Orientation.signs box17479_13_gram37_run0 0 0 1 5 (148577936964029) false = box17479_13_gram37_left := by decide +kernel

private def box17479_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram37_run0 0 0 1 5 (148577936964029) true).map Grid.toRows)
private def box17479_13_gram37_right : Option (Grid 12) := box17479_13_gram37_rightRows.map Grid.ofRows
private theorem box17479_13_gram37_right_eq : splitChild? row17479Orientation.signs box17479_13_gram37_run0 0 0 1 5 (148577936964029) true = box17479_13_gram37_right := by decide +kernel

private def box17479_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram37_left.bind (run row17479Orientation.signs 2 0x91606152))).map Grid.toRows)
private def box17479_13_gram38_run0 : Option (Grid 12) := box17479_13_gram38_run0Rows.map Grid.ofRows
private theorem box17479_13_gram38_run0_eq : (box17479_13_gram37_left.bind (run row17479Orientation.signs 2 0x91606152)) = box17479_13_gram38_run0 := by decide +kernel

private theorem box17479_13_gram38_run : box17479_13_gram37_left.bind (run row17479Orientation.signs 2 0x91606152) = box17479_13_gram38_run0 :=
  box17479_13_gram38_run0_eq

private def box17479_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram38_run0 0 0 0 5 (137247400576930) false).map Grid.toRows)
private def box17479_13_gram38_left : Option (Grid 12) := box17479_13_gram38_leftRows.map Grid.ofRows
private theorem box17479_13_gram38_left_eq : splitChild? row17479Orientation.signs box17479_13_gram38_run0 0 0 0 5 (137247400576930) false = box17479_13_gram38_left := by decide +kernel

private def box17479_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram38_run0 0 0 0 5 (137247400576930) true).map Grid.toRows)
private def box17479_13_gram38_right : Option (Grid 12) := box17479_13_gram38_rightRows.map Grid.ofRows
private theorem box17479_13_gram38_right_eq : splitChild? row17479Orientation.signs box17479_13_gram38_run0 0 0 0 5 (137247400576930) true = box17479_13_gram38_right := by decide +kernel

private def box17479_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram38_left.bind (run row17479Orientation.signs 32 0xa69097a57095a0756193b0837592b681631097a57095b3a46193a3956395a095b685a0759265a5437592b081432186909560975092508130631097a5a395709592656193809390834253a543432198609560631097a5a395639561939853425390538651432195604250615080656352605221505310))).map Grid.toRows)
private def box17479_13_gram39_run0 : Option (Grid 12) := box17479_13_gram39_run0Rows.map Grid.ofRows
private theorem box17479_13_gram39_run0_eq : (box17479_13_gram38_left.bind (run row17479Orientation.signs 32 0xa69097a57095a0756193b0837592b681631097a57095b3a46193a3956395a095b685a0759265a5437592b081432186909560975092508130631097a5a395709592656193809390834253a543432198609560631097a5a395639561939853425390538651432195604250615080656352605221505310)) = box17479_13_gram39_run0 := by decide +kernel

private def box17479_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram39_run0.bind (run row17479Orientation.signs 27 0xa69097a57095a0756193b0837592b681631097a57095b3a46193a3956395a095b685a0759265a5437592b08143218690956097509250))).map Grid.toRows)
private def box17479_13_gram39_run32 : Option (Grid 12) := box17479_13_gram39_run32Rows.map Grid.ofRows
private theorem box17479_13_gram39_run32_eq : (box17479_13_gram39_run0.bind (run row17479Orientation.signs 27 0xa69097a57095a0756193b0837592b681631097a57095b3a46193a3956395a095b685a0759265a5437592b08143218690956097509250)) = box17479_13_gram39_run32 := by decide +kernel

private theorem box17479_13_gram39_run : box17479_13_gram38_left.bind (run row17479Orientation.signs 59 0xa69097a57095a0756193b0837592b681631097a57095b3a46193a3956395a095b685a0759265a5437592b081432186909560975092508130631097a5a395709592656193809390834253a543432198609560631097a5a395639561939853425390538651432195604250615080656352605221505310) = box17479_13_gram39_run32 :=
  run_from_eq row17479Orientation.signs 32 27 0xa69097a57095a0756193b0837592b681631097a57095b3a46193a3956395a095b685a0759265a5437592b081432186909560975092508130631097a5a395709592656193809390834253a543432198609560631097a5a395639561939853425390538651432195604250615080656352605221505310 box17479_13_gram39_run0_eq (box17479_13_gram39_run32_eq)

private def box17479_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram39_run32 0 0 1 5 (134449905476424) false).map Grid.toRows)
private def box17479_13_gram39_left : Option (Grid 12) := box17479_13_gram39_leftRows.map Grid.ofRows
private theorem box17479_13_gram39_left_eq : splitChild? row17479Orientation.signs box17479_13_gram39_run32 0 0 1 5 (134449905476424) false = box17479_13_gram39_left := by decide +kernel

private def box17479_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram39_run32 0 0 1 5 (134449905476424) true).map Grid.toRows)
private def box17479_13_gram39_right : Option (Grid 12) := box17479_13_gram39_rightRows.map Grid.ofRows
private theorem box17479_13_gram39_right_eq : splitChild? row17479Orientation.signs box17479_13_gram39_run32 0 0 1 5 (134449905476424) true = box17479_13_gram39_right := by decide +kernel

private def box17479_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram39_left.bind (run row17479Orientation.signs 32 0x312032b8b2a7a287a895a8b4b3a4ba43a24384b28792b38287b14321ba6071203210b2a7a395a095a075b3a4b064a543a2437592b6814251b051405184214321ba6061502150))).map Grid.toRows)
private def box17479_13_gram40_run0 : Option (Grid 12) := box17479_13_gram40_run0Rows.map Grid.ofRows
private theorem box17479_13_gram40_run0_eq : (box17479_13_gram39_left.bind (run row17479Orientation.signs 32 0x312032b8b2a7a287a895a8b4b3a4ba43a24384b28792b38287b14321ba6071203210b2a7a395a095a075b3a4b064a543a2437592b6814251b051405184214321ba6061502150)) = box17479_13_gram40_run0 := by decide +kernel

private def box17479_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram40_run0.bind (run row17479Orientation.signs 3 0x312032b8b2a7))).map Grid.toRows)
private def box17479_13_gram40_run32 : Option (Grid 12) := box17479_13_gram40_run32Rows.map Grid.ofRows
private theorem box17479_13_gram40_run32_eq : (box17479_13_gram40_run0.bind (run row17479Orientation.signs 3 0x312032b8b2a7)) = box17479_13_gram40_run32 := by decide +kernel

private theorem box17479_13_gram40_run : box17479_13_gram39_left.bind (run row17479Orientation.signs 35 0x312032b8b2a7a287a895a8b4b3a4ba43a24384b28792b38287b14321ba6071203210b2a7a395a095a075b3a4b064a543a2437592b6814251b051405184214321ba6061502150) = box17479_13_gram40_run32 :=
  run_from_eq row17479Orientation.signs 32 3 0x312032b8b2a7a287a895a8b4b3a4ba43a24384b28792b38287b14321ba6071203210b2a7a395a095a075b3a4b064a543a2437592b6814251b051405184214321ba6061502150 box17479_13_gram40_run0_eq (box17479_13_gram40_run32_eq)

def box17479_13_gram40 : Tree 12 := .close 35 0x312032b8b2a7a287a895a8b4b3a4ba43a24384b28792b38287b14321ba6071203210b2a7a395a095a075b3a4b064a543a2437592b6814251b051405184214321ba6061502150
private theorem box17479_13_gram40_checked : box17479_13_gram40.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box17479_13_gram40_run (by decide +kernel)

private def box17479_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram39_right.bind (run row17479Orientation.signs 6 0x815282512130512032102185))).map Grid.toRows)
private def box17479_13_gram41_run0 : Option (Grid 12) := box17479_13_gram41_run0Rows.map Grid.ofRows
private theorem box17479_13_gram41_run0_eq : (box17479_13_gram39_right.bind (run row17479Orientation.signs 6 0x815282512130512032102185)) = box17479_13_gram41_run0 := by decide +kernel

private theorem box17479_13_gram41_run : box17479_13_gram39_right.bind (run row17479Orientation.signs 6 0x815282512130512032102185) = box17479_13_gram41_run0 :=
  box17479_13_gram41_run0_eq

def box17479_13_gram41 : Tree 12 := .close 6 0x815282512130512032102185
private theorem box17479_13_gram41_checked : box17479_13_gram41.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box17479_13_gram41_run (by decide +kernel)

def box17479_13_gram39 : Tree 12 := .split 59 0xa69097a57095a0756193b0837592b681631097a57095b3a46193a3956395a095b685a0759265a5437592b081432186909560975092508130631097a5a395709592656193809390834253a543432198609560631097a5a395639561939853425390538651432195604250615080656352605221505310 1 5 (134449905476424) box17479_13_gram40 box17479_13_gram41
private theorem box17479_13_gram39_checked : box17479_13_gram39.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box17479_13_gram39_run box17479_13_gram39_left_eq box17479_13_gram39_right_eq box17479_13_gram40_checked box17479_13_gram41_checked

private def box17479_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram38_right.bind (run row17479Orientation.signs 4 0x5296923121509530))).map Grid.toRows)
private def box17479_13_gram42_run0 : Option (Grid 12) := box17479_13_gram42_run0Rows.map Grid.ofRows
private theorem box17479_13_gram42_run0_eq : (box17479_13_gram38_right.bind (run row17479Orientation.signs 4 0x5296923121509530)) = box17479_13_gram42_run0 := by decide +kernel

private theorem box17479_13_gram42_run : box17479_13_gram38_right.bind (run row17479Orientation.signs 4 0x5296923121509530) = box17479_13_gram42_run0 :=
  box17479_13_gram42_run0_eq

def box17479_13_gram42 : Tree 12 := .close 4 0x5296923121509530
private theorem box17479_13_gram42_checked : box17479_13_gram42.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box17479_13_gram42_run (by decide +kernel)

def box17479_13_gram38 : Tree 12 := .split 2 0x91606152 0 5 (137247400576930) box17479_13_gram39 box17479_13_gram42
private theorem box17479_13_gram38_checked : box17479_13_gram38.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box17479_13_gram38_run box17479_13_gram38_left_eq box17479_13_gram38_right_eq box17479_13_gram39_checked box17479_13_gram42_checked

private def box17479_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram37_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_13_gram43_run0 : Option (Grid 12) := box17479_13_gram43_run0Rows.map Grid.ofRows
private theorem box17479_13_gram43_run0_eq : (box17479_13_gram37_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_13_gram43_run0 := by decide +kernel

private theorem box17479_13_gram43_run : box17479_13_gram37_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_13_gram43_run0 :=
  box17479_13_gram43_run0_eq

def box17479_13_gram43 : Tree 12 := .close 1 0x2185
private theorem box17479_13_gram43_checked : box17479_13_gram43.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box17479_13_gram43_run (by decide +kernel)

def box17479_13_gram37 : Tree 12 := .split 6 0x914394609543605294605310 1 5 (148577936964029) box17479_13_gram38 box17479_13_gram43
private theorem box17479_13_gram37_checked : box17479_13_gram37.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box17479_13_gram37_run box17479_13_gram37_left_eq box17479_13_gram37_right_eq box17479_13_gram38_checked box17479_13_gram43_checked

private def box17479_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram36_right.bind (run row17479Orientation.signs 3 0x503151305120))).map Grid.toRows)
private def box17479_13_gram44_run0 : Option (Grid 12) := box17479_13_gram44_run0Rows.map Grid.ofRows
private theorem box17479_13_gram44_run0_eq : (box17479_13_gram36_right.bind (run row17479Orientation.signs 3 0x503151305120)) = box17479_13_gram44_run0 := by decide +kernel

private theorem box17479_13_gram44_run : box17479_13_gram36_right.bind (run row17479Orientation.signs 3 0x503151305120) = box17479_13_gram44_run0 :=
  box17479_13_gram44_run0_eq

def box17479_13_gram44 : Tree 12 := .close 3 0x503151305120
private theorem box17479_13_gram44_checked : box17479_13_gram44.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box17479_13_gram44_run (by decide +kernel)

def box17479_13_gram36 : Tree 12 := .split 2 0x40314321 0 5 (153353635974769) box17479_13_gram37 box17479_13_gram44
private theorem box17479_13_gram36_checked : box17479_13_gram36.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box17479_13_gram36_run box17479_13_gram36_left_eq box17479_13_gram36_right_eq box17479_13_gram37_checked box17479_13_gram44_checked

def box17479_13_gram26 : Tree 12 := .split 14 0x5032425121303210518221303210b1545182213032102185ba75b581 0 5 (121141165179092) box17479_13_gram27 box17479_13_gram36
theorem box17479_13_gram26_checked : box17479_13_gram26.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_13_gram26_run box17479_13_gram26_left_eq box17479_13_gram26_right_eq box17479_13_gram27_checked box17479_13_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
