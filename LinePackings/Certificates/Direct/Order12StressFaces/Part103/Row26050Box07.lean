module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box26050_7_start : Option (Grid 12) := box26050_7_startRows.map Grid.ofRows
private theorem box26050_7_start_eq : (some (angleStart row26050Pattern row26050Cuts (206373934487043, 206743370393976))) = box26050_7_start := by decide +kernel

private def box26050_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_start.bind (run row26050Orientation.signs 5 0x95a354a38493a8534390))).map Grid.toRows)
private def box26050_7_gram0_run0 : Option (Grid 12) := box26050_7_gram0_run0Rows.map Grid.ofRows
private theorem box26050_7_gram0_run0_eq : (box26050_7_start.bind (run row26050Orientation.signs 5 0x95a354a38493a8534390)) = box26050_7_gram0_run0 := by decide +kernel

private theorem box26050_7_gram0_run : box26050_7_start.bind (run row26050Orientation.signs 5 0x95a354a38493a8534390) = box26050_7_gram0_run0 :=
  box26050_7_gram0_run0_eq

private def box26050_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram0_run0 0 0 3 6 (-113944985933378) false).map Grid.toRows)
private def box26050_7_gram0_left : Option (Grid 12) := box26050_7_gram0_leftRows.map Grid.ofRows
private theorem box26050_7_gram0_left_eq : splitChild? row26050Orientation.signs box26050_7_gram0_run0 0 0 3 6 (-113944985933378) false = box26050_7_gram0_left := by decide +kernel

private def box26050_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram0_run0 0 0 3 6 (-113944985933378) true).map Grid.toRows)
private def box26050_7_gram0_right : Option (Grid 12) := box26050_7_gram0_rightRows.map Grid.ofRows
private theorem box26050_7_gram0_right_eq : splitChild? row26050Orientation.signs box26050_7_gram0_run0 0 0 3 6 (-113944985933378) true = box26050_7_gram0_right := by decide +kernel

private def box26050_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram0_left.bind (run row26050Orientation.signs 9 0x918681936193986363716197619376836173))).map Grid.toRows)
private def box26050_7_gram1_run0 : Option (Grid 12) := box26050_7_gram1_run0Rows.map Grid.ofRows
private theorem box26050_7_gram1_run0_eq : (box26050_7_gram0_left.bind (run row26050Orientation.signs 9 0x918681936193986363716197619376836173)) = box26050_7_gram1_run0 := by decide +kernel

private theorem box26050_7_gram1_run : box26050_7_gram0_left.bind (run row26050Orientation.signs 9 0x918681936193986363716197619376836173) = box26050_7_gram1_run0 :=
  box26050_7_gram1_run0_eq

def box26050_7_gram1 : Tree 12 := .close 9 0x918681936193986363716197619376836173
private theorem box26050_7_gram1_checked : box26050_7_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_7_gram1_run (by decide +kernel)

private def box26050_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram0_right.bind (run row26050Orientation.signs 28 0xa8b7b372ba323210a27395418721213032108073b47132718721213032108271327121303210a9743271743021303210b9a7327121303210))).map Grid.toRows)
private def box26050_7_gram2_run0 : Option (Grid 12) := box26050_7_gram2_run0Rows.map Grid.ofRows
private theorem box26050_7_gram2_run0_eq : (box26050_7_gram0_right.bind (run row26050Orientation.signs 28 0xa8b7b372ba323210a27395418721213032108073b47132718721213032108271327121303210a9743271743021303210b9a7327121303210)) = box26050_7_gram2_run0 := by decide +kernel

private theorem box26050_7_gram2_run : box26050_7_gram0_right.bind (run row26050Orientation.signs 28 0xa8b7b372ba323210a27395418721213032108073b47132718721213032108271327121303210a9743271743021303210b9a7327121303210) = box26050_7_gram2_run0 :=
  box26050_7_gram2_run0_eq

private def box26050_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram2_run0 0 0 0 6 (76637419365525) false).map Grid.toRows)
private def box26050_7_gram2_left : Option (Grid 12) := box26050_7_gram2_leftRows.map Grid.ofRows
private theorem box26050_7_gram2_left_eq : splitChild? row26050Orientation.signs box26050_7_gram2_run0 0 0 0 6 (76637419365525) false = box26050_7_gram2_left := by decide +kernel

private def box26050_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram2_run0 0 0 0 6 (76637419365525) true).map Grid.toRows)
private def box26050_7_gram2_right : Option (Grid 12) := box26050_7_gram2_rightRows.map Grid.ofRows
private theorem box26050_7_gram2_right_eq : splitChild? row26050Orientation.signs box26050_7_gram2_run0 0 0 0 6 (76637419365525) true = box26050_7_gram2_right := by decide +kernel

private def box26050_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram2_left.bind (run row26050Orientation.signs 4 0x9762928176909860))).map Grid.toRows)
private def box26050_7_gram3_run0 : Option (Grid 12) := box26050_7_gram3_run0Rows.map Grid.ofRows
private theorem box26050_7_gram3_run0_eq : (box26050_7_gram2_left.bind (run row26050Orientation.signs 4 0x9762928176909860)) = box26050_7_gram3_run0 := by decide +kernel

private theorem box26050_7_gram3_run : box26050_7_gram2_left.bind (run row26050Orientation.signs 4 0x9762928176909860) = box26050_7_gram3_run0 :=
  box26050_7_gram3_run0_eq

def box26050_7_gram3 : Tree 12 := .close 4 0x9762928176909860
private theorem box26050_7_gram3_checked : box26050_7_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_7_gram3_run (by decide +kernel)

private theorem box26050_7_gram4_run : box26050_7_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_7_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_7_gram2_right

private def box26050_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram2_right 0 0 3 6 (-67545793703079) false).map Grid.toRows)
private def box26050_7_gram4_left : Option (Grid 12) := box26050_7_gram4_leftRows.map Grid.ofRows
private theorem box26050_7_gram4_left_eq : splitChild? row26050Orientation.signs box26050_7_gram2_right 0 0 3 6 (-67545793703079) false = box26050_7_gram4_left := by decide +kernel

private def box26050_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram2_right 0 0 3 6 (-67545793703079) true).map Grid.toRows)
private def box26050_7_gram4_right : Option (Grid 12) := box26050_7_gram4_rightRows.map Grid.ofRows
private theorem box26050_7_gram4_right_eq : splitChild? row26050Orientation.signs box26050_7_gram2_right 0 0 3 6 (-67545793703079) true = box26050_7_gram4_right := by decide +kernel

private def box26050_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram4_left.bind (run row26050Orientation.signs 1 0x6173))).map Grid.toRows)
private def box26050_7_gram5_run0 : Option (Grid 12) := box26050_7_gram5_run0Rows.map Grid.ofRows
private theorem box26050_7_gram5_run0_eq : (box26050_7_gram4_left.bind (run row26050Orientation.signs 1 0x6173)) = box26050_7_gram5_run0 := by decide +kernel

private theorem box26050_7_gram5_run : box26050_7_gram4_left.bind (run row26050Orientation.signs 1 0x6173) = box26050_7_gram5_run0 :=
  box26050_7_gram5_run0_eq

private def box26050_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram5_run0 0 0 0 6 (104003688393412) false).map Grid.toRows)
private def box26050_7_gram5_left : Option (Grid 12) := box26050_7_gram5_leftRows.map Grid.ofRows
private theorem box26050_7_gram5_left_eq : splitChild? row26050Orientation.signs box26050_7_gram5_run0 0 0 0 6 (104003688393412) false = box26050_7_gram5_left := by decide +kernel

private def box26050_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram5_run0 0 0 0 6 (104003688393412) true).map Grid.toRows)
private def box26050_7_gram5_right : Option (Grid 12) := box26050_7_gram5_rightRows.map Grid.ofRows
private theorem box26050_7_gram5_right_eq : splitChild? row26050Orientation.signs box26050_7_gram5_run0 0 0 0 6 (104003688393412) true = box26050_7_gram5_right := by decide +kernel

private def box26050_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram5_left.bind (run row26050Orientation.signs 32 0xa084a072a2814081a87184b0a89084909860a940a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a0818721b490b980b9a7b097a19485938193a0937093b983a9839783b08298608260))).map Grid.toRows)
private def box26050_7_gram6_run0 : Option (Grid 12) := box26050_7_gram6_run0Rows.map Grid.ofRows
private theorem box26050_7_gram6_run0_eq : (box26050_7_gram5_left.bind (run row26050Orientation.signs 32 0xa084a072a2814081a87184b0a89084909860a940a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a0818721b490b980b9a7b097a19485938193a0937093b983a9839783b08298608260)) = box26050_7_gram6_run0 := by decide +kernel

private def box26050_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram6_run0.bind (run row26050Orientation.signs 7 0xa084a072a2814081a87184b0a890))).map Grid.toRows)
private def box26050_7_gram6_run32 : Option (Grid 12) := box26050_7_gram6_run32Rows.map Grid.ofRows
private theorem box26050_7_gram6_run32_eq : (box26050_7_gram6_run0.bind (run row26050Orientation.signs 7 0xa084a072a2814081a87184b0a890)) = box26050_7_gram6_run32 := by decide +kernel

private theorem box26050_7_gram6_run : box26050_7_gram5_left.bind (run row26050Orientation.signs 39 0xa084a072a2814081a87184b0a89084909860a940a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a0818721b490b980b9a7b097a19485938193a0937093b983a9839783b08298608260) = box26050_7_gram6_run32 :=
  run_from_eq row26050Orientation.signs 32 7 0xa084a072a2814081a87184b0a89084909860a940a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a0818721b490b980b9a7b097a19485938193a0937093b983a9839783b08298608260 box26050_7_gram6_run0_eq (box26050_7_gram6_run32_eq)

def box26050_7_gram6 : Tree 12 := .close 39 0xa084a072a2814081a87184b0a89084909860a940a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a0818721b490b980b9a7b097a19485938193a0937093b983a9839783b08298608260
private theorem box26050_7_gram6_checked : box26050_7_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box26050_7_gram6_run (by decide +kernel)

private def box26050_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram5_right.bind (run row26050Orientation.signs 32 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b98074303210b097b3874081872184b04390b980b940b0974081b45184b021808260b940a273b182b082608240813271b45184b0b490b980218082603210b097b18585b1b471b4517490b980b9a7b185a9747093b9839783b182b0826082b3728721218082603210b387608287218490749021808260983060828062706282616120))).map Grid.toRows)
private def box26050_7_gram7_run0 : Option (Grid 12) := box26050_7_gram7_run0Rows.map Grid.ofRows
private theorem box26050_7_gram7_run0_eq : (box26050_7_gram5_right.bind (run row26050Orientation.signs 32 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b98074303210b097b3874081872184b04390b980b940b0974081b45184b021808260b940a273b182b082608240813271b45184b0b490b980218082603210b097b18585b1b471b4517490b980b9a7b185a9747093b9839783b182b0826082b3728721218082603210b387608287218490749021808260983060828062706282616120)) = box26050_7_gram7_run0 := by decide +kernel

private def box26050_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram7_run0.bind (run row26050Orientation.signs 32 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b98074303210b097b3874081872184b04390b980b940b0974081b45184b021808260b940a273b182b082608240813271b45184b0b490b980218082603210b097b185))).map Grid.toRows)
private def box26050_7_gram7_run32 : Option (Grid 12) := box26050_7_gram7_run32Rows.map Grid.ofRows
private theorem box26050_7_gram7_run32_eq : (box26050_7_gram7_run0.bind (run row26050Orientation.signs 32 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b98074303210b097b3874081872184b04390b980b940b0974081b45184b021808260b940a273b182b082608240813271b45184b0b490b980218082603210b097b185)) = box26050_7_gram7_run32 := by decide +kernel

private def box26050_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram7_run32.bind (run row26050Orientation.signs 32 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b980))).map Grid.toRows)
private def box26050_7_gram7_run64 : Option (Grid 12) := box26050_7_gram7_run64Rows.map Grid.ofRows
private theorem box26050_7_gram7_run64_eq : (box26050_7_gram7_run32.bind (run row26050Orientation.signs 32 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b980)) = box26050_7_gram7_run64 := by decide +kernel

private def box26050_7_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram7_run64.bind (run row26050Orientation.signs 30 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b07490))).map Grid.toRows)
private def box26050_7_gram7_run96 : Option (Grid 12) := box26050_7_gram7_run96Rows.map Grid.ofRows
private theorem box26050_7_gram7_run96_eq : (box26050_7_gram7_run64.bind (run row26050Orientation.signs 30 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b07490)) = box26050_7_gram7_run96 := by decide +kernel

private theorem box26050_7_gram7_run : box26050_7_gram5_right.bind (run row26050Orientation.signs 126 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b98074303210b097b3874081872184b04390b980b940b0974081b45184b021808260b940a273b182b082608240813271b45184b0b490b980218082603210b097b18585b1b471b4517490b980b9a7b185a9747093b9839783b182b0826082b3728721218082603210b387608287218490749021808260983060828062706282616120) = box26050_7_gram7_run96 :=
  run_from_eq row26050Orientation.signs 32 94 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b98074303210b097b3874081872184b04390b980b940b0974081b45184b021808260b940a273b182b082608240813271b45184b0b490b980218082603210b097b18585b1b471b4517490b980b9a7b185a9747093b9839783b182b0826082b3728721218082603210b387608287218490749021808260983060828062706282616120 box26050_7_gram7_run0_eq (run_from_eq row26050Orientation.signs 32 62 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b98074303210b097b3874081872184b04390b980b940b0974081b45184b021808260b940a273b182b082608240813271b45184b0b490b980218082603210b097b185 box26050_7_gram7_run32_eq (run_from_eq row26050Orientation.signs 32 30 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b980 box26050_7_gram7_run64_eq (box26050_7_gram7_run96_eq)))

private def box26050_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram7_run96 0 0 3 6 (-90745389818229) false).map Grid.toRows)
private def box26050_7_gram7_left : Option (Grid 12) := box26050_7_gram7_leftRows.map Grid.ofRows
private theorem box26050_7_gram7_left_eq : splitChild? row26050Orientation.signs box26050_7_gram7_run96 0 0 3 6 (-90745389818229) false = box26050_7_gram7_left := by decide +kernel

private def box26050_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_7_gram7_run96 0 0 3 6 (-90745389818229) true).map Grid.toRows)
private def box26050_7_gram7_right : Option (Grid 12) := box26050_7_gram7_rightRows.map Grid.ofRows
private theorem box26050_7_gram7_right_eq : splitChild? row26050Orientation.signs box26050_7_gram7_run96 0 0 3 6 (-90745389818229) true = box26050_7_gram7_right := by decide +kernel

private def box26050_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram7_left.bind (run row26050Orientation.signs 13 0x84a0a8908490a8b7a097a084a9749783986387637063a072a081))).map Grid.toRows)
private def box26050_7_gram8_run0 : Option (Grid 12) := box26050_7_gram8_run0Rows.map Grid.ofRows
private theorem box26050_7_gram8_run0_eq : (box26050_7_gram7_left.bind (run row26050Orientation.signs 13 0x84a0a8908490a8b7a097a084a9749783986387637063a072a081)) = box26050_7_gram8_run0 := by decide +kernel

private theorem box26050_7_gram8_run : box26050_7_gram7_left.bind (run row26050Orientation.signs 13 0x84a0a8908490a8b7a097a084a9749783986387637063a072a081) = box26050_7_gram8_run0 :=
  box26050_7_gram8_run0_eq

def box26050_7_gram8 : Tree 12 := .close 13 0x84a0a8908490a8b7a097a084a9749783986387637063a072a081
private theorem box26050_7_gram8_checked : box26050_7_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box26050_7_gram8_run (by decide +kernel)

private def box26050_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram7_right.bind (run row26050Orientation.signs 29 0xa084a893a072a281408184a0a89084902180a940a8b782969276a184a08498638763a072ba32a281a08140813271762184b08490928021809840))).map Grid.toRows)
private def box26050_7_gram9_run0 : Option (Grid 12) := box26050_7_gram9_run0Rows.map Grid.ofRows
private theorem box26050_7_gram9_run0_eq : (box26050_7_gram7_right.bind (run row26050Orientation.signs 29 0xa084a893a072a281408184a0a89084902180a940a8b782969276a184a08498638763a072ba32a281a08140813271762184b08490928021809840)) = box26050_7_gram9_run0 := by decide +kernel

private theorem box26050_7_gram9_run : box26050_7_gram7_right.bind (run row26050Orientation.signs 29 0xa084a893a072a281408184a0a89084902180a940a8b782969276a184a08498638763a072ba32a281a08140813271762184b08490928021809840) = box26050_7_gram9_run0 :=
  box26050_7_gram9_run0_eq

def box26050_7_gram9 : Tree 12 := .close 29 0xa084a893a072a281408184a0a89084902180a940a8b782969276a184a08498638763a072ba32a281a08140813271762184b08490928021809840
private theorem box26050_7_gram9_checked : box26050_7_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box26050_7_gram9_run (by decide +kernel)

def box26050_7_gram7 : Tree 12 := .split 126 0xa8b7b4a7b09782969276a194a09384b084907490b980928098407430a9b7b4a7408184b074904390b980b94098407430b4a79173ba32408184b074904390b48074303210b4a7b097b3877093978340813271872184b0849074904390b980218082607430b4a7b0979783a273b0826082ba32408184b074904390b98074303210b097b3874081872184b04390b980b940b0974081b45184b021808260b940a273b182b082608240813271b45184b0b490b980218082603210b097b18585b1b471b4517490b980b9a7b185a9747093b9839783b182b0826082b3728721218082603210b387608287218490749021808260983060828062706282616120 3 6 (-90745389818229) box26050_7_gram8 box26050_7_gram9
private theorem box26050_7_gram7_checked : box26050_7_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box26050_7_gram7_run box26050_7_gram7_left_eq box26050_7_gram7_right_eq box26050_7_gram8_checked box26050_7_gram9_checked

def box26050_7_gram5 : Tree 12 := .split 1 0x6173 0 6 (104003688393412) box26050_7_gram6 box26050_7_gram7
private theorem box26050_7_gram5_checked : box26050_7_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_7_gram5_run box26050_7_gram5_left_eq box26050_7_gram5_right_eq box26050_7_gram6_checked box26050_7_gram7_checked

private def box26050_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_7_gram4_right.bind (run row26050Orientation.signs 25 0x40b8b4a7b0977093978380738763b982b082ba327481849074306398b3878296928680739863876340818490928063989863))).map Grid.toRows)
private def box26050_7_gram10_run0 : Option (Grid 12) := box26050_7_gram10_run0Rows.map Grid.ofRows
private theorem box26050_7_gram10_run0_eq : (box26050_7_gram4_right.bind (run row26050Orientation.signs 25 0x40b8b4a7b0977093978380738763b982b082ba327481849074306398b3878296928680739863876340818490928063989863)) = box26050_7_gram10_run0 := by decide +kernel

private theorem box26050_7_gram10_run : box26050_7_gram4_right.bind (run row26050Orientation.signs 25 0x40b8b4a7b0977093978380738763b982b082ba327481849074306398b3878296928680739863876340818490928063989863) = box26050_7_gram10_run0 :=
  box26050_7_gram10_run0_eq

def box26050_7_gram10 : Tree 12 := .close 25 0x40b8b4a7b0977093978380738763b982b082ba327481849074306398b3878296928680739863876340818490928063989863
private theorem box26050_7_gram10_checked : box26050_7_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_7_gram10_run (by decide +kernel)

def box26050_7_gram4 : Tree 12 := .split 0 0x0 3 6 (-67545793703079) box26050_7_gram5 box26050_7_gram10
private theorem box26050_7_gram4_checked : box26050_7_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_7_gram4_run box26050_7_gram4_left_eq box26050_7_gram4_right_eq box26050_7_gram5_checked box26050_7_gram10_checked

def box26050_7_gram2 : Tree 12 := .split 28 0xa8b7b372ba323210a27395418721213032108073b47132718721213032108271327121303210a9743271743021303210b9a7327121303210 0 6 (76637419365525) box26050_7_gram3 box26050_7_gram4
private theorem box26050_7_gram2_checked : box26050_7_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_7_gram2_run box26050_7_gram2_left_eq box26050_7_gram2_right_eq box26050_7_gram3_checked box26050_7_gram4_checked

def box26050_7_gram0 : Tree 12 := .split 5 0x95a354a38493a8534390 3 6 (-113944985933378) box26050_7_gram1 box26050_7_gram2
private theorem box26050_7_gram0_checked : box26050_7_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_7_start = true :=
  Tree.checkToFrom_split_eq box26050_7_gram0_run box26050_7_gram0_left_eq box26050_7_gram0_right_eq box26050_7_gram1_checked box26050_7_gram2_checked

def box26050_7 : CoherenceTree 12 := .box box26050_7_gram0

theorem box26050_7_checked : box26050_7.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26050_7_gram0)
    box26050_7_start_eq box26050_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
