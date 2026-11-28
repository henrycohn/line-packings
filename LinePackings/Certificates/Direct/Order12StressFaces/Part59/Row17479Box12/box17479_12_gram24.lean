module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box12.Bounds

/-! # Gram checks for row 17479 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram0_right.bind (run row17479Orientation.signs 16 0x4251321021303210518250322130321021303210b1545182213032102185b581))).map Grid.toRows)
private def box17479_12_gram24_run0 : Option (Grid 12) := box17479_12_gram24_run0Rows.map Grid.ofRows
private theorem box17479_12_gram24_run0_eq : (box17479_12_gram0_right.bind (run row17479Orientation.signs 16 0x4251321021303210518250322130321021303210b1545182213032102185b581)) = box17479_12_gram24_run0 := by decide +kernel

private theorem box17479_12_gram24_run : box17479_12_gram0_right.bind (run row17479Orientation.signs 16 0x4251321021303210518250322130321021303210b1545182213032102185b581) = box17479_12_gram24_run0 :=
  box17479_12_gram24_run0_eq

private def box17479_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram24_run0 0 0 0 5 (121272035210697) false).map Grid.toRows)
private def box17479_12_gram24_left : Option (Grid 12) := box17479_12_gram24_leftRows.map Grid.ofRows
private theorem box17479_12_gram24_left_eq : splitChild? row17479Orientation.signs box17479_12_gram24_run0 0 0 0 5 (121272035210697) false = box17479_12_gram24_left := by decide +kernel

private def box17479_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram24_run0 0 0 0 5 (121272035210697) true).map Grid.toRows)
private def box17479_12_gram24_right : Option (Grid 12) := box17479_12_gram24_rightRows.map Grid.ofRows
private theorem box17479_12_gram24_right_eq : splitChild? row17479Orientation.signs box17479_12_gram24_run0 0 0 0 5 (121272035210697) true = box17479_12_gram24_right := by decide +kernel

private def box17479_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram24_left.bind (run row17479Orientation.signs 5 0x94604251405150215120))).map Grid.toRows)
private def box17479_12_gram25_run0 : Option (Grid 12) := box17479_12_gram25_run0Rows.map Grid.ofRows
private theorem box17479_12_gram25_run0_eq : (box17479_12_gram24_left.bind (run row17479Orientation.signs 5 0x94604251405150215120)) = box17479_12_gram25_run0 := by decide +kernel

private theorem box17479_12_gram25_run : box17479_12_gram24_left.bind (run row17479Orientation.signs 5 0x94604251405150215120) = box17479_12_gram25_run0 :=
  box17479_12_gram25_run0_eq

private def box17479_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram25_run0 0 0 0 5 (87909576287762) false).map Grid.toRows)
private def box17479_12_gram25_left : Option (Grid 12) := box17479_12_gram25_leftRows.map Grid.ofRows
private theorem box17479_12_gram25_left_eq : splitChild? row17479Orientation.signs box17479_12_gram25_run0 0 0 0 5 (87909576287762) false = box17479_12_gram25_left := by decide +kernel

private def box17479_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram25_run0 0 0 0 5 (87909576287762) true).map Grid.toRows)
private def box17479_12_gram25_right : Option (Grid 12) := box17479_12_gram25_rightRows.map Grid.ofRows
private theorem box17479_12_gram25_right_eq : splitChild? row17479Orientation.signs box17479_12_gram25_run0 0 0 0 5 (87909576287762) true = box17479_12_gram25_right := by decide +kernel

private def box17479_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram25_left.bind (run row17479Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box17479_12_gram26_run0 : Option (Grid 12) := box17479_12_gram26_run0Rows.map Grid.ofRows
private theorem box17479_12_gram26_run0_eq : (box17479_12_gram25_left.bind (run row17479Orientation.signs 2 0x31202150)) = box17479_12_gram26_run0 := by decide +kernel

private theorem box17479_12_gram26_run : box17479_12_gram25_left.bind (run row17479Orientation.signs 2 0x31202150) = box17479_12_gram26_run0 :=
  box17479_12_gram26_run0_eq

def box17479_12_gram26 : Tree 12 := .close 2 0x31202150
private theorem box17479_12_gram26_checked : box17479_12_gram26.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram26_run (by decide +kernel)

private def box17479_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram25_right.bind (run row17479Orientation.signs 7 0x97a5a04195609543605243215310))).map Grid.toRows)
private def box17479_12_gram27_run0 : Option (Grid 12) := box17479_12_gram27_run0Rows.map Grid.ofRows
private theorem box17479_12_gram27_run0_eq : (box17479_12_gram25_right.bind (run row17479Orientation.signs 7 0x97a5a04195609543605243215310)) = box17479_12_gram27_run0 := by decide +kernel

private theorem box17479_12_gram27_run : box17479_12_gram25_right.bind (run row17479Orientation.signs 7 0x97a5a04195609543605243215310) = box17479_12_gram27_run0 :=
  box17479_12_gram27_run0_eq

private def box17479_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram27_run0 0 0 1 5 (144720066989381) false).map Grid.toRows)
private def box17479_12_gram27_left : Option (Grid 12) := box17479_12_gram27_leftRows.map Grid.ofRows
private theorem box17479_12_gram27_left_eq : splitChild? row17479Orientation.signs box17479_12_gram27_run0 0 0 1 5 (144720066989381) false = box17479_12_gram27_left := by decide +kernel

private def box17479_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram27_run0 0 0 1 5 (144720066989381) true).map Grid.toRows)
private def box17479_12_gram27_right : Option (Grid 12) := box17479_12_gram27_rightRows.map Grid.ofRows
private theorem box17479_12_gram27_right_eq : splitChild? row17479Orientation.signs box17479_12_gram27_run0 0 0 1 5 (144720066989381) true = box17479_12_gram27_right := by decide +kernel

private def box17479_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram27_left.bind (run row17479Orientation.signs 2 0xb0546152))).map Grid.toRows)
private def box17479_12_gram28_run0 : Option (Grid 12) := box17479_12_gram28_run0Rows.map Grid.ofRows
private theorem box17479_12_gram28_run0_eq : (box17479_12_gram27_left.bind (run row17479Orientation.signs 2 0xb0546152)) = box17479_12_gram28_run0 := by decide +kernel

private theorem box17479_12_gram28_run : box17479_12_gram27_left.bind (run row17479Orientation.signs 2 0xb0546152) = box17479_12_gram28_run0 :=
  box17479_12_gram28_run0_eq

private def box17479_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram28_run0 0 0 0 5 (104590805749229) false).map Grid.toRows)
private def box17479_12_gram28_left : Option (Grid 12) := box17479_12_gram28_leftRows.map Grid.ofRows
private theorem box17479_12_gram28_left_eq : splitChild? row17479Orientation.signs box17479_12_gram28_run0 0 0 0 5 (104590805749229) false = box17479_12_gram28_left := by decide +kernel

private def box17479_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram28_run0 0 0 0 5 (104590805749229) true).map Grid.toRows)
private def box17479_12_gram28_right : Option (Grid 12) := box17479_12_gram28_rightRows.map Grid.ofRows
private theorem box17479_12_gram28_right_eq : splitChild? row17479Orientation.signs box17479_12_gram28_run0 0 0 0 5 (104590805749229) true = box17479_12_gram28_right := by decide +kernel

private def box17479_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram28_left.bind (run row17479Orientation.signs 22 0x215442a3a273738287b171203210a39573957095a543738281324321956021303210a3956052425121505310))).map Grid.toRows)
private def box17479_12_gram29_run0 : Option (Grid 12) := box17479_12_gram29_run0Rows.map Grid.ofRows
private theorem box17479_12_gram29_run0_eq : (box17479_12_gram28_left.bind (run row17479Orientation.signs 22 0x215442a3a273738287b171203210a39573957095a543738281324321956021303210a3956052425121505310)) = box17479_12_gram29_run0 := by decide +kernel

private theorem box17479_12_gram29_run : box17479_12_gram28_left.bind (run row17479Orientation.signs 22 0x215442a3a273738287b171203210a39573957095a543738281324321956021303210a3956052425121505310) = box17479_12_gram29_run0 :=
  box17479_12_gram29_run0_eq

def box17479_12_gram29 : Tree 12 := .close 22 0x215442a3a273738287b171203210a39573957095a543738281324321956021303210a3956052425121505310
private theorem box17479_12_gram29_checked : box17479_12_gram29.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram29_run (by decide +kernel)

private def box17479_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram28_right.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310321097a5a395a095a0759265b3a461939053a5437592635298328132b0614251b3214321a690ba60956097509250915021306310321097a5a395a0957095a0759265826580659053a543b681865142514321a6909560a650645061502130321097a5a395a0957095b6859853a053605286514251b05140519560975021505310))).map Grid.toRows)
private def box17479_12_gram30_run0 : Option (Grid 12) := box17479_12_gram30_run0Rows.map Grid.ofRows
private theorem box17479_12_gram30_run0_eq : (box17479_12_gram28_right.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310321097a5a395a095a0759265b3a461939053a5437592635298328132b0614251b3214321a690ba60956097509250915021306310321097a5a395a0957095a0759265826580659053a543b681865142514321a6909560a650645061502130321097a5a395a0957095b6859853a053605286514251b05140519560975021505310)) = box17479_12_gram30_run0 := by decide +kernel

private def box17479_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram30_run0.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310321097a5a395a095a0759265b3a461939053a5437592635298328132b0614251b3214321a690ba60956097509250915021306310321097a5a395a0957095a075))).map Grid.toRows)
private def box17479_12_gram30_run32 : Option (Grid 12) := box17479_12_gram30_run32Rows.map Grid.ofRows
private theorem box17479_12_gram30_run32_eq : (box17479_12_gram30_run0.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310321097a5a395a095a0759265b3a461939053a5437592635298328132b0614251b3214321a690ba60956097509250915021306310321097a5a395a0957095a075)) = box17479_12_gram30_run32 := by decide +kernel

private def box17479_12_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram30_run32.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310))).map Grid.toRows)
private def box17479_12_gram30_run64 : Option (Grid 12) := box17479_12_gram30_run64Rows.map Grid.ofRows
private theorem box17479_12_gram30_run64_eq : (box17479_12_gram30_run32.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310)) = box17479_12_gram30_run64 := by decide +kernel

private def box17479_12_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram30_run64.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321))).map Grid.toRows)
private def box17479_12_gram30_run96 : Option (Grid 12) := box17479_12_gram30_run96Rows.map Grid.ofRows
private theorem box17479_12_gram30_run96_eq : (box17479_12_gram30_run64.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321)) = box17479_12_gram30_run96 := by decide +kernel

private def box17479_12_gram30_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram30_run96.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395))).map Grid.toRows)
private def box17479_12_gram30_run128 : Option (Grid 12) := box17479_12_gram30_run128Rows.map Grid.ofRows
private theorem box17479_12_gram30_run128_eq : (box17479_12_gram30_run96.bind (run row17479Orientation.signs 32 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395)) = box17479_12_gram30_run128 := by decide +kernel

private def box17479_12_gram30_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram30_run128.bind (run row17479Orientation.signs 9 0xb9a7b2a797a5ba43b382b2a77095a0757592))).map Grid.toRows)
private def box17479_12_gram30_run160 : Option (Grid 12) := box17479_12_gram30_run160Rows.map Grid.ofRows
private theorem box17479_12_gram30_run160_eq : (box17479_12_gram30_run128.bind (run row17479Orientation.signs 9 0xb9a7b2a797a5ba43b382b2a77095a0757592)) = box17479_12_gram30_run160 := by decide +kernel

private theorem box17479_12_gram30_run : box17479_12_gram28_right.bind (run row17479Orientation.signs 169 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310321097a5a395a095a0759265b3a461939053a5437592635298328132b0614251b3214321a690ba60956097509250915021306310321097a5a395a0957095a0759265826580659053a543b681865142514321a6909560a650645061502130321097a5a395a0957095b6859853a053605286514251b05140519560975021505310) = box17479_12_gram30_run160 :=
  run_from_eq row17479Orientation.signs 32 137 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310321097a5a395a095a0759265b3a461939053a5437592635298328132b0614251b3214321a690ba60956097509250915021306310321097a5a395a0957095a0759265826580659053a543b681865142514321a6909560a650645061502130321097a5a395a0957095b6859853a053605286514251b05140519560975021505310 box17479_12_gram30_run0_eq (run_from_eq row17479Orientation.signs 32 105 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310321097a5a395a095a0759265b3a461939053a5437592635298328132b0614251b3214321a690ba60956097509250915021306310321097a5a395a0957095a075 box17479_12_gram30_run32_eq (run_from_eq row17479Orientation.signs 32 73 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310 box17479_12_gram30_run64_eq (run_from_eq row17479Orientation.signs 32 41 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321 box17479_12_gram30_run96_eq (run_from_eq row17479Orientation.signs 32 9 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395 box17479_12_gram30_run128_eq (box17479_12_gram30_run160_eq)))))

private def box17479_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram30_run160 0 0 1 5 (132170825353292) false).map Grid.toRows)
private def box17479_12_gram30_left : Option (Grid 12) := box17479_12_gram30_leftRows.map Grid.ofRows
private theorem box17479_12_gram30_left_eq : splitChild? row17479Orientation.signs box17479_12_gram30_run160 0 0 1 5 (132170825353292) false = box17479_12_gram30_left := by decide +kernel

private def box17479_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram30_run160 0 0 1 5 (132170825353292) true).map Grid.toRows)
private def box17479_12_gram30_right : Option (Grid 12) := box17479_12_gram30_rightRows.map Grid.ofRows
private theorem box17479_12_gram30_right_eq : splitChild? row17479Orientation.signs box17479_12_gram30_run160 0 0 1 5 (132170825353292) true = box17479_12_gram30_right := by decide +kernel

private def box17479_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram30_left.bind (run row17479Orientation.signs 30 0x20a770a6a09676a5a685a075a865a8b4a5b484b3b543a24384b276a2b382a832b532843243213240a2b7b2a74285ba43a24384b2b38242514051a690))).map Grid.toRows)
private def box17479_12_gram31_run0 : Option (Grid 12) := box17479_12_gram31_run0Rows.map Grid.ofRows
private theorem box17479_12_gram31_run0_eq : (box17479_12_gram30_left.bind (run row17479Orientation.signs 30 0x20a770a6a09676a5a685a075a865a8b4a5b484b3b543a24384b276a2b382a832b532843243213240a2b7b2a74285ba43a24384b2b38242514051a690)) = box17479_12_gram31_run0 := by decide +kernel

private theorem box17479_12_gram31_run : box17479_12_gram30_left.bind (run row17479Orientation.signs 30 0x20a770a6a09676a5a685a075a865a8b4a5b484b3b543a24384b276a2b382a832b532843243213240a2b7b2a74285ba43a24384b2b38242514051a690) = box17479_12_gram31_run0 :=
  box17479_12_gram31_run0_eq

def box17479_12_gram31 : Tree 12 := .close 30 0x20a770a6a09676a5a685a075a865a8b4a5b484b3b543a24384b276a2b382a832b532843243213240a2b7b2a74285ba43a24384b2b38242514051a690
private theorem box17479_12_gram31_checked : box17479_12_gram31.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram31_run (by decide +kernel)

private def box17479_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram30_right.bind (run row17479Orientation.signs 32 0xb0a7b09770a6a09697a5a685a075a865a8b4a5b4b064b953ba43b54384b276927592b382b6428432b581865182514251405192314321a690a860765021505310))).map Grid.toRows)
private def box17479_12_gram32_run0 : Option (Grid 12) := box17479_12_gram32_run0Rows.map Grid.ofRows
private theorem box17479_12_gram32_run0_eq : (box17479_12_gram30_right.bind (run row17479Orientation.signs 32 0xb0a7b09770a6a09697a5a685a075a865a8b4a5b4b064b953ba43b54384b276927592b382b6428432b581865182514251405192314321a690a860765021505310)) = box17479_12_gram32_run0 := by decide +kernel

private theorem box17479_12_gram32_run : box17479_12_gram30_right.bind (run row17479Orientation.signs 32 0xb0a7b09770a6a09697a5a685a075a865a8b4a5b4b064b953ba43b54384b276927592b382b6428432b581865182514251405192314321a690a860765021505310) = box17479_12_gram32_run0 :=
  box17479_12_gram32_run0_eq

def box17479_12_gram32 : Tree 12 := .close 32 0xb0a7b09770a6a09697a5a685a075a865a8b4a5b4b064b953ba43b54384b276927592b382b6428432b581865182514251405192314321a690a860765021505310
private theorem box17479_12_gram32_checked : box17479_12_gram32.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram32_run (by decide +kernel)

def box17479_12_gram30 : Tree 12 := .split 169 0xb9a7b2a797a5ba43b382b2a77095a0757592ba32b2a7a29797a5a395a543a2437592b382ba3281323210b2a7a29797a5a3957592b382ba32b2a7a29797a57095a543a2437592b382ba32b2a7a29797a5a395b3a4a543a2437592b382ba32b297a29797a5a395a543a2437592b38242514321b9609750925021303210b29797a5a3959265b064a5437592b981b68142514321b690b96095609750925021303210b9a7b6a7b2a797a5a3959265b3a46193b9839083a543a243769275929132a690ba60986095609750a6507650925021306310321097a5a395a095a0759265b3a461939053a5437592635298328132b0614251b3214321a690ba60956097509250915021306310321097a5a395a0957095a0759265826580659053a543b681865142514321a6909560a650645061502130321097a5a395a0957095b6859853a053605286514251b05140519560975021505310 1 5 (132170825353292) box17479_12_gram31 box17479_12_gram32
private theorem box17479_12_gram30_checked : box17479_12_gram30.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram30_run box17479_12_gram30_left_eq box17479_12_gram30_right_eq box17479_12_gram31_checked box17479_12_gram32_checked

def box17479_12_gram28 : Tree 12 := .split 2 0xb0546152 0 5 (104590805749229) box17479_12_gram29 box17479_12_gram30
private theorem box17479_12_gram28_checked : box17479_12_gram28.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box17479_12_gram28_run box17479_12_gram28_left_eq box17479_12_gram28_right_eq box17479_12_gram29_checked box17479_12_gram30_checked

private def box17479_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram27_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_12_gram33_run0 : Option (Grid 12) := box17479_12_gram33_run0Rows.map Grid.ofRows
private theorem box17479_12_gram33_run0_eq : (box17479_12_gram27_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_12_gram33_run0 := by decide +kernel

private theorem box17479_12_gram33_run : box17479_12_gram27_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_12_gram33_run0 :=
  box17479_12_gram33_run0_eq

def box17479_12_gram33 : Tree 12 := .close 1 0x2185
private theorem box17479_12_gram33_checked : box17479_12_gram33.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram33_run (by decide +kernel)

def box17479_12_gram27 : Tree 12 := .split 7 0x97a5a04195609543605243215310 1 5 (144720066989381) box17479_12_gram28 box17479_12_gram33
private theorem box17479_12_gram27_checked : box17479_12_gram27.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram27_run box17479_12_gram27_left_eq box17479_12_gram27_right_eq box17479_12_gram28_checked box17479_12_gram33_checked

def box17479_12_gram25 : Tree 12 := .split 5 0x94604251405150215120 0 5 (87909576287762) box17479_12_gram26 box17479_12_gram27
private theorem box17479_12_gram25_checked : box17479_12_gram25.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box17479_12_gram25_run box17479_12_gram25_left_eq box17479_12_gram25_right_eq box17479_12_gram26_checked box17479_12_gram27_checked

private def box17479_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram24_right.bind (run row17479Orientation.signs 17 0x40314321425343214253432142534321425343214253432142534053605243215310))).map Grid.toRows)
private def box17479_12_gram34_run0 : Option (Grid 12) := box17479_12_gram34_run0Rows.map Grid.ofRows
private theorem box17479_12_gram34_run0_eq : (box17479_12_gram24_right.bind (run row17479Orientation.signs 17 0x40314321425343214253432142534321425343214253432142534053605243215310)) = box17479_12_gram34_run0 := by decide +kernel

private theorem box17479_12_gram34_run : box17479_12_gram24_right.bind (run row17479Orientation.signs 17 0x40314321425343214253432142534321425343214253432142534053605243215310) = box17479_12_gram34_run0 :=
  box17479_12_gram34_run0_eq

private def box17479_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram34_run0 0 0 0 5 (155506239777319) false).map Grid.toRows)
private def box17479_12_gram34_left : Option (Grid 12) := box17479_12_gram34_leftRows.map Grid.ofRows
private theorem box17479_12_gram34_left_eq : splitChild? row17479Orientation.signs box17479_12_gram34_run0 0 0 0 5 (155506239777319) false = box17479_12_gram34_left := by decide +kernel

private def box17479_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram34_run0 0 0 0 5 (155506239777319) true).map Grid.toRows)
private def box17479_12_gram34_right : Option (Grid 12) := box17479_12_gram34_rightRows.map Grid.ofRows
private theorem box17479_12_gram34_right_eq : splitChild? row17479Orientation.signs box17479_12_gram34_run0 0 0 0 5 (155506239777319) true = box17479_12_gram34_right := by decide +kernel

private def box17479_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram34_left.bind (run row17479Orientation.signs 7 0x9560954360524321946042505310))).map Grid.toRows)
private def box17479_12_gram35_run0 : Option (Grid 12) := box17479_12_gram35_run0Rows.map Grid.ofRows
private theorem box17479_12_gram35_run0_eq : (box17479_12_gram34_left.bind (run row17479Orientation.signs 7 0x9560954360524321946042505310)) = box17479_12_gram35_run0 := by decide +kernel

private theorem box17479_12_gram35_run : box17479_12_gram34_left.bind (run row17479Orientation.signs 7 0x9560954360524321946042505310) = box17479_12_gram35_run0 :=
  box17479_12_gram35_run0_eq

private def box17479_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram35_run0 0 0 1 5 (149431500201353) false).map Grid.toRows)
private def box17479_12_gram35_left : Option (Grid 12) := box17479_12_gram35_leftRows.map Grid.ofRows
private theorem box17479_12_gram35_left_eq : splitChild? row17479Orientation.signs box17479_12_gram35_run0 0 0 1 5 (149431500201353) false = box17479_12_gram35_left := by decide +kernel

private def box17479_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram35_run0 0 0 1 5 (149431500201353) true).map Grid.toRows)
private def box17479_12_gram35_right : Option (Grid 12) := box17479_12_gram35_rightRows.map Grid.ofRows
private theorem box17479_12_gram35_right_eq : splitChild? row17479Orientation.signs box17479_12_gram35_run0 0 0 1 5 (149431500201353) true = box17479_12_gram35_right := by decide +kernel

private def box17479_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram35_left.bind (run row17479Orientation.signs 1 0x6152))).map Grid.toRows)
private def box17479_12_gram36_run0 : Option (Grid 12) := box17479_12_gram36_run0Rows.map Grid.ofRows
private theorem box17479_12_gram36_run0_eq : (box17479_12_gram35_left.bind (run row17479Orientation.signs 1 0x6152)) = box17479_12_gram36_run0 := by decide +kernel

private theorem box17479_12_gram36_run : box17479_12_gram35_left.bind (run row17479Orientation.signs 1 0x6152) = box17479_12_gram36_run0 :=
  box17479_12_gram36_run0_eq

private def box17479_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram36_run0 0 0 0 5 (138389137494008) false).map Grid.toRows)
private def box17479_12_gram36_left : Option (Grid 12) := box17479_12_gram36_leftRows.map Grid.ofRows
private theorem box17479_12_gram36_left_eq : splitChild? row17479Orientation.signs box17479_12_gram36_run0 0 0 0 5 (138389137494008) false = box17479_12_gram36_left := by decide +kernel

private def box17479_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram36_run0 0 0 0 5 (138389137494008) true).map Grid.toRows)
private def box17479_12_gram36_right : Option (Grid 12) := box17479_12_gram36_rightRows.map Grid.ofRows
private theorem box17479_12_gram36_right_eq : splitChild? row17479Orientation.signs box17479_12_gram36_run0 0 0 0 5 (138389137494008) true = box17479_12_gram36_right := by decide +kernel

private def box17479_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram36_left.bind (run row17479Orientation.signs 32 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a3956395a0756193b083a54387927592b382a095709592658265b681b0814321a690869095609750925081307120631097a5a3956395a095b985b685a075809390834253a54343219860956086107095619398539053a8329560425061506310321097a5a395639580656193a0539053a24363526052405195609150615021505310))).map Grid.toRows)
private def box17479_12_gram37_run0 : Option (Grid 12) := box17479_12_gram37_run0Rows.map Grid.ofRows
private theorem box17479_12_gram37_run0_eq : (box17479_12_gram36_left.bind (run row17479Orientation.signs 32 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a3956395a0756193b083a54387927592b382a095709592658265b681b0814321a690869095609750925081307120631097a5a3956395a095b985b685a075809390834253a54343219860956086107095619398539053a8329560425061506310321097a5a395639580656193a0539053a24363526052405195609150615021505310)) = box17479_12_gram37_run0 := by decide +kernel

private def box17479_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram37_run0.bind (run row17479Orientation.signs 32 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a3956395a0756193b083a54387927592b382a095709592658265b681b0814321a690869095609750925081307120631097a5a3956395a095b985b685a07580939083))).map Grid.toRows)
private def box17479_12_gram37_run32 : Option (Grid 12) := box17479_12_gram37_run32Rows.map Grid.ofRows
private theorem box17479_12_gram37_run32_eq : (box17479_12_gram37_run0.bind (run row17479Orientation.signs 32 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a3956395a0756193b083a54387927592b382a095709592658265b681b0814321a690869095609750925081307120631097a5a3956395a095b985b685a07580939083)) = box17479_12_gram37_run32 := by decide +kernel

private def box17479_12_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram37_run32.bind (run row17479Orientation.signs 32 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a395))).map Grid.toRows)
private def box17479_12_gram37_run64 : Option (Grid 12) := box17479_12_gram37_run64Rows.map Grid.ofRows
private theorem box17479_12_gram37_run64_eq : (box17479_12_gram37_run32.bind (run row17479Orientation.signs 32 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a395)) = box17479_12_gram37_run64 := by decide +kernel

private def box17479_12_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram37_run64.bind (run row17479Orientation.signs 32 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a4))).map Grid.toRows)
private def box17479_12_gram37_run96 : Option (Grid 12) := box17479_12_gram37_run96Rows.map Grid.ofRows
private theorem box17479_12_gram37_run96_eq : (box17479_12_gram37_run64.bind (run row17479Orientation.signs 32 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a4)) = box17479_12_gram37_run96 := by decide +kernel

private def box17479_12_gram37_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram37_run96.bind (run row17479Orientation.signs 24 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7))).map Grid.toRows)
private def box17479_12_gram37_run128 : Option (Grid 12) := box17479_12_gram37_run128Rows.map Grid.ofRows
private theorem box17479_12_gram37_run128_eq : (box17479_12_gram37_run96.bind (run row17479Orientation.signs 24 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7)) = box17479_12_gram37_run128 := by decide +kernel

private theorem box17479_12_gram37_run : box17479_12_gram36_left.bind (run row17479Orientation.signs 152 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a3956395a0756193b083a54387927592b382a095709592658265b681b0814321a690869095609750925081307120631097a5a3956395a095b985b685a075809390834253a54343219860956086107095619398539053a8329560425061506310321097a5a395639580656193a0539053a24363526052405195609150615021505310) = box17479_12_gram37_run128 :=
  run_from_eq row17479Orientation.signs 32 120 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a3956395a0756193b083a54387927592b382a095709592658265b681b0814321a690869095609750925081307120631097a5a3956395a095b985b685a075809390834253a54343219860956086107095619398539053a8329560425061506310321097a5a395639580656193a0539053a24363526052405195609150615021505310 box17479_12_gram37_run0_eq (run_from_eq row17479Orientation.signs 32 88 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a3956395a0756193b083a54387927592b382a095709592658265b681b0814321a690869095609750925081307120631097a5a3956395a095b985b685a07580939083 box17479_12_gram37_run32_eq (run_from_eq row17479Orientation.signs 32 56 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a395 box17479_12_gram37_run64_eq (run_from_eq row17479Orientation.signs 32 24 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a4 box17479_12_gram37_run96_eq (box17479_12_gram37_run128_eq))))

private def box17479_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram37_run128 0 0 1 5 (134526541959278) false).map Grid.toRows)
private def box17479_12_gram37_left : Option (Grid 12) := box17479_12_gram37_leftRows.map Grid.ofRows
private theorem box17479_12_gram37_left_eq : splitChild? row17479Orientation.signs box17479_12_gram37_run128 0 0 1 5 (134526541959278) false = box17479_12_gram37_left := by decide +kernel

private def box17479_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram37_run128 0 0 1 5 (134526541959278) true).map Grid.toRows)
private def box17479_12_gram37_right : Option (Grid 12) := box17479_12_gram37_rightRows.map Grid.ofRows
private theorem box17479_12_gram37_right_eq : splitChild? row17479Orientation.signs box17479_12_gram37_run128 0 0 1 5 (134526541959278) true = box17479_12_gram37_right := by decide +kernel

private def box17479_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram37_left.bind (run row17479Orientation.signs 32 0x60a770a6a09676a5a685a865a8b4a5b4ba43b54384b276927592b382b532843282b176814321a69032407198b2a7a08797a5a8957095b3a4a543a24387927592b38287b18251425140514321ba60975071502150))).map Grid.toRows)
private def box17479_12_gram38_run0 : Option (Grid 12) := box17479_12_gram38_run0Rows.map Grid.ofRows
private theorem box17479_12_gram38_run0_eq : (box17479_12_gram37_left.bind (run row17479Orientation.signs 32 0x60a770a6a09676a5a685a865a8b4a5b4ba43b54384b276927592b382b532843282b176814321a69032407198b2a7a08797a5a8957095b3a4a543a24387927592b38287b18251425140514321ba60975071502150)) = box17479_12_gram38_run0 := by decide +kernel

private def box17479_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram38_run0.bind (run row17479Orientation.signs 10 0x60a770a6a09676a5a685a865a8b4a5b4ba43b543))).map Grid.toRows)
private def box17479_12_gram38_run32 : Option (Grid 12) := box17479_12_gram38_run32Rows.map Grid.ofRows
private theorem box17479_12_gram38_run32_eq : (box17479_12_gram38_run0.bind (run row17479Orientation.signs 10 0x60a770a6a09676a5a685a865a8b4a5b4ba43b543)) = box17479_12_gram38_run32 := by decide +kernel

private theorem box17479_12_gram38_run : box17479_12_gram37_left.bind (run row17479Orientation.signs 42 0x60a770a6a09676a5a685a865a8b4a5b4ba43b54384b276927592b382b532843282b176814321a69032407198b2a7a08797a5a8957095b3a4a543a24387927592b38287b18251425140514321ba60975071502150) = box17479_12_gram38_run32 :=
  run_from_eq row17479Orientation.signs 32 10 0x60a770a6a09676a5a685a865a8b4a5b4ba43b54384b276927592b382b532843282b176814321a69032407198b2a7a08797a5a8957095b3a4a543a24387927592b38287b18251425140514321ba60975071502150 box17479_12_gram38_run0_eq (box17479_12_gram38_run32_eq)

def box17479_12_gram38 : Tree 12 := .close 42 0x60a770a6a09676a5a685a865a8b4a5b4ba43b54384b276927592b382b532843282b176814321a69032407198b2a7a08797a5a8957095b3a4a543a24387927592b38287b18251425140514321ba60975071502150
private theorem box17479_12_gram38_checked : box17479_12_gram38.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram38_run (by decide +kernel)

private def box17479_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram37_right.bind (run row17479Orientation.signs 15 0x8172815287b1213071205120321071b82185b15481939853b581b5605310))).map Grid.toRows)
private def box17479_12_gram39_run0 : Option (Grid 12) := box17479_12_gram39_run0Rows.map Grid.ofRows
private theorem box17479_12_gram39_run0_eq : (box17479_12_gram37_right.bind (run row17479Orientation.signs 15 0x8172815287b1213071205120321071b82185b15481939853b581b5605310)) = box17479_12_gram39_run0 := by decide +kernel

private theorem box17479_12_gram39_run : box17479_12_gram37_right.bind (run row17479Orientation.signs 15 0x8172815287b1213071205120321071b82185b15481939853b581b5605310) = box17479_12_gram39_run0 :=
  box17479_12_gram39_run0_eq

def box17479_12_gram39 : Tree 12 := .close 15 0x8172815287b1213071205120321071b82185b15481939853b581b5605310
private theorem box17479_12_gram39_checked : box17479_12_gram39.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram39_run (by decide +kernel)

def box17479_12_gram37 : Tree 12 := .split 152 0xb2a7a08797a5a395b082b681a690ba60a860a8b7b2a7a087a0957095a6856193a543a24387927592b082a690ba60b2a7a08797a5a39587b1b681a6908690ba60925071506310a8b7a087a0957095a6856193b08387927592b08287b1b681a69071506310a8b7b297a08797a5a895b3a46193a543a2438792759287b1b981ba6095609250715091306310a8b7b9a797a5a395709561934253a54387927592b082905287b1ba6097509250631097a5a3956395a0756193b083a54387927592b382a095709592658265b681b0814321a690869095609750925081307120631097a5a3956395a095b985b685a075809390834253a54343219860956086107095619398539053a8329560425061506310321097a5a395639580656193a0539053a24363526052405195609150615021505310 1 5 (134526541959278) box17479_12_gram38 box17479_12_gram39
private theorem box17479_12_gram37_checked : box17479_12_gram37.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box17479_12_gram37_run box17479_12_gram37_left_eq box17479_12_gram37_right_eq box17479_12_gram38_checked box17479_12_gram39_checked

private def box17479_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram36_right.bind (run row17479Orientation.signs 3 0x529692509530))).map Grid.toRows)
private def box17479_12_gram40_run0 : Option (Grid 12) := box17479_12_gram40_run0Rows.map Grid.ofRows
private theorem box17479_12_gram40_run0_eq : (box17479_12_gram36_right.bind (run row17479Orientation.signs 3 0x529692509530)) = box17479_12_gram40_run0 := by decide +kernel

private theorem box17479_12_gram40_run : box17479_12_gram36_right.bind (run row17479Orientation.signs 3 0x529692509530) = box17479_12_gram40_run0 :=
  box17479_12_gram40_run0_eq

def box17479_12_gram40 : Tree 12 := .close 3 0x529692509530
private theorem box17479_12_gram40_checked : box17479_12_gram40.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram40_run (by decide +kernel)

def box17479_12_gram36 : Tree 12 := .split 1 0x6152 0 5 (138389137494008) box17479_12_gram37 box17479_12_gram40
private theorem box17479_12_gram36_checked : box17479_12_gram36.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box17479_12_gram36_run box17479_12_gram36_left_eq box17479_12_gram36_right_eq box17479_12_gram37_checked box17479_12_gram40_checked

private def box17479_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram35_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_12_gram41_run0 : Option (Grid 12) := box17479_12_gram41_run0Rows.map Grid.ofRows
private theorem box17479_12_gram41_run0_eq : (box17479_12_gram35_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_12_gram41_run0 := by decide +kernel

private theorem box17479_12_gram41_run : box17479_12_gram35_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_12_gram41_run0 :=
  box17479_12_gram41_run0_eq

def box17479_12_gram41 : Tree 12 := .close 1 0x2185
private theorem box17479_12_gram41_checked : box17479_12_gram41.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram41_run (by decide +kernel)

def box17479_12_gram35 : Tree 12 := .split 7 0x9560954360524321946042505310 1 5 (149431500201353) box17479_12_gram36 box17479_12_gram41
private theorem box17479_12_gram35_checked : box17479_12_gram35.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box17479_12_gram35_run box17479_12_gram35_left_eq box17479_12_gram35_right_eq box17479_12_gram36_checked box17479_12_gram41_checked

private def box17479_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram34_right.bind (run row17479Orientation.signs 1 0x1053))).map Grid.toRows)
private def box17479_12_gram42_run0 : Option (Grid 12) := box17479_12_gram42_run0Rows.map Grid.ofRows
private theorem box17479_12_gram42_run0_eq : (box17479_12_gram34_right.bind (run row17479Orientation.signs 1 0x1053)) = box17479_12_gram42_run0 := by decide +kernel

private theorem box17479_12_gram42_run : box17479_12_gram34_right.bind (run row17479Orientation.signs 1 0x1053) = box17479_12_gram42_run0 :=
  box17479_12_gram42_run0_eq

def box17479_12_gram42 : Tree 12 := .close 1 0x1053
private theorem box17479_12_gram42_checked : box17479_12_gram42.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram42_run (by decide +kernel)

def box17479_12_gram34 : Tree 12 := .split 17 0x40314321425343214253432142534321425343214253432142534053605243215310 0 5 (155506239777319) box17479_12_gram35 box17479_12_gram42
private theorem box17479_12_gram34_checked : box17479_12_gram34.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram34_run box17479_12_gram34_left_eq box17479_12_gram34_right_eq box17479_12_gram35_checked box17479_12_gram42_checked

def box17479_12_gram24 : Tree 12 := .split 16 0x4251321021303210518250322130321021303210b1545182213032102185b581 0 5 (121272035210697) box17479_12_gram25 box17479_12_gram34
theorem box17479_12_gram24_checked : box17479_12_gram24.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram24_run box17479_12_gram24_left_eq box17479_12_gram24_right_eq box17479_12_gram25_checked box17479_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
