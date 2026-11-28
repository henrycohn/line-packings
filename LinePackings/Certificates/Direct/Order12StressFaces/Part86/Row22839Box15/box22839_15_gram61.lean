module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15.Bounds

/-! # Gram checks for row 22839 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_15_gram61_run : box22839_15_gram60_left.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram60_left :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram60_left

private def box22839_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram60_left 0 0 0 5 (202631117513296) false).map Grid.toRows)
private def box22839_15_gram61_left : Option (Grid 12) := box22839_15_gram61_leftRows.map Grid.ofRows
private theorem box22839_15_gram61_left_eq : splitChild? row22839Orientation.signs box22839_15_gram60_left 0 0 0 5 (202631117513296) false = box22839_15_gram61_left := by decide +kernel

private def box22839_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram60_left 0 0 0 5 (202631117513296) true).map Grid.toRows)
private def box22839_15_gram61_right : Option (Grid 12) := box22839_15_gram61_rightRows.map Grid.ofRows
private theorem box22839_15_gram61_right_eq : splitChild? row22839Orientation.signs box22839_15_gram60_left 0 0 0 5 (202631117513296) true = box22839_15_gram61_right := by decide +kernel

private def box22839_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram61_left.bind (run row22839Orientation.signs 21 0xa784b495847575326490954084303210a5878053a7436052753273514351805140518531215065405310))).map Grid.toRows)
private def box22839_15_gram62_run0 : Option (Grid 12) := box22839_15_gram62_run0Rows.map Grid.ofRows
private theorem box22839_15_gram62_run0_eq : (box22839_15_gram61_left.bind (run row22839Orientation.signs 21 0xa784b495847575326490954084303210a5878053a7436052753273514351805140518531215065405310)) = box22839_15_gram62_run0 := by decide +kernel

private theorem box22839_15_gram62_run : box22839_15_gram61_left.bind (run row22839Orientation.signs 21 0xa784b495847575326490954084303210a5878053a7436052753273514351805140518531215065405310) = box22839_15_gram62_run0 :=
  box22839_15_gram62_run0_eq

private def box22839_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram62_run0 0 0 4 5 (114802236396423) false).map Grid.toRows)
private def box22839_15_gram62_left : Option (Grid 12) := box22839_15_gram62_leftRows.map Grid.ofRows
private theorem box22839_15_gram62_left_eq : splitChild? row22839Orientation.signs box22839_15_gram62_run0 0 0 4 5 (114802236396423) false = box22839_15_gram62_left := by decide +kernel

private def box22839_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram62_run0 0 0 4 5 (114802236396423) true).map Grid.toRows)
private def box22839_15_gram62_right : Option (Grid 12) := box22839_15_gram62_rightRows.map Grid.ofRows
private theorem box22839_15_gram62_right_eq : splitChild? row22839Orientation.signs box22839_15_gram62_run0 0 0 4 5 (114802236396423) true = box22839_15_gram62_right := by decide +kernel

private def box22839_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram62_left.bind (run row22839Orientation.signs 32 0x85748543854184ba8475b8a4b8548541b4a0b46084bab8a4b854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b460b095b054a0549853b04385719540b9a6a6b5b4958475a574b35471544351405195406540))).map Grid.toRows)
private def box22839_15_gram63_run0 : Option (Grid 12) := box22839_15_gram63_run0Rows.map Grid.ofRows
private theorem box22839_15_gram63_run0_eq : (box22839_15_gram62_left.bind (run row22839Orientation.signs 32 0x85748543854184ba8475b8a4b8548541b4a0b46084bab8a4b854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b460b095b054a0549853b04385719540b9a6a6b5b4958475a574b35471544351405195406540)) = box22839_15_gram63_run0 := by decide +kernel

private def box22839_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram63_run0.bind (run row22839Orientation.signs 13 0x85748543854184ba8475b8a4b8548541b4a0b46084bab8a4b854))).map Grid.toRows)
private def box22839_15_gram63_run32 : Option (Grid 12) := box22839_15_gram63_run32Rows.map Grid.ofRows
private theorem box22839_15_gram63_run32_eq : (box22839_15_gram63_run0.bind (run row22839Orientation.signs 13 0x85748543854184ba8475b8a4b8548541b4a0b46084bab8a4b854)) = box22839_15_gram63_run32 := by decide +kernel

private theorem box22839_15_gram63_run : box22839_15_gram62_left.bind (run row22839Orientation.signs 45 0x85748543854184ba8475b8a4b8548541b4a0b46084bab8a4b854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b460b095b054a0549853b04385719540b9a6a6b5b4958475a574b35471544351405195406540) = box22839_15_gram63_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x85748543854184ba8475b8a4b8548541b4a0b46084bab8a4b854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b460b095b054a0549853b04385719540b9a6a6b5b4958475a574b35471544351405195406540 box22839_15_gram63_run0_eq (box22839_15_gram63_run32_eq)

def box22839_15_gram63 : Tree 12 := .close 45 0x85748543854184ba8475b8a4b8548541b4a0b46084bab8a4b854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b460b095b054a0549853b04385719540b9a6a6b5b4958475a574b35471544351405195406540
private theorem box22839_15_gram63_checked : box22839_15_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram63_run (by decide +kernel)

private def box22839_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram62_right.bind (run row22839Orientation.signs 32 0x548384538543854184bab8a48574b8548541b46084bab8a4b854b054b4a0b46084bab854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b4a0b460b054b460b9a6b054a0549853b0439540b4958475a574b354435140519540))).map Grid.toRows)
private def box22839_15_gram64_run0 : Option (Grid 12) := box22839_15_gram64_run0Rows.map Grid.ofRows
private theorem box22839_15_gram64_run0_eq : (box22839_15_gram62_right.bind (run row22839Orientation.signs 32 0x548384538543854184bab8a48574b8548541b46084bab8a4b854b054b4a0b46084bab854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b4a0b460b054b460b9a6b054a0549853b0439540b4958475a574b354435140519540)) = box22839_15_gram64_run0 := by decide +kernel

private def box22839_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram64_run0.bind (run row22839Orientation.signs 16 0x548384538543854184bab8a48574b8548541b46084bab8a4b854b054b4a0b460))).map Grid.toRows)
private def box22839_15_gram64_run32 : Option (Grid 12) := box22839_15_gram64_run32Rows.map Grid.ofRows
private theorem box22839_15_gram64_run32_eq : (box22839_15_gram64_run0.bind (run row22839Orientation.signs 16 0x548384538543854184bab8a48574b8548541b46084bab8a4b854b054b4a0b460)) = box22839_15_gram64_run32 := by decide +kernel

private theorem box22839_15_gram64_run : box22839_15_gram62_right.bind (run row22839Orientation.signs 48 0x548384538543854184bab8a48574b8548541b46084bab8a4b854b054b4a0b46084bab854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b4a0b460b054b460b9a6b054a0549853b0439540b4958475a574b354435140519540) = box22839_15_gram64_run32 :=
  run_from_eq row22839Orientation.signs 32 16 0x548384538543854184bab8a48574b8548541b46084bab8a4b854b054b4a0b46084bab854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b4a0b460b054b460b9a6b054a0549853b0439540b4958475a574b354435140519540 box22839_15_gram64_run0_eq (box22839_15_gram64_run32_eq)

def box22839_15_gram64 : Tree 12 := .close 48 0x548384538543854184bab8a48574b8548541b46084bab8a4b854b054b4a0b46084bab854b054b4a0b46084bab895b054b4a0b960b460b054b4a0b460b054b4a0b460b054b460b9a6b054a0549853b0439540b4958475a574b354435140519540
private theorem box22839_15_gram64_checked : box22839_15_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram64_run (by decide +kernel)

def box22839_15_gram62 : Tree 12 := .split 21 0xa784b495847575326490954084303210a5878053a7436052753273514351805140518531215065405310 4 5 (114802236396423) box22839_15_gram63 box22839_15_gram64
private theorem box22839_15_gram62_checked : box22839_15_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram62_run box22839_15_gram62_left_eq box22839_15_gram62_right_eq box22839_15_gram63_checked box22839_15_gram64_checked

private def box22839_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram61_right.bind (run row22839Orientation.signs 15 0xa587a784b3548430b9a6b495753280329540321082714351405121505310))).map Grid.toRows)
private def box22839_15_gram65_run0 : Option (Grid 12) := box22839_15_gram65_run0Rows.map Grid.ofRows
private theorem box22839_15_gram65_run0_eq : (box22839_15_gram61_right.bind (run row22839Orientation.signs 15 0xa587a784b3548430b9a6b495753280329540321082714351405121505310)) = box22839_15_gram65_run0 := by decide +kernel

private theorem box22839_15_gram65_run : box22839_15_gram61_right.bind (run row22839Orientation.signs 15 0xa587a784b3548430b9a6b495753280329540321082714351405121505310) = box22839_15_gram65_run0 :=
  box22839_15_gram65_run0_eq

private def box22839_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram65_run0 0 0 4 5 (114802236396423) false).map Grid.toRows)
private def box22839_15_gram65_left : Option (Grid 12) := box22839_15_gram65_leftRows.map Grid.ofRows
private theorem box22839_15_gram65_left_eq : splitChild? row22839Orientation.signs box22839_15_gram65_run0 0 0 4 5 (114802236396423) false = box22839_15_gram65_left := by decide +kernel

private def box22839_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram65_run0 0 0 4 5 (114802236396423) true).map Grid.toRows)
private def box22839_15_gram65_right : Option (Grid 12) := box22839_15_gram65_rightRows.map Grid.ofRows
private theorem box22839_15_gram65_right_eq : splitChild? row22839Orientation.signs box22839_15_gram65_run0 0 0 4 5 (114802236396423) true = box22839_15_gram65_right := by decide +kernel

private def box22839_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram65_left.bind (run row22839Orientation.signs 8 0xb960a574b054b460b054a743b0434351))).map Grid.toRows)
private def box22839_15_gram66_run0 : Option (Grid 12) := box22839_15_gram66_run0Rows.map Grid.ofRows
private theorem box22839_15_gram66_run0_eq : (box22839_15_gram65_left.bind (run row22839Orientation.signs 8 0xb960a574b054b460b054a743b0434351)) = box22839_15_gram66_run0 := by decide +kernel

private theorem box22839_15_gram66_run : box22839_15_gram65_left.bind (run row22839Orientation.signs 8 0xb960a574b054b460b054a743b0434351) = box22839_15_gram66_run0 :=
  box22839_15_gram66_run0_eq

private def box22839_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram66_run0 0 0 0 5 (206164987581367) false).map Grid.toRows)
private def box22839_15_gram66_left : Option (Grid 12) := box22839_15_gram66_leftRows.map Grid.ofRows
private theorem box22839_15_gram66_left_eq : splitChild? row22839Orientation.signs box22839_15_gram66_run0 0 0 0 5 (206164987581367) false = box22839_15_gram66_left := by decide +kernel

private def box22839_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram66_run0 0 0 0 5 (206164987581367) true).map Grid.toRows)
private def box22839_15_gram66_right : Option (Grid 12) := box22839_15_gram66_rightRows.map Grid.ofRows
private theorem box22839_15_gram66_right_eq : splitChild? row22839Orientation.signs box22839_15_gram66_run0 0 0 0 5 (206164987581367) true = box22839_15_gram66_right := by decide +kernel

private def box22839_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram66_left.bind (run row22839Orientation.signs 32 0x8043803184ba81bab8a4b854b154a1548541b4a0b46084baa5b9b895a5b4b8a4b054a054985385328271b4a0b960b46084bab8958475a974a574a7547154b054a0547532b4a06490b960b46095403210b095a5749754b054a05498539543904360528532753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_15_gram67_run0 : Option (Grid 12) := box22839_15_gram67_run0Rows.map Grid.ofRows
private theorem box22839_15_gram67_run0_eq : (box22839_15_gram66_left.bind (run row22839Orientation.signs 32 0x8043803184ba81bab8a4b854b154a1548541b4a0b46084baa5b9b895a5b4b8a4b054a054985385328271b4a0b960b46084bab8958475a974a574a7547154b054a0547532b4a06490b960b46095403210b095a5749754b054a05498539543904360528532753273514351405185313250215065405310)) = box22839_15_gram67_run0 := by decide +kernel

private def box22839_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram67_run0.bind (run row22839Orientation.signs 27 0x8043803184ba81bab8a4b854b154a1548541b4a0b46084baa5b9b895a5b4b8a4b054a054985385328271b4a0b960b46084bab8958475))).map Grid.toRows)
private def box22839_15_gram67_run32 : Option (Grid 12) := box22839_15_gram67_run32Rows.map Grid.ofRows
private theorem box22839_15_gram67_run32_eq : (box22839_15_gram67_run0.bind (run row22839Orientation.signs 27 0x8043803184ba81bab8a4b854b154a1548541b4a0b46084baa5b9b895a5b4b8a4b054a054985385328271b4a0b960b46084bab8958475)) = box22839_15_gram67_run32 := by decide +kernel

private theorem box22839_15_gram67_run : box22839_15_gram66_left.bind (run row22839Orientation.signs 59 0x8043803184ba81bab8a4b854b154a1548541b4a0b46084baa5b9b895a5b4b8a4b054a054985385328271b4a0b960b46084bab8958475a974a574a7547154b054a0547532b4a06490b960b46095403210b095a5749754b054a05498539543904360528532753273514351405185313250215065405310) = box22839_15_gram67_run32 :=
  run_from_eq row22839Orientation.signs 32 27 0x8043803184ba81bab8a4b854b154a1548541b4a0b46084baa5b9b895a5b4b8a4b054a054985385328271b4a0b960b46084bab8958475a974a574a7547154b054a0547532b4a06490b960b46095403210b095a5749754b054a05498539543904360528532753273514351405185313250215065405310 box22839_15_gram67_run0_eq (box22839_15_gram67_run32_eq)

def box22839_15_gram67 : Tree 12 := .close 59 0x8043803184ba81bab8a4b854b154a1548541b4a0b46084baa5b9b895a5b4b8a4b054a054985385328271b4a0b960b46084bab8958475a974a574a7547154b054a0547532b4a06490b960b46095403210b095a5749754b054a05498539543904360528532753273514351405185313250215065405310
private theorem box22839_15_gram67_checked : box22839_15_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram67_run (by decide +kernel)

private def box22839_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram66_right.bind (run row22839Orientation.signs 32 0x843184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4b054a054b4a0b960b46084bab895a974a574a7549754b054a05498538453853275328271b4a06490b4603210b095a5747154a05495439043753243514051325021505310))).map Grid.toRows)
private def box22839_15_gram68_run0 : Option (Grid 12) := box22839_15_gram68_run0Rows.map Grid.ofRows
private theorem box22839_15_gram68_run0_eq : (box22839_15_gram66_right.bind (run row22839Orientation.signs 32 0x843184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4b054a054b4a0b960b46084bab895a974a574a7549754b054a05498538453853275328271b4a06490b4603210b095a5747154a05495439043753243514051325021505310)) = box22839_15_gram68_run0 := by decide +kernel

private def box22839_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram68_run0.bind (run row22839Orientation.signs 18 0x843184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4b054a054))).map Grid.toRows)
private def box22839_15_gram68_run32 : Option (Grid 12) := box22839_15_gram68_run32Rows.map Grid.ofRows
private theorem box22839_15_gram68_run32_eq : (box22839_15_gram68_run0.bind (run row22839Orientation.signs 18 0x843184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4b054a054)) = box22839_15_gram68_run32 := by decide +kernel

private theorem box22839_15_gram68_run : box22839_15_gram66_right.bind (run row22839Orientation.signs 50 0x843184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4b054a054b4a0b960b46084bab895a974a574a7549754b054a05498538453853275328271b4a06490b4603210b095a5747154a05495439043753243514051325021505310) = box22839_15_gram68_run32 :=
  run_from_eq row22839Orientation.signs 32 18 0x843184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4b054a054b4a0b960b46084bab895a974a574a7549754b054a05498538453853275328271b4a06490b4603210b095a5747154a05495439043753243514051325021505310 box22839_15_gram68_run0_eq (box22839_15_gram68_run32_eq)

def box22839_15_gram68 : Tree 12 := .close 50 0x843184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4b054a054b4a0b960b46084bab895a974a574a7549754b054a05498538453853275328271b4a06490b4603210b095a5747154a05495439043753243514051325021505310
private theorem box22839_15_gram68_checked : box22839_15_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram68_run (by decide +kernel)

def box22839_15_gram66 : Tree 12 := .split 8 0xb960a574b054b460b054a743b0434351 0 5 (206164987581367) box22839_15_gram67 box22839_15_gram68
private theorem box22839_15_gram66_checked : box22839_15_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram66_run box22839_15_gram66_left_eq box22839_15_gram66_right_eq box22839_15_gram67_checked box22839_15_gram68_checked

private def box22839_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram65_right.bind (run row22839Orientation.signs 22 0xa574a587a78484bab895b960b460b054b460b095985385716490b96084757154b0549543b043904343514051))).map Grid.toRows)
private def box22839_15_gram69_run0 : Option (Grid 12) := box22839_15_gram69_run0Rows.map Grid.ofRows
private theorem box22839_15_gram69_run0_eq : (box22839_15_gram65_right.bind (run row22839Orientation.signs 22 0xa574a587a78484bab895b960b460b054b460b095985385716490b96084757154b0549543b043904343514051)) = box22839_15_gram69_run0 := by decide +kernel

private theorem box22839_15_gram69_run : box22839_15_gram65_right.bind (run row22839Orientation.signs 22 0xa574a587a78484bab895b960b460b054b460b095985385716490b96084757154b0549543b043904343514051) = box22839_15_gram69_run0 :=
  box22839_15_gram69_run0_eq

private def box22839_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram69_run0 0 0 0 5 (206164987581367) false).map Grid.toRows)
private def box22839_15_gram69_left : Option (Grid 12) := box22839_15_gram69_leftRows.map Grid.ofRows
private theorem box22839_15_gram69_left_eq : splitChild? row22839Orientation.signs box22839_15_gram69_run0 0 0 0 5 (206164987581367) false = box22839_15_gram69_left := by decide +kernel

private def box22839_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram69_run0 0 0 0 5 (206164987581367) true).map Grid.toRows)
private def box22839_15_gram69_right : Option (Grid 12) := box22839_15_gram69_rightRows.map Grid.ofRows
private theorem box22839_15_gram69_right_eq : splitChild? row22839Orientation.signs box22839_15_gram69_run0 0 0 0 5 (206164987581367) true = box22839_15_gram69_right := by decide +kernel

private def box22839_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram69_left.bind (run row22839Orientation.signs 32 0x825385438243854184bab8a4b8548541b4a0b46084bab895b8a4b054b4a0b960b4608430b0549853805385328271b4a0b460b054a054b4a06490b46042509540321084bab895b095a574b054a0549543904360527532735143514051853132502150954065405310))).map Grid.toRows)
private def box22839_15_gram70_run0 : Option (Grid 12) := box22839_15_gram70_run0Rows.map Grid.ofRows
private theorem box22839_15_gram70_run0_eq : (box22839_15_gram69_left.bind (run row22839Orientation.signs 32 0x825385438243854184bab8a4b8548541b4a0b46084bab895b8a4b054b4a0b960b4608430b0549853805385328271b4a0b460b054a054b4a06490b46042509540321084bab895b095a574b054a0549543904360527532735143514051853132502150954065405310)) = box22839_15_gram70_run0 := by decide +kernel

private def box22839_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram70_run0.bind (run row22839Orientation.signs 20 0x825385438243854184bab8a4b8548541b4a0b46084bab895b8a4b054b4a0b960b4608430b0549853))).map Grid.toRows)
private def box22839_15_gram70_run32 : Option (Grid 12) := box22839_15_gram70_run32Rows.map Grid.ofRows
private theorem box22839_15_gram70_run32_eq : (box22839_15_gram70_run0.bind (run row22839Orientation.signs 20 0x825385438243854184bab8a4b8548541b4a0b46084bab895b8a4b054b4a0b960b4608430b0549853)) = box22839_15_gram70_run32 := by decide +kernel

private theorem box22839_15_gram70_run : box22839_15_gram69_left.bind (run row22839Orientation.signs 52 0x825385438243854184bab8a4b8548541b4a0b46084bab895b8a4b054b4a0b960b4608430b0549853805385328271b4a0b460b054a054b4a06490b46042509540321084bab895b095a574b054a0549543904360527532735143514051853132502150954065405310) = box22839_15_gram70_run32 :=
  run_from_eq row22839Orientation.signs 32 20 0x825385438243854184bab8a4b8548541b4a0b46084bab895b8a4b054b4a0b960b4608430b0549853805385328271b4a0b460b054a054b4a06490b46042509540321084bab895b095a574b054a0549543904360527532735143514051853132502150954065405310 box22839_15_gram70_run0_eq (box22839_15_gram70_run32_eq)

def box22839_15_gram70 : Tree 12 := .close 52 0x825385438243854184bab8a4b8548541b4a0b46084bab895b8a4b054b4a0b960b4608430b0549853805385328271b4a0b460b054a054b4a06490b46042509540321084bab895b095a574b054a0549543904360527532735143514051853132502150954065405310
private theorem box22839_15_gram70_checked : box22839_15_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box22839_15_gram70_run (by decide +kernel)

private def box22839_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram69_right.bind (run row22839Orientation.signs 32 0x8253854382438271854184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4a9748574b054b4a0b960b46084bab895a784b054b4a0b960b46084bab895b054a0549853425385328271b4a06490b960b4603210b095a5749754b054a05495439043753243514051325021505310))).map Grid.toRows)
private def box22839_15_gram71_run0 : Option (Grid 12) := box22839_15_gram71_run0Rows.map Grid.ofRows
private theorem box22839_15_gram71_run0_eq : (box22839_15_gram69_right.bind (run row22839Orientation.signs 32 0x8253854382438271854184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4a9748574b054b4a0b960b46084bab895a784b054b4a0b960b46084bab895b054a0549853425385328271b4a06490b960b4603210b095a5749754b054a05495439043753243514051325021505310)) = box22839_15_gram71_run0 := by decide +kernel

private def box22839_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram71_run0.bind (run row22839Orientation.signs 27 0x8253854382438271854184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4a9748574b054b4a0b960b46084ba))).map Grid.toRows)
private def box22839_15_gram71_run32 : Option (Grid 12) := box22839_15_gram71_run32Rows.map Grid.ofRows
private theorem box22839_15_gram71_run32_eq : (box22839_15_gram71_run0.bind (run row22839Orientation.signs 27 0x8253854382438271854184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4a9748574b054b4a0b960b46084ba)) = box22839_15_gram71_run32 := by decide +kernel

private theorem box22839_15_gram71_run : box22839_15_gram69_right.bind (run row22839Orientation.signs 59 0x8253854382438271854184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4a9748574b054b4a0b960b46084bab895a784b054b4a0b960b46084bab895b054a0549853425385328271b4a06490b960b4603210b095a5749754b054a05495439043753243514051325021505310) = box22839_15_gram71_run32 :=
  run_from_eq row22839Orientation.signs 32 27 0x8253854382438271854184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4a9748574b054b4a0b960b46084bab895a784b054b4a0b960b46084bab895b054a0549853425385328271b4a06490b960b4603210b095a5749754b054a05495439043753243514051325021505310 box22839_15_gram71_run0_eq (box22839_15_gram71_run32_eq)

def box22839_15_gram71 : Tree 12 := .close 59 0x8253854382438271854184ba81bab8a4b854b154a15484538541b4a0b46084baa5b9b895a5b4b8a4a9748574b054b4a0b960b46084bab895a784b054b4a0b960b46084bab895b054a0549853425385328271b4a06490b960b4603210b095a5749754b054a05495439043753243514051325021505310
private theorem box22839_15_gram71_checked : box22839_15_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box22839_15_gram71_run (by decide +kernel)

def box22839_15_gram69 : Tree 12 := .split 22 0xa574a587a78484bab895b960b460b054b460b095985385716490b96084757154b0549543b043904343514051 0 5 (206164987581367) box22839_15_gram70 box22839_15_gram71
private theorem box22839_15_gram69_checked : box22839_15_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram69_run box22839_15_gram69_left_eq box22839_15_gram69_right_eq box22839_15_gram70_checked box22839_15_gram71_checked

def box22839_15_gram65 : Tree 12 := .split 15 0xa587a784b3548430b9a6b495753280329540321082714351405121505310 4 5 (114802236396423) box22839_15_gram66 box22839_15_gram69
private theorem box22839_15_gram65_checked : box22839_15_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box22839_15_gram65_run box22839_15_gram65_left_eq box22839_15_gram65_right_eq box22839_15_gram66_checked box22839_15_gram69_checked

def box22839_15_gram61 : Tree 12 := .split 0 0x0 0 5 (202631117513296) box22839_15_gram62 box22839_15_gram65
theorem box22839_15_gram61_checked : box22839_15_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box22839_15_gram61_run box22839_15_gram61_left_eq box22839_15_gram61_right_eq box22839_15_gram62_checked box22839_15_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
