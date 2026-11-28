module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box14.Bounds

/-! # Gram checks for row 14457 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14457_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram0_right.bind (run row14457Orientation.signs 10 0xa8b7b840b0978043b0414310b1a7ba7440818490))).map Grid.toRows)
private def box14457_14_gram24_run0 : Option (Grid 12) := box14457_14_gram24_run0Rows.map Grid.ofRows
private theorem box14457_14_gram24_run0_eq : (box14457_14_gram0_right.bind (run row14457Orientation.signs 10 0xa8b7b840b0978043b0414310b1a7ba7440818490)) = box14457_14_gram24_run0 := by decide +kernel

private theorem box14457_14_gram24_run : box14457_14_gram0_right.bind (run row14457Orientation.signs 10 0xa8b7b840b0978043b0414310b1a7ba7440818490) = box14457_14_gram24_run0 :=
  box14457_14_gram24_run0_eq

private def box14457_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram24_run0 0 0 3 4 (87419147499987) false).map Grid.toRows)
private def box14457_14_gram24_left : Option (Grid 12) := box14457_14_gram24_leftRows.map Grid.ofRows
private theorem box14457_14_gram24_left_eq : splitChild? row14457Orientation.signs box14457_14_gram24_run0 0 0 3 4 (87419147499987) false = box14457_14_gram24_left := by decide +kernel

private def box14457_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram24_run0 0 0 3 4 (87419147499987) true).map Grid.toRows)
private def box14457_14_gram24_right : Option (Grid 12) := box14457_14_gram24_rightRows.map Grid.ofRows
private theorem box14457_14_gram24_right_eq : splitChild? row14457Orientation.signs box14457_14_gram24_run0 0 0 3 4 (87419147499987) true = box14457_14_gram24_right := by decide +kernel

private def box14457_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram24_left.bind (run row14457Orientation.signs 9 0x2130408132606094a1746493819374839143))).map Grid.toRows)
private def box14457_14_gram25_run0 : Option (Grid 12) := box14457_14_gram25_run0Rows.map Grid.ofRows
private theorem box14457_14_gram25_run0_eq : (box14457_14_gram24_left.bind (run row14457Orientation.signs 9 0x2130408132606094a1746493819374839143)) = box14457_14_gram25_run0 := by decide +kernel

private theorem box14457_14_gram25_run : box14457_14_gram24_left.bind (run row14457Orientation.signs 9 0x2130408132606094a1746493819374839143) = box14457_14_gram25_run0 :=
  box14457_14_gram25_run0_eq

private def box14457_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram25_run0 0 0 3 4 (75449052939311) false).map Grid.toRows)
private def box14457_14_gram25_left : Option (Grid 12) := box14457_14_gram25_leftRows.map Grid.ofRows
private theorem box14457_14_gram25_left_eq : splitChild? row14457Orientation.signs box14457_14_gram25_run0 0 0 3 4 (75449052939311) false = box14457_14_gram25_left := by decide +kernel

private def box14457_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram25_run0 0 0 3 4 (75449052939311) true).map Grid.toRows)
private def box14457_14_gram25_right : Option (Grid 12) := box14457_14_gram25_rightRows.map Grid.ofRows
private theorem box14457_14_gram25_right_eq : splitChild? row14457Orientation.signs box14457_14_gram25_run0 0 0 3 4 (75449052939311) true = box14457_14_gram25_right := by decide +kernel

private def box14457_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram25_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_14_gram26_run0 : Option (Grid 12) := box14457_14_gram26_run0Rows.map Grid.ofRows
private theorem box14457_14_gram26_run0_eq : (box14457_14_gram25_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_14_gram26_run0 := by decide +kernel

private theorem box14457_14_gram26_run : box14457_14_gram25_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_14_gram26_run0 :=
  box14457_14_gram26_run0_eq

def box14457_14_gram26 : Tree 12 := .close 1 0x7043
private theorem box14457_14_gram26_checked : box14457_14_gram26.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram26_run (by decide +kernel)

private def box14457_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram25_right.bind (run row14457Orientation.signs 9 0x42b08490b074408181939143904380434210))).map Grid.toRows)
private def box14457_14_gram27_run0 : Option (Grid 12) := box14457_14_gram27_run0Rows.map Grid.ofRows
private theorem box14457_14_gram27_run0_eq : (box14457_14_gram25_right.bind (run row14457Orientation.signs 9 0x42b08490b074408181939143904380434210)) = box14457_14_gram27_run0 := by decide +kernel

private theorem box14457_14_gram27_run : box14457_14_gram25_right.bind (run row14457Orientation.signs 9 0x42b08490b074408181939143904380434210) = box14457_14_gram27_run0 :=
  box14457_14_gram27_run0_eq

private def box14457_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram27_run0 0 0 4 7 (-94947875235684) false).map Grid.toRows)
private def box14457_14_gram27_left : Option (Grid 12) := box14457_14_gram27_leftRows.map Grid.ofRows
private theorem box14457_14_gram27_left_eq : splitChild? row14457Orientation.signs box14457_14_gram27_run0 0 0 4 7 (-94947875235684) false = box14457_14_gram27_left := by decide +kernel

private def box14457_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram27_run0 0 0 4 7 (-94947875235684) true).map Grid.toRows)
private def box14457_14_gram27_right : Option (Grid 12) := box14457_14_gram27_rightRows.map Grid.ofRows
private theorem box14457_14_gram27_right_eq : splitChild? row14457Orientation.signs box14457_14_gram27_run0 0 0 4 7 (-94947875235684) true = box14457_14_gram27_right := by decide +kernel

private def box14457_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram27_left.bind (run row14457Orientation.signs 32 0x30747043704272a1423142907240213072b992a642a6a296b28592b082903240a23092a6b285a0818240a230a1b4b9a4a394a974b174423142b0b8402130a9b7b1a7a084ba74a874b074a8713240))).map Grid.toRows)
private def box14457_14_gram28_run0 : Option (Grid 12) := box14457_14_gram28_run0Rows.map Grid.ofRows
private theorem box14457_14_gram28_run0_eq : (box14457_14_gram27_left.bind (run row14457Orientation.signs 32 0x30747043704272a1423142907240213072b992a642a6a296b28592b082903240a23092a6b285a0818240a230a1b4b9a4a394a974b174423142b0b8402130a9b7b1a7a084ba74a874b074a8713240)) = box14457_14_gram28_run0 := by decide +kernel

private def box14457_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram28_run0.bind (run row14457Orientation.signs 7 0x30747043704272a1423142907240))).map Grid.toRows)
private def box14457_14_gram28_run32 : Option (Grid 12) := box14457_14_gram28_run32Rows.map Grid.ofRows
private theorem box14457_14_gram28_run32_eq : (box14457_14_gram28_run0.bind (run row14457Orientation.signs 7 0x30747043704272a1423142907240)) = box14457_14_gram28_run32 := by decide +kernel

private theorem box14457_14_gram28_run : box14457_14_gram27_left.bind (run row14457Orientation.signs 39 0x30747043704272a1423142907240213072b992a642a6a296b28592b082903240a23092a6b285a0818240a230a1b4b9a4a394a974b174423142b0b8402130a9b7b1a7a084ba74a874b074a8713240) = box14457_14_gram28_run32 :=
  run_from_eq row14457Orientation.signs 32 7 0x30747043704272a1423142907240213072b992a642a6a296b28592b082903240a23092a6b285a0818240a230a1b4b9a4a394a974b174423142b0b8402130a9b7b1a7a084ba74a874b074a8713240 box14457_14_gram28_run0_eq (box14457_14_gram28_run32_eq)

def box14457_14_gram28 : Tree 12 := .close 39 0x30747043704272a1423142907240213072b992a642a6a296b28592b082903240a23092a6b285a0818240a230a1b4b9a4a394a974b174423142b0b8402130a9b7b1a7a084ba74a874b074a8713240
private theorem box14457_14_gram28_checked : box14457_14_gram28.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram28_run (by decide +kernel)

private def box14457_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram27_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_14_gram29_run0 : Option (Grid 12) := box14457_14_gram29_run0Rows.map Grid.ofRows
private theorem box14457_14_gram29_run0_eq : (box14457_14_gram27_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_14_gram29_run0 := by decide +kernel

private theorem box14457_14_gram29_run : box14457_14_gram27_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_14_gram29_run0 :=
  box14457_14_gram29_run0_eq

def box14457_14_gram29 : Tree 12 := .close 1 0x7043
private theorem box14457_14_gram29_checked : box14457_14_gram29.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box14457_14_gram29_run (by decide +kernel)

def box14457_14_gram27 : Tree 12 := .split 9 0x42b08490b074408181939143904380434210 4 7 (-94947875235684) box14457_14_gram28 box14457_14_gram29
private theorem box14457_14_gram27_checked : box14457_14_gram27.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box14457_14_gram27_run box14457_14_gram27_left_eq box14457_14_gram27_right_eq box14457_14_gram28_checked box14457_14_gram29_checked

def box14457_14_gram25 : Tree 12 := .split 9 0x2130408132606094a1746493819374839143 3 4 (75449052939311) box14457_14_gram26 box14457_14_gram27
private theorem box14457_14_gram25_checked : box14457_14_gram25.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box14457_14_gram25_run box14457_14_gram25_left_eq box14457_14_gram25_right_eq box14457_14_gram26_checked box14457_14_gram27_checked

private def box14457_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram24_right.bind (run row14457Orientation.signs 32 0x8193914380434081849043108193914380434081849043108193914380434081849043108193914380434081849043104081819391438043849043104031431080434031))).map Grid.toRows)
private def box14457_14_gram30_run0 : Option (Grid 12) := box14457_14_gram30_run0Rows.map Grid.ofRows
private theorem box14457_14_gram30_run0_eq : (box14457_14_gram24_right.bind (run row14457Orientation.signs 32 0x8193914380434081849043108193914380434081849043108193914380434081849043108193914380434081849043104081819391438043849043104031431080434031)) = box14457_14_gram30_run0 := by decide +kernel

private def box14457_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram30_run0.bind (run row14457Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box14457_14_gram30_run32 : Option (Grid 12) := box14457_14_gram30_run32Rows.map Grid.ofRows
private theorem box14457_14_gram30_run32_eq : (box14457_14_gram30_run0.bind (run row14457Orientation.signs 2 0x81939143)) = box14457_14_gram30_run32 := by decide +kernel

private theorem box14457_14_gram30_run : box14457_14_gram24_right.bind (run row14457Orientation.signs 34 0x8193914380434081849043108193914380434081849043108193914380434081849043108193914380434081849043104081819391438043849043104031431080434031) = box14457_14_gram30_run32 :=
  run_from_eq row14457Orientation.signs 32 2 0x8193914380434081849043108193914380434081849043108193914380434081849043108193914380434081849043104081819391438043849043104031431080434031 box14457_14_gram30_run0_eq (box14457_14_gram30_run32_eq)

private def box14457_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram30_run32 0 0 4 7 (-78559955014168) false).map Grid.toRows)
private def box14457_14_gram30_left : Option (Grid 12) := box14457_14_gram30_leftRows.map Grid.ofRows
private theorem box14457_14_gram30_left_eq : splitChild? row14457Orientation.signs box14457_14_gram30_run32 0 0 4 7 (-78559955014168) false = box14457_14_gram30_left := by decide +kernel

private def box14457_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram30_run32 0 0 4 7 (-78559955014168) true).map Grid.toRows)
private def box14457_14_gram30_right : Option (Grid 12) := box14457_14_gram30_rightRows.map Grid.ofRows
private theorem box14457_14_gram30_right_eq : splitChild? row14457Orientation.signs box14457_14_gram30_run32 0 0 4 7 (-78559955014168) true = box14457_14_gram30_right := by decide +kernel

private def box14457_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram30_left.bind (run row14457Orientation.signs 2 0x60436032))).map Grid.toRows)
private def box14457_14_gram31_run0 : Option (Grid 12) := box14457_14_gram31_run0Rows.map Grid.ofRows
private theorem box14457_14_gram31_run0_eq : (box14457_14_gram30_left.bind (run row14457Orientation.signs 2 0x60436032)) = box14457_14_gram31_run0 := by decide +kernel

private theorem box14457_14_gram31_run : box14457_14_gram30_left.bind (run row14457Orientation.signs 2 0x60436032) = box14457_14_gram31_run0 :=
  box14457_14_gram31_run0_eq

private def box14457_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram31_run0 0 0 4 7 (-91540514190826) false).map Grid.toRows)
private def box14457_14_gram31_left : Option (Grid 12) := box14457_14_gram31_leftRows.map Grid.ofRows
private theorem box14457_14_gram31_left_eq : splitChild? row14457Orientation.signs box14457_14_gram31_run0 0 0 4 7 (-91540514190826) false = box14457_14_gram31_left := by decide +kernel

private def box14457_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram31_run0 0 0 4 7 (-91540514190826) true).map Grid.toRows)
private def box14457_14_gram31_right : Option (Grid 12) := box14457_14_gram31_rightRows.map Grid.ofRows
private theorem box14457_14_gram31_right_eq : splitChild? row14457Orientation.signs box14457_14_gram31_run0 0 0 4 7 (-91540514190826) true = box14457_14_gram31_right := by decide +kernel

private def box14457_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram31_left.bind (run row14457Orientation.signs 32 0x4081423142b0849021303240408142312130324043104210a1b4b9a4a974b174b074819391438043408142b0849021304310a9b7b1a77694ba74b974a174b0748193914380434081a871849032604310))).map Grid.toRows)
private def box14457_14_gram32_run0 : Option (Grid 12) := box14457_14_gram32_run0Rows.map Grid.ofRows
private theorem box14457_14_gram32_run0_eq : (box14457_14_gram31_left.bind (run row14457Orientation.signs 32 0x4081423142b0849021303240408142312130324043104210a1b4b9a4a974b174b074819391438043408142b0849021304310a9b7b1a77694ba74b974a174b0748193914380434081a871849032604310)) = box14457_14_gram32_run0 := by decide +kernel

private def box14457_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram32_run0.bind (run row14457Orientation.signs 8 0x4081423142b084902130324040814231))).map Grid.toRows)
private def box14457_14_gram32_run32 : Option (Grid 12) := box14457_14_gram32_run32Rows.map Grid.ofRows
private theorem box14457_14_gram32_run32_eq : (box14457_14_gram32_run0.bind (run row14457Orientation.signs 8 0x4081423142b084902130324040814231)) = box14457_14_gram32_run32 := by decide +kernel

private theorem box14457_14_gram32_run : box14457_14_gram31_left.bind (run row14457Orientation.signs 40 0x4081423142b0849021303240408142312130324043104210a1b4b9a4a974b174b074819391438043408142b0849021304310a9b7b1a77694ba74b974a174b0748193914380434081a871849032604310) = box14457_14_gram32_run32 :=
  run_from_eq row14457Orientation.signs 32 8 0x4081423142b0849021303240408142312130324043104210a1b4b9a4a974b174b074819391438043408142b0849021304310a9b7b1a77694ba74b974a174b0748193914380434081a871849032604310 box14457_14_gram32_run0_eq (box14457_14_gram32_run32_eq)

private def box14457_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram32_run32 0 0 3 4 (99968521061383) false).map Grid.toRows)
private def box14457_14_gram32_left : Option (Grid 12) := box14457_14_gram32_leftRows.map Grid.ofRows
private theorem box14457_14_gram32_left_eq : splitChild? row14457Orientation.signs box14457_14_gram32_run32 0 0 3 4 (99968521061383) false = box14457_14_gram32_left := by decide +kernel

private def box14457_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram32_run32 0 0 3 4 (99968521061383) true).map Grid.toRows)
private def box14457_14_gram32_right : Option (Grid 12) := box14457_14_gram32_rightRows.map Grid.ofRows
private theorem box14457_14_gram32_right_eq : splitChild? row14457Orientation.signs box14457_14_gram32_run32 0 0 3 4 (99968521061383) true = box14457_14_gram32_right := by decide +kernel

private def box14457_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram32_left.bind (run row14457Orientation.signs 32 0x423142902130321092a642a621a6a296a29461946172643276a1423192b042b03240213072b921b992a6b285a2946194b0926432423192b042b06180b84082403240213021b992a6b285b0926032423142b0b84082403240a2302130609892a6b285b07486439043a0814081423142b0b84082403240a2302130a3946194a084a874b07484936493819391438043423140313240))).map Grid.toRows)
private def box14457_14_gram33_run0 : Option (Grid 12) := box14457_14_gram33_run0Rows.map Grid.ofRows
private theorem box14457_14_gram33_run0_eq : (box14457_14_gram32_left.bind (run row14457Orientation.signs 32 0x423142902130321092a642a621a6a296a29461946172643276a1423192b042b03240213072b921b992a6b285a2946194b0926432423192b042b06180b84082403240213021b992a6b285b0926032423142b0b84082403240a2302130609892a6b285b07486439043a0814081423142b0b84082403240a2302130a3946194a084a874b07484936493819391438043423140313240)) = box14457_14_gram33_run0 := by decide +kernel

private def box14457_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram33_run0.bind (run row14457Orientation.signs 32 0x423142902130321092a642a621a6a296a29461946172643276a1423192b042b03240213072b921b992a6b285a2946194b0926432423192b042b06180b84082403240213021b992a6b285b0926032423142b0b840))).map Grid.toRows)
private def box14457_14_gram33_run32 : Option (Grid 12) := box14457_14_gram33_run32Rows.map Grid.ofRows
private theorem box14457_14_gram33_run32_eq : (box14457_14_gram33_run0.bind (run row14457Orientation.signs 32 0x423142902130321092a642a621a6a296a29461946172643276a1423192b042b03240213072b921b992a6b285a2946194b0926432423192b042b06180b84082403240213021b992a6b285b0926032423142b0b840)) = box14457_14_gram33_run32 := by decide +kernel

private def box14457_14_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram33_run32.bind (run row14457Orientation.signs 10 0x423142902130321092a642a621a6a296a2946194))).map Grid.toRows)
private def box14457_14_gram33_run64 : Option (Grid 12) := box14457_14_gram33_run64Rows.map Grid.ofRows
private theorem box14457_14_gram33_run64_eq : (box14457_14_gram33_run32.bind (run row14457Orientation.signs 10 0x423142902130321092a642a621a6a296a2946194)) = box14457_14_gram33_run64 := by decide +kernel

private theorem box14457_14_gram33_run : box14457_14_gram32_left.bind (run row14457Orientation.signs 74 0x423142902130321092a642a621a6a296a29461946172643276a1423192b042b03240213072b921b992a6b285a2946194b0926432423192b042b06180b84082403240213021b992a6b285b0926032423142b0b84082403240a2302130609892a6b285b07486439043a0814081423142b0b84082403240a2302130a3946194a084a874b07484936493819391438043423140313240) = box14457_14_gram33_run64 :=
  run_from_eq row14457Orientation.signs 32 42 0x423142902130321092a642a621a6a296a29461946172643276a1423192b042b03240213072b921b992a6b285a2946194b0926432423192b042b06180b84082403240213021b992a6b285b0926032423142b0b84082403240a2302130609892a6b285b07486439043a0814081423142b0b84082403240a2302130a3946194a084a874b07484936493819391438043423140313240 box14457_14_gram33_run0_eq (run_from_eq row14457Orientation.signs 32 10 0x423142902130321092a642a621a6a296a29461946172643276a1423192b042b03240213072b921b992a6b285a2946194b0926432423192b042b06180b84082403240213021b992a6b285b0926032423142b0b840 box14457_14_gram33_run32_eq (box14457_14_gram33_run64_eq))

def box14457_14_gram33 : Tree 12 := .close 74 0x423142902130321092a642a621a6a296a29461946172643276a1423192b042b03240213072b921b992a6b285a2946194b0926432423192b042b06180b84082403240213021b992a6b285b0926032423142b0b84082403240a2302130609892a6b285b07486439043a0814081423142b0b84082403240a2302130a3946194a084a874b07484936493819391438043423140313240
private theorem box14457_14_gram33_checked : box14457_14_gram33.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram33_run (by decide +kernel)

private def box14457_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram32_right.bind (run row14457Orientation.signs 28 0x21909240213092a642a621a6a2966194914390436432423142b092403240a23021304310a094a37442b364a3b0439043b341423140313240))).map Grid.toRows)
private def box14457_14_gram34_run0 : Option (Grid 12) := box14457_14_gram34_run0Rows.map Grid.ofRows
private theorem box14457_14_gram34_run0_eq : (box14457_14_gram32_right.bind (run row14457Orientation.signs 28 0x21909240213092a642a621a6a2966194914390436432423142b092403240a23021304310a094a37442b364a3b0439043b341423140313240)) = box14457_14_gram34_run0 := by decide +kernel

private theorem box14457_14_gram34_run : box14457_14_gram32_right.bind (run row14457Orientation.signs 28 0x21909240213092a642a621a6a2966194914390436432423142b092403240a23021304310a094a37442b364a3b0439043b341423140313240) = box14457_14_gram34_run0 :=
  box14457_14_gram34_run0_eq

def box14457_14_gram34 : Tree 12 := .close 28 0x21909240213092a642a621a6a2966194914390436432423142b092403240a23021304310a094a37442b364a3b0439043b341423140313240
private theorem box14457_14_gram34_checked : box14457_14_gram34.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box14457_14_gram34_run (by decide +kernel)

def box14457_14_gram32 : Tree 12 := .split 40 0x4081423142b0849021303240408142312130324043104210a1b4b9a4a974b174b074819391438043408142b0849021304310a9b7b1a77694ba74b974a174b0748193914380434081a871849032604310 3 4 (99968521061383) box14457_14_gram33 box14457_14_gram34
private theorem box14457_14_gram32_checked : box14457_14_gram32.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box14457_14_gram32_run box14457_14_gram32_left_eq box14457_14_gram32_right_eq box14457_14_gram33_checked box14457_14_gram34_checked

private def box14457_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram31_right.bind (run row14457Orientation.signs 32 0x4092904240819231423142b08490b2902130321021b992a6b285a2948193423142b0b84082403240213092a6b074914380434081423142b084903240a23021304310a394a0947094b0748193914380434081b041423142b08490324043104210b9a4a974b174b074819342b02130a9b7b1a77094ba74b974a1749174b0743260))).map Grid.toRows)
private def box14457_14_gram35_run0 : Option (Grid 12) := box14457_14_gram35_run0Rows.map Grid.ofRows
private theorem box14457_14_gram35_run0_eq : (box14457_14_gram31_right.bind (run row14457Orientation.signs 32 0x4092904240819231423142b08490b2902130321021b992a6b285a2948193423142b0b84082403240213092a6b074914380434081423142b084903240a23021304310a394a0947094b0748193914380434081b041423142b08490324043104210b9a4a974b174b074819342b02130a9b7b1a77094ba74b974a1749174b0743260)) = box14457_14_gram35_run0 := by decide +kernel

private def box14457_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram35_run0.bind (run row14457Orientation.signs 32 0x4092904240819231423142b08490b2902130321021b992a6b285a2948193423142b0b84082403240213092a6b074914380434081423142b084903240a2302130))).map Grid.toRows)
private def box14457_14_gram35_run32 : Option (Grid 12) := box14457_14_gram35_run32Rows.map Grid.ofRows
private theorem box14457_14_gram35_run32_eq : (box14457_14_gram35_run0.bind (run row14457Orientation.signs 32 0x4092904240819231423142b08490b2902130321021b992a6b285a2948193423142b0b84082403240213092a6b074914380434081423142b084903240a2302130)) = box14457_14_gram35_run32 := by decide +kernel

private theorem box14457_14_gram35_run : box14457_14_gram31_right.bind (run row14457Orientation.signs 64 0x4092904240819231423142b08490b2902130321021b992a6b285a2948193423142b0b84082403240213092a6b074914380434081423142b084903240a23021304310a394a0947094b0748193914380434081b041423142b08490324043104210b9a4a974b174b074819342b02130a9b7b1a77094ba74b974a1749174b0743260) = box14457_14_gram35_run32 :=
  run_from_eq row14457Orientation.signs 32 32 0x4092904240819231423142b08490b2902130321021b992a6b285a2948193423142b0b84082403240213092a6b074914380434081423142b084903240a23021304310a394a0947094b0748193914380434081b041423142b08490324043104210b9a4a974b174b074819342b02130a9b7b1a77094ba74b974a1749174b0743260 box14457_14_gram35_run0_eq (box14457_14_gram35_run32_eq)

def box14457_14_gram35 : Tree 12 := .close 64 0x4092904240819231423142b08490b2902130321021b992a6b285a2948193423142b0b84082403240213092a6b074914380434081423142b084903240a23021304310a394a0947094b0748193914380434081b041423142b08490324043104210b9a4a974b174b074819342b02130a9b7b1a77094ba74b974a1749174b0743260
private theorem box14457_14_gram35_checked : box14457_14_gram35.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box14457_14_gram35_run (by decide +kernel)

def box14457_14_gram31 : Tree 12 := .split 2 0x60436032 4 7 (-91540514190826) box14457_14_gram32 box14457_14_gram35
private theorem box14457_14_gram31_checked : box14457_14_gram31.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box14457_14_gram31_run box14457_14_gram31_left_eq box14457_14_gram31_right_eq box14457_14_gram32_checked box14457_14_gram35_checked

private def box14457_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram30_right.bind (run row14457Orientation.signs 6 0x837474838743874184904310))).map Grid.toRows)
private def box14457_14_gram36_run0 : Option (Grid 12) := box14457_14_gram36_run0Rows.map Grid.ofRows
private theorem box14457_14_gram36_run0_eq : (box14457_14_gram30_right.bind (run row14457Orientation.signs 6 0x837474838743874184904310)) = box14457_14_gram36_run0 := by decide +kernel

private theorem box14457_14_gram36_run : box14457_14_gram30_right.bind (run row14457Orientation.signs 6 0x837474838743874184904310) = box14457_14_gram36_run0 :=
  box14457_14_gram36_run0_eq

def box14457_14_gram36 : Tree 12 := .close 6 0x837474838743874184904310
private theorem box14457_14_gram36_checked : box14457_14_gram36.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box14457_14_gram36_run (by decide +kernel)

def box14457_14_gram30 : Tree 12 := .split 34 0x8193914380434081849043108193914380434081849043108193914380434081849043108193914380434081849043104081819391438043849043104031431080434031 4 7 (-78559955014168) box14457_14_gram31 box14457_14_gram36
private theorem box14457_14_gram30_checked : box14457_14_gram30.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box14457_14_gram30_run box14457_14_gram30_left_eq box14457_14_gram30_right_eq box14457_14_gram31_checked box14457_14_gram36_checked

def box14457_14_gram24 : Tree 12 := .split 10 0xa8b7b840b0978043b0414310b1a7ba7440818490 3 4 (87419147499987) box14457_14_gram25 box14457_14_gram30
theorem box14457_14_gram24_checked : box14457_14_gram24.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_14_gram24_run box14457_14_gram24_left_eq box14457_14_gram24_right_eq box14457_14_gram25_checked box14457_14_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
