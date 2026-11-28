module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box08.Bounds

/-! # Gram checks for row 23860 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram0_right.bind (run row23860Orientation.signs 14 0x32102153213032102153502121303210215321303210215321303210))).map Grid.toRows)
private def box23860_8_gram34_run0 : Option (Grid 12) := box23860_8_gram34_run0Rows.map Grid.ofRows
private theorem box23860_8_gram34_run0_eq : (box23860_8_gram0_right.bind (run row23860Orientation.signs 14 0x32102153213032102153502121303210215321303210215321303210)) = box23860_8_gram34_run0 := by decide +kernel

private theorem box23860_8_gram34_run : box23860_8_gram0_right.bind (run row23860Orientation.signs 14 0x32102153213032102153502121303210215321303210215321303210) = box23860_8_gram34_run0 :=
  box23860_8_gram34_run0_eq

private def box23860_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram34_run0 0 0 1 11 (158563993521760) false).map Grid.toRows)
private def box23860_8_gram34_left : Option (Grid 12) := box23860_8_gram34_leftRows.map Grid.ofRows
private theorem box23860_8_gram34_left_eq : splitChild? row23860Orientation.signs box23860_8_gram34_run0 0 0 1 11 (158563993521760) false = box23860_8_gram34_left := by decide +kernel

private def box23860_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram34_run0 0 0 1 11 (158563993521760) true).map Grid.toRows)
private def box23860_8_gram34_right : Option (Grid 12) := box23860_8_gram34_rightRows.map Grid.ofRows
private theorem box23860_8_gram34_right_eq : splitChild? row23860Orientation.signs box23860_8_gram34_run0 0 0 1 11 (158563993521760) true = box23860_8_gram34_right := by decide +kernel

private def box23860_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram34_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_8_gram35_run0 : Option (Grid 12) := box23860_8_gram35_run0Rows.map Grid.ofRows
private theorem box23860_8_gram35_run0_eq : (box23860_8_gram34_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_8_gram35_run0 := by decide +kernel

private theorem box23860_8_gram35_run : box23860_8_gram34_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_8_gram35_run0 :=
  box23860_8_gram35_run0_eq

private def box23860_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram35_run0 0 0 0 5 (164205840361319) false).map Grid.toRows)
private def box23860_8_gram35_left : Option (Grid 12) := box23860_8_gram35_leftRows.map Grid.ofRows
private theorem box23860_8_gram35_left_eq : splitChild? row23860Orientation.signs box23860_8_gram35_run0 0 0 0 5 (164205840361319) false = box23860_8_gram35_left := by decide +kernel

private def box23860_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram35_run0 0 0 0 5 (164205840361319) true).map Grid.toRows)
private def box23860_8_gram35_right : Option (Grid 12) := box23860_8_gram35_rightRows.map Grid.ofRows
private theorem box23860_8_gram35_right_eq : splitChild? row23860Orientation.signs box23860_8_gram35_run0 0 0 0 5 (164205840361319) true = box23860_8_gram35_right := by decide +kernel

private def box23860_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram35_left.bind (run row23860Orientation.signs 31 0x94a797a497537532956094609540654074205310421073859562753240519231502154604260916021305310321061b57053605240515021546021506540))).map Grid.toRows)
private def box23860_8_gram36_run0 : Option (Grid 12) := box23860_8_gram36_run0Rows.map Grid.ofRows
private theorem box23860_8_gram36_run0_eq : (box23860_8_gram35_left.bind (run row23860Orientation.signs 31 0x94a797a497537532956094609540654074205310421073859562753240519231502154604260916021305310321061b57053605240515021546021506540)) = box23860_8_gram36_run0 := by decide +kernel

private theorem box23860_8_gram36_run : box23860_8_gram35_left.bind (run row23860Orientation.signs 31 0x94a797a497537532956094609540654074205310421073859562753240519231502154604260916021305310321061b57053605240515021546021506540) = box23860_8_gram36_run0 :=
  box23860_8_gram36_run0_eq

def box23860_8_gram36 : Tree 12 := .close 31 0x94a797a497537532956094609540654074205310421073859562753240519231502154604260916021305310321061b57053605240515021546021506540
private theorem box23860_8_gram36_checked : box23860_8_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram36_run (by decide +kernel)

private def box23860_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram35_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_8_gram37_run0 : Option (Grid 12) := box23860_8_gram37_run0Rows.map Grid.ofRows
private theorem box23860_8_gram37_run0_eq : (box23860_8_gram35_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_8_gram37_run0 := by decide +kernel

private theorem box23860_8_gram37_run : box23860_8_gram35_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_8_gram37_run0 :=
  box23860_8_gram37_run0_eq

private def box23860_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram37_run0 0 0 1 11 (135120817922785) false).map Grid.toRows)
private def box23860_8_gram37_left : Option (Grid 12) := box23860_8_gram37_leftRows.map Grid.ofRows
private theorem box23860_8_gram37_left_eq : splitChild? row23860Orientation.signs box23860_8_gram37_run0 0 0 1 11 (135120817922785) false = box23860_8_gram37_left := by decide +kernel

private def box23860_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram37_run0 0 0 1 11 (135120817922785) true).map Grid.toRows)
private def box23860_8_gram37_right : Option (Grid 12) := box23860_8_gram37_rightRows.map Grid.ofRows
private theorem box23860_8_gram37_right_eq : splitChild? row23860Orientation.signs box23860_8_gram37_run0 0 0 1 11 (135120817922785) true = box23860_8_gram37_right := by decide +kernel

private def box23860_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram37_left.bind (run row23860Orientation.signs 5 0x61b542514051654054b1))).map Grid.toRows)
private def box23860_8_gram38_run0 : Option (Grid 12) := box23860_8_gram38_run0Rows.map Grid.ofRows
private theorem box23860_8_gram38_run0_eq : (box23860_8_gram37_left.bind (run row23860Orientation.signs 5 0x61b542514051654054b1)) = box23860_8_gram38_run0 := by decide +kernel

private theorem box23860_8_gram38_run : box23860_8_gram37_left.bind (run row23860Orientation.signs 5 0x61b542514051654054b1) = box23860_8_gram38_run0 :=
  box23860_8_gram38_run0_eq

private def box23860_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram38_run0 0 0 0 5 (184828092540515) false).map Grid.toRows)
private def box23860_8_gram38_left : Option (Grid 12) := box23860_8_gram38_leftRows.map Grid.ofRows
private theorem box23860_8_gram38_left_eq : splitChild? row23860Orientation.signs box23860_8_gram38_run0 0 0 0 5 (184828092540515) false = box23860_8_gram38_left := by decide +kernel

private def box23860_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram38_run0 0 0 0 5 (184828092540515) true).map Grid.toRows)
private def box23860_8_gram38_right : Option (Grid 12) := box23860_8_gram38_rightRows.map Grid.ofRows
private theorem box23860_8_gram38_right_eq : splitChild? row23860Orientation.signs box23860_8_gram38_run0 0 0 0 5 (184828092540515) true = box23860_8_gram38_right := by decide +kernel

private def box23860_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram38_left.bind (run row23860Orientation.signs 27 0x21303210738521537532946092604260213032107385215395626052753265402130321073852153605275324351b051405165405310))).map Grid.toRows)
private def box23860_8_gram39_run0 : Option (Grid 12) := box23860_8_gram39_run0Rows.map Grid.ofRows
private theorem box23860_8_gram39_run0_eq : (box23860_8_gram38_left.bind (run row23860Orientation.signs 27 0x21303210738521537532946092604260213032107385215395626052753265402130321073852153605275324351b051405165405310)) = box23860_8_gram39_run0 := by decide +kernel

private theorem box23860_8_gram39_run : box23860_8_gram38_left.bind (run row23860Orientation.signs 27 0x21303210738521537532946092604260213032107385215395626052753265402130321073852153605275324351b051405165405310) = box23860_8_gram39_run0 :=
  box23860_8_gram39_run0_eq

private def box23860_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram39_run0 0 0 1 11 (123399230123297) false).map Grid.toRows)
private def box23860_8_gram39_left : Option (Grid 12) := box23860_8_gram39_leftRows.map Grid.ofRows
private theorem box23860_8_gram39_left_eq : splitChild? row23860Orientation.signs box23860_8_gram39_run0 0 0 1 11 (123399230123297) false = box23860_8_gram39_left := by decide +kernel

private def box23860_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram39_run0 0 0 1 11 (123399230123297) true).map Grid.toRows)
private def box23860_8_gram39_right : Option (Grid 12) := box23860_8_gram39_rightRows.map Grid.ofRows
private theorem box23860_8_gram39_right_eq : splitChild? row23860Orientation.signs box23860_8_gram39_run0 0 0 1 11 (123399230123297) true = box23860_8_gram39_right := by decide +kernel

private def box23860_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram39_left.bind (run row23860Orientation.signs 32 0x94a797a4975394609540742074a994a795b6738597a497539562605275324251405194b064b092b0b960954065407420738542537053753254b1b261b251b051432121303210))).map Grid.toRows)
private def box23860_8_gram40_run0 : Option (Grid 12) := box23860_8_gram40_run0Rows.map Grid.ofRows
private theorem box23860_8_gram40_run0_eq : (box23860_8_gram39_left.bind (run row23860Orientation.signs 32 0x94a797a4975394609540742074a994a795b6738597a497539562605275324251405194b064b092b0b960954065407420738542537053753254b1b261b251b051432121303210)) = box23860_8_gram40_run0 := by decide +kernel

private def box23860_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram40_run0.bind (run row23860Orientation.signs 3 0x94a797a49753))).map Grid.toRows)
private def box23860_8_gram40_run32 : Option (Grid 12) := box23860_8_gram40_run32Rows.map Grid.ofRows
private theorem box23860_8_gram40_run32_eq : (box23860_8_gram40_run0.bind (run row23860Orientation.signs 3 0x94a797a49753)) = box23860_8_gram40_run32 := by decide +kernel

private theorem box23860_8_gram40_run : box23860_8_gram39_left.bind (run row23860Orientation.signs 35 0x94a797a4975394609540742074a994a795b6738597a497539562605275324251405194b064b092b0b960954065407420738542537053753254b1b261b251b051432121303210) = box23860_8_gram40_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x94a797a4975394609540742074a994a795b6738597a497539562605275324251405194b064b092b0b960954065407420738542537053753254b1b261b251b051432121303210 box23860_8_gram40_run0_eq (box23860_8_gram40_run32_eq)

def box23860_8_gram40 : Tree 12 := .close 35 0x94a797a4975394609540742074a994a795b6738597a497539562605275324251405194b064b092b0b960954065407420738542537053753254b1b261b251b051432121303210
private theorem box23860_8_gram40_checked : box23860_8_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram40_run (by decide +kernel)

private def box23860_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram39_right.bind (run row23860Orientation.signs 25 0x94a797a49753956275327432425153419231432194b092b091b021b0b96091609540b210321021b554b1b261b061b05161b0))).map Grid.toRows)
private def box23860_8_gram41_run0 : Option (Grid 12) := box23860_8_gram41_run0Rows.map Grid.ofRows
private theorem box23860_8_gram41_run0_eq : (box23860_8_gram39_right.bind (run row23860Orientation.signs 25 0x94a797a49753956275327432425153419231432194b092b091b021b0b96091609540b210321021b554b1b261b061b05161b0)) = box23860_8_gram41_run0 := by decide +kernel

private theorem box23860_8_gram41_run : box23860_8_gram39_right.bind (run row23860Orientation.signs 25 0x94a797a49753956275327432425153419231432194b092b091b021b0b96091609540b210321021b554b1b261b061b05161b0) = box23860_8_gram41_run0 :=
  box23860_8_gram41_run0_eq

def box23860_8_gram41 : Tree 12 := .close 25 0x94a797a49753956275327432425153419231432194b092b091b021b0b96091609540b210321021b554b1b261b061b05161b0
private theorem box23860_8_gram41_checked : box23860_8_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram41_run (by decide +kernel)

def box23860_8_gram39 : Tree 12 := .split 27 0x21303210738521537532946092604260213032107385215395626052753265402130321073852153605275324351b051405165405310 1 11 (123399230123297) box23860_8_gram40 box23860_8_gram41
private theorem box23860_8_gram39_checked : box23860_8_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram39_run box23860_8_gram39_left_eq box23860_8_gram39_right_eq box23860_8_gram40_checked box23860_8_gram41_checked

private def box23860_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram38_right.bind (run row23860Orientation.signs 7 0x3210215332107385215321505310))).map Grid.toRows)
private def box23860_8_gram42_run0 : Option (Grid 12) := box23860_8_gram42_run0Rows.map Grid.ofRows
private theorem box23860_8_gram42_run0_eq : (box23860_8_gram38_right.bind (run row23860Orientation.signs 7 0x3210215332107385215321505310)) = box23860_8_gram42_run0 := by decide +kernel

private theorem box23860_8_gram42_run : box23860_8_gram38_right.bind (run row23860Orientation.signs 7 0x3210215332107385215321505310) = box23860_8_gram42_run0 :=
  box23860_8_gram42_run0_eq

private def box23860_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram42_run0 0 0 1 11 (123399230123297) false).map Grid.toRows)
private def box23860_8_gram42_left : Option (Grid 12) := box23860_8_gram42_leftRows.map Grid.ofRows
private theorem box23860_8_gram42_left_eq : splitChild? row23860Orientation.signs box23860_8_gram42_run0 0 0 1 11 (123399230123297) false = box23860_8_gram42_left := by decide +kernel

private def box23860_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram42_run0 0 0 1 11 (123399230123297) true).map Grid.toRows)
private def box23860_8_gram42_right : Option (Grid 12) := box23860_8_gram42_rightRows.map Grid.ofRows
private theorem box23860_8_gram42_right_eq : splitChild? row23860Orientation.signs box23860_8_gram42_run0 0 0 1 11 (123399230123297) true = box23860_8_gram42_right := by decide +kernel

private def box23860_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram42_left.bind (run row23860Orientation.signs 10 0xa243a39494b0425343514051a541b96054b1b051))).map Grid.toRows)
private def box23860_8_gram43_run0 : Option (Grid 12) := box23860_8_gram43_run0Rows.map Grid.ofRows
private theorem box23860_8_gram43_run0_eq : (box23860_8_gram42_left.bind (run row23860Orientation.signs 10 0xa243a39494b0425343514051a541b96054b1b051)) = box23860_8_gram43_run0 := by decide +kernel

private theorem box23860_8_gram43_run : box23860_8_gram42_left.bind (run row23860Orientation.signs 10 0xa243a39494b0425343514051a541b96054b1b051) = box23860_8_gram43_run0 :=
  box23860_8_gram43_run0_eq

private def box23860_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram43_run0 0 0 0 5 (195139218630113) false).map Grid.toRows)
private def box23860_8_gram43_left : Option (Grid 12) := box23860_8_gram43_leftRows.map Grid.ofRows
private theorem box23860_8_gram43_left_eq : splitChild? row23860Orientation.signs box23860_8_gram43_run0 0 0 0 5 (195139218630113) false = box23860_8_gram43_left := by decide +kernel

private def box23860_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram43_run0 0 0 0 5 (195139218630113) true).map Grid.toRows)
private def box23860_8_gram43_right : Option (Grid 12) := box23860_8_gram43_rightRows.map Grid.ofRows
private theorem box23860_8_gram43_right_eq : splitChild? row23860Orientation.signs box23860_8_gram43_run0 0 0 0 5 (195139218630113) true = box23860_8_gram43_right := by decide +kernel

private def box23860_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram43_left.bind (run row23860Orientation.signs 23 0xa753a543a5327532a3b9b960ba4032107385a375a054a543a072605275327032b3514351b0514051325021505310))).map Grid.toRows)
private def box23860_8_gram44_run0 : Option (Grid 12) := box23860_8_gram44_run0Rows.map Grid.ofRows
private theorem box23860_8_gram44_run0_eq : (box23860_8_gram43_left.bind (run row23860Orientation.signs 23 0xa753a543a5327532a3b9b960ba4032107385a375a054a543a072605275327032b3514351b0514051325021505310)) = box23860_8_gram44_run0 := by decide +kernel

private theorem box23860_8_gram44_run : box23860_8_gram43_left.bind (run row23860Orientation.signs 23 0xa753a543a5327532a3b9b960ba4032107385a375a054a543a072605275327032b3514351b0514051325021505310) = box23860_8_gram44_run0 :=
  box23860_8_gram44_run0_eq

def box23860_8_gram44 : Tree 12 := .close 23 0xa753a543a5327532a3b9b960ba4032107385a375a054a543a072605275327032b3514351b0514051325021505310
private theorem box23860_8_gram44_checked : box23860_8_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram44_run (by decide +kernel)

private def box23860_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram43_right.bind (run row23860Orientation.signs 26 0x75a3a543a5323210a3b97385a3752153a543a2437532b960ba403210a394a0542153a543a0727032b3514351b051325021505310))).map Grid.toRows)
private def box23860_8_gram45_run0 : Option (Grid 12) := box23860_8_gram45_run0Rows.map Grid.ofRows
private theorem box23860_8_gram45_run0_eq : (box23860_8_gram43_right.bind (run row23860Orientation.signs 26 0x75a3a543a5323210a3b97385a3752153a543a2437532b960ba403210a394a0542153a543a0727032b3514351b051325021505310)) = box23860_8_gram45_run0 := by decide +kernel

private theorem box23860_8_gram45_run : box23860_8_gram43_right.bind (run row23860Orientation.signs 26 0x75a3a543a5323210a3b97385a3752153a543a2437532b960ba403210a394a0542153a543a0727032b3514351b051325021505310) = box23860_8_gram45_run0 :=
  box23860_8_gram45_run0_eq

def box23860_8_gram45 : Tree 12 := .close 26 0x75a3a543a5323210a3b97385a3752153a543a2437532b960ba403210a394a0542153a543a0727032b3514351b051325021505310
private theorem box23860_8_gram45_checked : box23860_8_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram45_run (by decide +kernel)

def box23860_8_gram43 : Tree 12 := .split 10 0xa243a39494b0425343514051a541b96054b1b051 0 5 (195139218630113) box23860_8_gram44 box23860_8_gram45
private theorem box23860_8_gram43_checked : box23860_8_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram43_run box23860_8_gram43_left_eq box23860_8_gram43_right_eq box23860_8_gram44_checked box23860_8_gram45_checked

private def box23860_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram42_right.bind (run row23860Orientation.signs 32 0x73a5738575a3a543a372a532a540a340a240a3b9a0b942a7738590a4a0727532ba407420a243a0727032321021b57385a39442532153a2437532b261a04194b0321021b5a3944253b26142614351405194b061b0b960321061b521b5a1b454b1b261b351b051))).map Grid.toRows)
private def box23860_8_gram46_run0 : Option (Grid 12) := box23860_8_gram46_run0Rows.map Grid.ofRows
private theorem box23860_8_gram46_run0_eq : (box23860_8_gram42_right.bind (run row23860Orientation.signs 32 0x73a5738575a3a543a372a532a540a340a240a3b9a0b942a7738590a4a0727532ba407420a243a0727032321021b57385a39442532153a2437532b261a04194b0321021b5a3944253b26142614351405194b061b0b960321061b521b5a1b454b1b261b351b051)) = box23860_8_gram46_run0 := by decide +kernel

private def box23860_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram46_run0.bind (run row23860Orientation.signs 19 0x73a5738575a3a543a372a532a540a340a240a3b9a0b942a7738590a4a0727532ba407420a243))).map Grid.toRows)
private def box23860_8_gram46_run32 : Option (Grid 12) := box23860_8_gram46_run32Rows.map Grid.ofRows
private theorem box23860_8_gram46_run32_eq : (box23860_8_gram46_run0.bind (run row23860Orientation.signs 19 0x73a5738575a3a543a372a532a540a340a240a3b9a0b942a7738590a4a0727532ba407420a243)) = box23860_8_gram46_run32 := by decide +kernel

private theorem box23860_8_gram46_run : box23860_8_gram42_right.bind (run row23860Orientation.signs 51 0x73a5738575a3a543a372a532a540a340a240a3b9a0b942a7738590a4a0727532ba407420a243a0727032321021b57385a39442532153a2437532b261a04194b0321021b5a3944253b26142614351405194b061b0b960321061b521b5a1b454b1b261b351b051) = box23860_8_gram46_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0x73a5738575a3a543a372a532a540a340a240a3b9a0b942a7738590a4a0727532ba407420a243a0727032321021b57385a39442532153a2437532b261a04194b0321021b5a3944253b26142614351405194b061b0b960321061b521b5a1b454b1b261b351b051 box23860_8_gram46_run0_eq (box23860_8_gram46_run32_eq)

def box23860_8_gram46 : Tree 12 := .close 51 0x73a5738575a3a543a372a532a540a340a240a3b9a0b942a7738590a4a0727532ba407420a243a0727032321021b57385a39442532153a2437532b261a04194b0321021b5a3944253b26142614351405194b061b0b960321061b521b5a1b454b1b261b351b051
private theorem box23860_8_gram46_checked : box23860_8_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram46_run (by decide +kernel)

def box23860_8_gram42 : Tree 12 := .split 7 0x3210215332107385215321505310 1 11 (123399230123297) box23860_8_gram43 box23860_8_gram46
private theorem box23860_8_gram42_checked : box23860_8_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram42_run box23860_8_gram42_left_eq box23860_8_gram42_right_eq box23860_8_gram43_checked box23860_8_gram46_checked

def box23860_8_gram38 : Tree 12 := .split 5 0x61b542514051654054b1 0 5 (184828092540515) box23860_8_gram39 box23860_8_gram42
private theorem box23860_8_gram38_checked : box23860_8_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram38_run box23860_8_gram38_left_eq box23860_8_gram38_right_eq box23860_8_gram39_checked box23860_8_gram42_checked

private def box23860_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram37_right.bind (run row23860Orientation.signs 32 0x61b521b565b26052b26161b521b5b253215365b2b261b321321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b5215365b2321021b5b253b261b32161b521b5b253215365b2b261b321321021b5b2532153b261b321321061b521b5b2532153b2616540321061b5215321b565b2b261405161b5b25365b254b1b351b251b051))).map Grid.toRows)
private def box23860_8_gram47_run0 : Option (Grid 12) := box23860_8_gram47_run0Rows.map Grid.ofRows
private theorem box23860_8_gram47_run0_eq : (box23860_8_gram37_right.bind (run row23860Orientation.signs 32 0x61b521b565b26052b26161b521b5b253215365b2b261b321321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b5215365b2321021b5b253b261b32161b521b5b253215365b2b261b321321021b5b2532153b261b321321061b521b5b2532153b2616540321061b5215321b565b2b261405161b5b25365b254b1b351b251b051)) = box23860_8_gram47_run0 := by decide +kernel

private def box23860_8_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram47_run0.bind (run row23860Orientation.signs 32 0x61b521b565b26052b26161b521b5b253215365b2b261b321321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b5215365b2321021b5b253b261b32161b521b5))).map Grid.toRows)
private def box23860_8_gram47_run32 : Option (Grid 12) := box23860_8_gram47_run32Rows.map Grid.ofRows
private theorem box23860_8_gram47_run32_eq : (box23860_8_gram47_run0.bind (run row23860Orientation.signs 32 0x61b521b565b26052b26161b521b5b253215365b2b261b321321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b5215365b2321021b5b253b261b32161b521b5)) = box23860_8_gram47_run32 := by decide +kernel

private def box23860_8_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram47_run32.bind (run row23860Orientation.signs 7 0x61b521b565b26052b26161b521b5))).map Grid.toRows)
private def box23860_8_gram47_run64 : Option (Grid 12) := box23860_8_gram47_run64Rows.map Grid.ofRows
private theorem box23860_8_gram47_run64_eq : (box23860_8_gram47_run32.bind (run row23860Orientation.signs 7 0x61b521b565b26052b26161b521b5)) = box23860_8_gram47_run64 := by decide +kernel

private theorem box23860_8_gram47_run : box23860_8_gram37_right.bind (run row23860Orientation.signs 71 0x61b521b565b26052b26161b521b5b253215365b2b261b321321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b5215365b2321021b5b253b261b32161b521b5b253215365b2b261b321321021b5b2532153b261b321321061b521b5b2532153b2616540321061b5215321b565b2b261405161b5b25365b254b1b351b251b051) = box23860_8_gram47_run64 :=
  run_from_eq row23860Orientation.signs 32 39 0x61b521b565b26052b26161b521b5b253215365b2b261b321321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b5215365b2321021b5b253b261b32161b521b5b253215365b2b261b321321021b5b2532153b261b321321061b521b5b2532153b2616540321061b5215321b565b2b261405161b5b25365b254b1b351b251b051 box23860_8_gram47_run0_eq (run_from_eq row23860Orientation.signs 32 7 0x61b521b565b26052b26161b521b5b253215365b2b261b321321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b5215365b2321021b5b253b261b32161b521b5 box23860_8_gram47_run32_eq (box23860_8_gram47_run64_eq))

private def box23860_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram47_run64 0 0 0 5 (184828092540515) false).map Grid.toRows)
private def box23860_8_gram47_left : Option (Grid 12) := box23860_8_gram47_leftRows.map Grid.ofRows
private theorem box23860_8_gram47_left_eq : splitChild? row23860Orientation.signs box23860_8_gram47_run64 0 0 0 5 (184828092540515) false = box23860_8_gram47_left := by decide +kernel

private def box23860_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram47_run64 0 0 0 5 (184828092540515) true).map Grid.toRows)
private def box23860_8_gram47_right : Option (Grid 12) := box23860_8_gram47_rightRows.map Grid.ofRows
private theorem box23860_8_gram47_right_eq : splitChild? row23860Orientation.signs box23860_8_gram47_run64 0 0 0 5 (184828092540515) true = box23860_8_gram47_right := by decide +kernel

private def box23860_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram47_left.bind (run row23860Orientation.signs 25 0xb25353b2b352b261b32161b021b0b1606120321021b5b2532153b3526052b261b061b351b251b05161b02150654053103210))).map Grid.toRows)
private def box23860_8_gram48_run0 : Option (Grid 12) := box23860_8_gram48_run0Rows.map Grid.ofRows
private theorem box23860_8_gram48_run0_eq : (box23860_8_gram47_left.bind (run row23860Orientation.signs 25 0xb25353b2b352b261b32161b021b0b1606120321021b5b2532153b3526052b261b061b351b251b05161b02150654053103210)) = box23860_8_gram48_run0 := by decide +kernel

private theorem box23860_8_gram48_run : box23860_8_gram47_left.bind (run row23860Orientation.signs 25 0xb25353b2b352b261b32161b021b0b1606120321021b5b2532153b3526052b261b061b351b251b05161b02150654053103210) = box23860_8_gram48_run0 :=
  box23860_8_gram48_run0_eq

def box23860_8_gram48 : Tree 12 := .close 25 0xb25353b2b352b261b32161b021b0b1606120321021b5b2532153b3526052b261b061b351b251b05161b02150654053103210
private theorem box23860_8_gram48_checked : box23860_8_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram48_run (by decide +kernel)

private def box23860_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram47_right.bind (run row23860Orientation.signs 10 0x61b521b5215365b2b2613210b2532153b3515310))).map Grid.toRows)
private def box23860_8_gram49_run0 : Option (Grid 12) := box23860_8_gram49_run0Rows.map Grid.ofRows
private theorem box23860_8_gram49_run0_eq : (box23860_8_gram47_right.bind (run row23860Orientation.signs 10 0x61b521b5215365b2b2613210b2532153b3515310)) = box23860_8_gram49_run0 := by decide +kernel

private theorem box23860_8_gram49_run : box23860_8_gram47_right.bind (run row23860Orientation.signs 10 0x61b521b5215365b2b2613210b2532153b3515310) = box23860_8_gram49_run0 :=
  box23860_8_gram49_run0_eq

private def box23860_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram49_run0 0 0 1 11 (146842405722272) false).map Grid.toRows)
private def box23860_8_gram49_left : Option (Grid 12) := box23860_8_gram49_leftRows.map Grid.ofRows
private theorem box23860_8_gram49_left_eq : splitChild? row23860Orientation.signs box23860_8_gram49_run0 0 0 1 11 (146842405722272) false = box23860_8_gram49_left := by decide +kernel

private def box23860_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram49_run0 0 0 1 11 (146842405722272) true).map Grid.toRows)
private def box23860_8_gram49_right : Option (Grid 12) := box23860_8_gram49_rightRows.map Grid.ofRows
private theorem box23860_8_gram49_right_eq : splitChild? row23860Orientation.signs box23860_8_gram49_run0 0 0 1 11 (146842405722272) true = box23860_8_gram49_right := by decide +kernel

private def box23860_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram49_left.bind (run row23860Orientation.signs 32 0x21a771a621b5a1b4ba93a693a243b3526352a34263427132b26142317621b321432161b021b04260321021b5738571b4a3947453b2532153a243a372b3526052b7327532b26143514251405194b0b9604260b720321061b521b5738554b1b261b051))).map Grid.toRows)
private def box23860_8_gram50_run0 : Option (Grid 12) := box23860_8_gram50_run0Rows.map Grid.ofRows
private theorem box23860_8_gram50_run0_eq : (box23860_8_gram49_left.bind (run row23860Orientation.signs 32 0x21a771a621b5a1b4ba93a693a243b3526352a34263427132b26142317621b321432161b021b04260321021b5738571b4a3947453b2532153a243a372b3526052b7327532b26143514251405194b0b9604260b720321061b521b5738554b1b261b051)) = box23860_8_gram50_run0 := by decide +kernel

private def box23860_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram50_run0.bind (run row23860Orientation.signs 17 0x21a771a621b5a1b4ba93a693a243b3526352a34263427132b26142317621b3214321))).map Grid.toRows)
private def box23860_8_gram50_run32 : Option (Grid 12) := box23860_8_gram50_run32Rows.map Grid.ofRows
private theorem box23860_8_gram50_run32_eq : (box23860_8_gram50_run0.bind (run row23860Orientation.signs 17 0x21a771a621b5a1b4ba93a693a243b3526352a34263427132b26142317621b3214321)) = box23860_8_gram50_run32 := by decide +kernel

private theorem box23860_8_gram50_run : box23860_8_gram49_left.bind (run row23860Orientation.signs 49 0x21a771a621b5a1b4ba93a693a243b3526352a34263427132b26142317621b321432161b021b04260321021b5738571b4a3947453b2532153a243a372b3526052b7327532b26143514251405194b0b9604260b720321061b521b5738554b1b261b051) = box23860_8_gram50_run32 :=
  run_from_eq row23860Orientation.signs 32 17 0x21a771a621b5a1b4ba93a693a243b3526352a34263427132b26142317621b321432161b021b04260321021b5738571b4a3947453b2532153a243a372b3526052b7327532b26143514251405194b0b9604260b720321061b521b5738554b1b261b051 box23860_8_gram50_run0_eq (box23860_8_gram50_run32_eq)

def box23860_8_gram50 : Tree 12 := .close 49 0x21a771a621b5a1b4ba93a693a243b3526352a34263427132b26142317621b321432161b021b04260321021b5738571b4a3947453b2532153a243a372b3526052b7327532b26143514251405194b0b9604260b720321061b521b5738554b1b261b051
private theorem box23860_8_gram50_checked : box23860_8_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box23860_8_gram50_run (by decide +kernel)

private def box23860_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram49_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_8_gram51_run0 : Option (Grid 12) := box23860_8_gram51_run0Rows.map Grid.ofRows
private theorem box23860_8_gram51_run0_eq : (box23860_8_gram49_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051)) = box23860_8_gram51_run0 := by decide +kernel

private theorem box23860_8_gram51_run : box23860_8_gram49_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051) = box23860_8_gram51_run0 :=
  box23860_8_gram51_run0_eq

def box23860_8_gram51 : Tree 12 := .close 11 0xb532b2613251b32121b0612021b5b253b261b351b051
private theorem box23860_8_gram51_checked : box23860_8_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram51_run (by decide +kernel)

def box23860_8_gram49 : Tree 12 := .split 10 0x61b521b5215365b2b2613210b2532153b3515310 1 11 (146842405722272) box23860_8_gram50 box23860_8_gram51
private theorem box23860_8_gram49_checked : box23860_8_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram49_run box23860_8_gram49_left_eq box23860_8_gram49_right_eq box23860_8_gram50_checked box23860_8_gram51_checked

def box23860_8_gram47 : Tree 12 := .split 71 0x61b521b565b26052b26161b521b5b253215365b2b261b321321061b521b5b253215365b2b261b32164b0321021b5b2532153b261b061b321321061b5215365b2321021b5b253b261b32161b521b5b253215365b2b261b321321021b5b2532153b261b321321061b521b5b2532153b2616540321061b5215321b565b2b261405161b5b25365b254b1b351b251b051 0 5 (184828092540515) box23860_8_gram48 box23860_8_gram49
private theorem box23860_8_gram47_checked : box23860_8_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram47_run box23860_8_gram47_left_eq box23860_8_gram47_right_eq box23860_8_gram48_checked box23860_8_gram49_checked

def box23860_8_gram37 : Tree 12 := .split 1 0x5310 1 11 (135120817922785) box23860_8_gram38 box23860_8_gram47
private theorem box23860_8_gram37_checked : box23860_8_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram37_run box23860_8_gram37_left_eq box23860_8_gram37_right_eq box23860_8_gram38_checked box23860_8_gram47_checked

def box23860_8_gram35 : Tree 12 := .split 1 0x54b1 0 5 (164205840361319) box23860_8_gram36 box23860_8_gram37
private theorem box23860_8_gram35_checked : box23860_8_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box23860_8_gram35_run box23860_8_gram35_left_eq box23860_8_gram35_right_eq box23860_8_gram36_checked box23860_8_gram37_checked

private def box23860_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram34_right.bind (run row23860Orientation.signs 29 0xb62161b021b0b1206120b21021b5b265b25365b2b062b321b13021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_8_gram52_run0 : Option (Grid 12) := box23860_8_gram52_run0Rows.map Grid.ofRows
private theorem box23860_8_gram52_run0_eq : (box23860_8_gram34_right.bind (run row23860Orientation.signs 29 0xb62161b021b0b1206120b21021b5b265b25365b2b062b321b13021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051)) = box23860_8_gram52_run0 := by decide +kernel

private theorem box23860_8_gram52_run : box23860_8_gram34_right.bind (run row23860Orientation.signs 29 0xb62161b021b0b1206120b21021b5b265b25365b2b062b321b13021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051) = box23860_8_gram52_run0 :=
  box23860_8_gram52_run0_eq

def box23860_8_gram52 : Tree 12 := .close 29 0xb62161b021b0b1206120b21021b5b265b25365b2b062b321b13021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051
private theorem box23860_8_gram52_checked : box23860_8_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box23860_8_gram52_run (by decide +kernel)

def box23860_8_gram34 : Tree 12 := .split 14 0x32102153213032102153502121303210215321303210215321303210 1 11 (158563993521760) box23860_8_gram35 box23860_8_gram52
theorem box23860_8_gram34_checked : box23860_8_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_8_gram34_run box23860_8_gram34_left_eq box23860_8_gram34_right_eq box23860_8_gram35_checked box23860_8_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
