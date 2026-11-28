module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_25_gram45_run : box19941_25_gram44_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram44_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram44_left

private def box19941_25_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram44_left 0 0 3 11 (-129203739988457) false).map Grid.toRows)
private def box19941_25_gram45_left : Option (Grid 12) := box19941_25_gram45_leftRows.map Grid.ofRows
private theorem box19941_25_gram45_left_eq : splitChild? row19941Orientation.signs box19941_25_gram44_left 0 0 3 11 (-129203739988457) false = box19941_25_gram45_left := by decide +kernel

private def box19941_25_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram44_left 0 0 3 11 (-129203739988457) true).map Grid.toRows)
private def box19941_25_gram45_right : Option (Grid 12) := box19941_25_gram45_rightRows.map Grid.ofRows
private theorem box19941_25_gram45_right_eq : splitChild? row19941Orientation.signs box19941_25_gram44_left 0 0 3 11 (-129203739988457) true = box19941_25_gram45_right := by decide +kernel

private def box19941_25_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram45_left.bind (run row19941Orientation.signs 8 0x431040b1b031b073708393b887b3b731))).map Grid.toRows)
private def box19941_25_gram46_run0 : Option (Grid 12) := box19941_25_gram46_run0Rows.map Grid.ofRows
private theorem box19941_25_gram46_run0_eq : (box19941_25_gram45_left.bind (run row19941Orientation.signs 8 0x431040b1b031b073708393b887b3b731)) = box19941_25_gram46_run0 := by decide +kernel

private theorem box19941_25_gram46_run : box19941_25_gram45_left.bind (run row19941Orientation.signs 8 0x431040b1b031b073708393b887b3b731) = box19941_25_gram46_run0 :=
  box19941_25_gram46_run0_eq

private def box19941_25_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram46_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram46_left : Option (Grid 12) := box19941_25_gram46_leftRows.map Grid.ofRows
private theorem box19941_25_gram46_left_eq : splitChild? row19941Orientation.signs box19941_25_gram46_run0 0 0 1 11 (38475957199675) false = box19941_25_gram46_left := by decide +kernel

private def box19941_25_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram46_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram46_right : Option (Grid 12) := box19941_25_gram46_rightRows.map Grid.ofRows
private theorem box19941_25_gram46_right_eq : splitChild? row19941Orientation.signs box19941_25_gram46_run0 0 0 1 11 (38475957199675) true = box19941_25_gram46_right := by decide +kernel

private def box19941_25_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram46_left.bind (run row19941Orientation.signs 15 0xb67161b06153803181b34253b65254b143b140b1b671b251b731b03181b0))).map Grid.toRows)
private def box19941_25_gram47_run0 : Option (Grid 12) := box19941_25_gram47_run0Rows.map Grid.ofRows
private theorem box19941_25_gram47_run0_eq : (box19941_25_gram46_left.bind (run row19941Orientation.signs 15 0xb67161b06153803181b34253b65254b143b140b1b671b251b731b03181b0)) = box19941_25_gram47_run0 := by decide +kernel

private theorem box19941_25_gram47_run : box19941_25_gram46_left.bind (run row19941Orientation.signs 15 0xb67161b06153803181b34253b65254b143b140b1b671b251b731b03181b0) = box19941_25_gram47_run0 :=
  box19941_25_gram47_run0_eq

private def box19941_25_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram47_run0 0 0 4 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram47_left : Option (Grid 12) := box19941_25_gram47_leftRows.map Grid.ofRows
private theorem box19941_25_gram47_left_eq : splitChild? row19941Orientation.signs box19941_25_gram47_run0 0 0 4 11 (38475957199675) false = box19941_25_gram47_left := by decide +kernel

private def box19941_25_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram47_run0 0 0 4 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram47_right : Option (Grid 12) := box19941_25_gram47_rightRows.map Grid.ofRows
private theorem box19941_25_gram47_right_eq : splitChild? row19941Orientation.signs box19941_25_gram47_run0 0 0 4 11 (38475957199675) true = box19941_25_gram47_right := by decide +kernel

private def box19941_25_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram47_left.bind (run row19941Orientation.signs 32 0x849084308094904390626052653263b160b1b671503161b093b861b4b94392436052b6715341903164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b184b0))).map Grid.toRows)
private def box19941_25_gram48_run0 : Option (Grid 12) := box19941_25_gram48_run0Rows.map Grid.ofRows
private theorem box19941_25_gram48_run0_eq : (box19941_25_gram47_left.bind (run row19941Orientation.signs 32 0x849084308094904390626052653263b160b1b671503161b093b861b4b94392436052b6715341903164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b184b0)) = box19941_25_gram48_run0 := by decide +kernel

private def box19941_25_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram48_run0.bind (run row19941Orientation.signs 3 0x849084308094))).map Grid.toRows)
private def box19941_25_gram48_run32 : Option (Grid 12) := box19941_25_gram48_run32Rows.map Grid.ofRows
private theorem box19941_25_gram48_run32_eq : (box19941_25_gram48_run0.bind (run row19941Orientation.signs 3 0x849084308094)) = box19941_25_gram48_run32 := by decide +kernel

private theorem box19941_25_gram48_run : box19941_25_gram47_left.bind (run row19941Orientation.signs 35 0x849084308094904390626052653263b160b1b671503161b093b861b4b94392436052b6715341903164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b184b0) = box19941_25_gram48_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x849084308094904390626052653263b160b1b671503161b093b861b4b94392436052b6715341903164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b184b0 box19941_25_gram48_run0_eq (box19941_25_gram48_run32_eq)

def box19941_25_gram48 : Tree 12 := .close 35 0x849084308094904390626052653263b160b1b671503161b093b861b4b94392436052b6715341903164b061b054ba93b8a5b450b4918484b34253b94354b143b142b140b184b0
private theorem box19941_25_gram48_checked : box19941_25_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram47_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram48_run (by decide +kernel)

private def box19941_25_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram47_right.bind (run row19941Orientation.signs 32 0x9043906243909260924093b860944293b9439043906293b86094b943924390439062903193b8b943924342b193b8b943605250b49384918484b343b184b064b0))).map Grid.toRows)
private def box19941_25_gram49_run0 : Option (Grid 12) := box19941_25_gram49_run0Rows.map Grid.ofRows
private theorem box19941_25_gram49_run0_eq : (box19941_25_gram47_right.bind (run row19941Orientation.signs 32 0x9043906243909260924093b860944293b9439043906293b86094b943924390439062903193b8b943924342b193b8b943605250b49384918484b343b184b064b0)) = box19941_25_gram49_run0 := by decide +kernel

private theorem box19941_25_gram49_run : box19941_25_gram47_right.bind (run row19941Orientation.signs 32 0x9043906243909260924093b860944293b9439043906293b86094b943924390439062903193b8b943924342b193b8b943605250b49384918484b343b184b064b0) = box19941_25_gram49_run0 :=
  box19941_25_gram49_run0_eq

def box19941_25_gram49 : Tree 12 := .close 32 0x9043906243909260924093b860944293b9439043906293b86094b943924390439062903193b8b943924342b193b8b943605250b49384918484b343b184b064b0
private theorem box19941_25_gram49_checked : box19941_25_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram47_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram49_run (by decide +kernel)

def box19941_25_gram47 : Tree 12 := .split 15 0xb67161b06153803181b34253b65254b143b140b1b671b251b731b03181b0 4 11 (38475957199675) box19941_25_gram48 box19941_25_gram49
private theorem box19941_25_gram47_checked : box19941_25_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram46_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram47_run box19941_25_gram47_left_eq box19941_25_gram47_right_eq box19941_25_gram48_checked box19941_25_gram49_checked

private def box19941_25_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram46_right.bind (run row19941Orientation.signs 32 0x634043b86498849660b4869486b364b184b061b0b68063508694b05450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b6802130321086942153b652605265326351b25184b064b061b0b6802130321060b4869460526532b6716351803164b061b081b321536052653263b150b1b6716571534184b081b061b050b4b65254b143b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_25_gram50_run0 : Option (Grid 12) := box19941_25_gram50_run0Rows.map Grid.ofRows
private theorem box19941_25_gram50_run0_eq : (box19941_25_gram46_right.bind (run row19941Orientation.signs 32 0x634043b86498849660b4869486b364b184b061b0b68063508694b05450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b6802130321086942153b652605265326351b25184b064b061b0b6802130321060b4869460526532b6716351803164b061b081b321536052653263b150b1b6716571534184b081b061b050b4b65254b143b140b1b671b251b731b031)) = box19941_25_gram50_run0 := by decide +kernel

private def box19941_25_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram50_run0.bind (run row19941Orientation.signs 32 0x634043b86498849660b4869486b364b184b061b0b68063508694b05450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b6802130321086942153b652605265326351b25184b064b061b0b680))).map Grid.toRows)
private def box19941_25_gram50_run32 : Option (Grid 12) := box19941_25_gram50_run32Rows.map Grid.ofRows
private theorem box19941_25_gram50_run32_eq : (box19941_25_gram50_run0.bind (run row19941Orientation.signs 32 0x634043b86498849660b4869486b364b184b061b0b68063508694b05450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b6802130321086942153b652605265326351b25184b064b061b0b680)) = box19941_25_gram50_run32 := by decide +kernel

private def box19941_25_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram50_run32.bind (run row19941Orientation.signs 13 0x634043b86498849660b4869486b364b184b061b0b68063508694))).map Grid.toRows)
private def box19941_25_gram50_run64 : Option (Grid 12) := box19941_25_gram50_run64Rows.map Grid.ofRows
private theorem box19941_25_gram50_run64_eq : (box19941_25_gram50_run32.bind (run row19941Orientation.signs 13 0x634043b86498849660b4869486b364b184b061b0b68063508694)) = box19941_25_gram50_run64 := by decide +kernel

private theorem box19941_25_gram50_run : box19941_25_gram46_right.bind (run row19941Orientation.signs 77 0x634043b86498849660b4869486b364b184b061b0b68063508694b05450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b6802130321086942153b652605265326351b25184b064b061b0b6802130321060b4869460526532b6716351803164b061b081b321536052653263b150b1b6716571534184b081b061b050b4b65254b143b140b1b671b251b731b031) = box19941_25_gram50_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0x634043b86498849660b4869486b364b184b061b0b68063508694b05450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b6802130321086942153b652605265326351b25184b064b061b0b6802130321060b4869460526532b6716351803164b061b081b321536052653263b150b1b6716571534184b081b061b050b4b65254b143b140b1b671b251b731b031 box19941_25_gram50_run0_eq (run_from_eq row19941Orientation.signs 32 13 0x634043b86498849660b4869486b364b184b061b0b68063508694b05450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b6802130321086942153b652605265326351b25184b064b061b0b680 box19941_25_gram50_run32_eq (box19941_25_gram50_run64_eq))

def box19941_25_gram50 : Tree 12 := .close 77 0x634043b86498849660b4869486b364b184b061b0b68063508694b05450626052653264b160b1635161b0b68061b48694b652605265326351b25164b061b0b6802130321086942153b652605265326351b25184b064b061b0b6802130321060b4869460526532b6716351803164b061b081b321536052653263b150b1b6716571534184b081b061b050b4b65254b143b140b1b671b251b731b031
private theorem box19941_25_gram50_checked : box19941_25_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram46_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram50_run (by decide +kernel)

def box19941_25_gram46 : Tree 12 := .split 8 0x431040b1b031b073708393b887b3b731 1 11 (38475957199675) box19941_25_gram47 box19941_25_gram50
private theorem box19941_25_gram46_checked : box19941_25_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram45_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram46_run box19941_25_gram46_left_eq box19941_25_gram46_right_eq box19941_25_gram47_checked box19941_25_gram50_checked

private def box19941_25_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram45_right.bind (run row19941Orientation.signs 2 0x81b0b031))).map Grid.toRows)
private def box19941_25_gram51_run0 : Option (Grid 12) := box19941_25_gram51_run0Rows.map Grid.ofRows
private theorem box19941_25_gram51_run0_eq : (box19941_25_gram45_right.bind (run row19941Orientation.signs 2 0x81b0b031)) = box19941_25_gram51_run0 := by decide +kernel

private theorem box19941_25_gram51_run : box19941_25_gram45_right.bind (run row19941Orientation.signs 2 0x81b0b031) = box19941_25_gram51_run0 :=
  box19941_25_gram51_run0_eq

private def box19941_25_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram51_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram51_left : Option (Grid 12) := box19941_25_gram51_leftRows.map Grid.ofRows
private theorem box19941_25_gram51_left_eq : splitChild? row19941Orientation.signs box19941_25_gram51_run0 0 0 1 11 (38475957199675) false = box19941_25_gram51_left := by decide +kernel

private def box19941_25_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram51_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram51_right : Option (Grid 12) := box19941_25_gram51_rightRows.map Grid.ofRows
private theorem box19941_25_gram51_right_eq : splitChild? row19941Orientation.signs box19941_25_gram51_run0 0 0 1 11 (38475957199675) true = box19941_25_gram51_right := by decide +kernel

private def box19941_25_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram51_left.bind (run row19941Orientation.signs 18 0x21536052b67165715341803161b050b481b34253b65254b143b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_25_gram52_run0 : Option (Grid 12) := box19941_25_gram52_run0Rows.map Grid.ofRows
private theorem box19941_25_gram52_run0_eq : (box19941_25_gram51_left.bind (run row19941Orientation.signs 18 0x21536052b67165715341803161b050b481b34253b65254b143b140b1b671b251b731b031)) = box19941_25_gram52_run0 := by decide +kernel

private theorem box19941_25_gram52_run : box19941_25_gram51_left.bind (run row19941Orientation.signs 18 0x21536052b67165715341803161b050b481b34253b65254b143b140b1b671b251b731b031) = box19941_25_gram52_run0 :=
  box19941_25_gram52_run0_eq

private def box19941_25_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram52_run0 0 0 4 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram52_left : Option (Grid 12) := box19941_25_gram52_leftRows.map Grid.ofRows
private theorem box19941_25_gram52_left_eq : splitChild? row19941Orientation.signs box19941_25_gram52_run0 0 0 4 11 (38475957199675) false = box19941_25_gram52_left := by decide +kernel

private def box19941_25_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram52_run0 0 0 4 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram52_right : Option (Grid 12) := box19941_25_gram52_rightRows.map Grid.ofRows
private theorem box19941_25_gram52_right_eq : splitChild? row19941Orientation.signs box19941_25_gram52_run0 0 0 4 11 (38475957199675) true = box19941_25_gram52_right := by decide +kernel

private def box19941_25_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram52_left.bind (run row19941Orientation.signs 32 0x90626052503160949243904390626052653260325341903164b06320321093b850b42153b9439243605254baa5b450b49384918484b3425354b143b142b140b12130b2103210))).map Grid.toRows)
private def box19941_25_gram53_run0 : Option (Grid 12) := box19941_25_gram53_run0Rows.map Grid.ofRows
private theorem box19941_25_gram53_run0_eq : (box19941_25_gram52_left.bind (run row19941Orientation.signs 32 0x90626052503160949243904390626052653260325341903164b06320321093b850b42153b9439243605254baa5b450b49384918484b3425354b143b142b140b12130b2103210)) = box19941_25_gram53_run0 := by decide +kernel

private def box19941_25_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram53_run0.bind (run row19941Orientation.signs 3 0x906260525031))).map Grid.toRows)
private def box19941_25_gram53_run32 : Option (Grid 12) := box19941_25_gram53_run32Rows.map Grid.ofRows
private theorem box19941_25_gram53_run32_eq : (box19941_25_gram53_run0.bind (run row19941Orientation.signs 3 0x906260525031)) = box19941_25_gram53_run32 := by decide +kernel

private theorem box19941_25_gram53_run : box19941_25_gram52_left.bind (run row19941Orientation.signs 35 0x90626052503160949243904390626052653260325341903164b06320321093b850b42153b9439243605254baa5b450b49384918484b3425354b143b142b140b12130b2103210) = box19941_25_gram53_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x90626052503160949243904390626052653260325341903164b06320321093b850b42153b9439243605254baa5b450b49384918484b3425354b143b142b140b12130b2103210 box19941_25_gram53_run0_eq (box19941_25_gram53_run32_eq)

def box19941_25_gram53 : Tree 12 := .close 35 0x90626052503160949243904390626052653260325341903164b06320321093b850b42153b9439243605254baa5b450b49384918484b3425354b143b142b140b12130b2103210
private theorem box19941_25_gram53_checked : box19941_25_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram52_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram53_run (by decide +kernel)

private def box19941_25_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram52_right.bind (run row19941Orientation.signs 32 0x849084304098809490626094924390439062603242b1903164b02130b210321093b842532153b94392436052653263b1b671534161b050b49384918484b34253b652603254b143b142b1b2103210))).map Grid.toRows)
private def box19941_25_gram54_run0 : Option (Grid 12) := box19941_25_gram54_run0Rows.map Grid.ofRows
private theorem box19941_25_gram54_run0_eq : (box19941_25_gram52_right.bind (run row19941Orientation.signs 32 0x849084304098809490626094924390439062603242b1903164b02130b210321093b842532153b94392436052653263b1b671534161b050b49384918484b34253b652603254b143b142b1b2103210)) = box19941_25_gram54_run0 := by decide +kernel

private def box19941_25_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram54_run0.bind (run row19941Orientation.signs 7 0x8490843040988094906260949243))).map Grid.toRows)
private def box19941_25_gram54_run32 : Option (Grid 12) := box19941_25_gram54_run32Rows.map Grid.ofRows
private theorem box19941_25_gram54_run32_eq : (box19941_25_gram54_run0.bind (run row19941Orientation.signs 7 0x8490843040988094906260949243)) = box19941_25_gram54_run32 := by decide +kernel

private theorem box19941_25_gram54_run : box19941_25_gram52_right.bind (run row19941Orientation.signs 39 0x849084304098809490626094924390439062603242b1903164b02130b210321093b842532153b94392436052653263b1b671534161b050b49384918484b34253b652603254b143b142b1b2103210) = box19941_25_gram54_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x849084304098809490626094924390439062603242b1903164b02130b210321093b842532153b94392436052653263b1b671534161b050b49384918484b34253b652603254b143b142b1b2103210 box19941_25_gram54_run0_eq (box19941_25_gram54_run32_eq)

def box19941_25_gram54 : Tree 12 := .close 39 0x849084304098809490626094924390439062603242b1903164b02130b210321093b842532153b94392436052653263b1b671534161b050b49384918484b34253b652603254b143b142b1b2103210
private theorem box19941_25_gram54_checked : box19941_25_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram52_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram54_run (by decide +kernel)

def box19941_25_gram52 : Tree 12 := .split 18 0x21536052b67165715341803161b050b481b34253b65254b143b140b1b671b251b731b031 4 11 (38475957199675) box19941_25_gram53 box19941_25_gram54
private theorem box19941_25_gram52_checked : box19941_25_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram52_run box19941_25_gram52_left_eq box19941_25_gram52_right_eq box19941_25_gram53_checked box19941_25_gram54_checked

private def box19941_25_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram51_right.bind (run row19941Orientation.signs 26 0x8496869486b064b0b64060526532b671635184b061b0b6526052653250b180316520b21050b481b354b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_25_gram55_run0 : Option (Grid 12) := box19941_25_gram55_run0Rows.map Grid.ofRows
private theorem box19941_25_gram55_run0_eq : (box19941_25_gram51_right.bind (run row19941Orientation.signs 26 0x8496869486b064b0b64060526532b671635184b061b0b6526052653250b180316520b21050b481b354b140b1b671b051b731b031)) = box19941_25_gram55_run0 := by decide +kernel

private theorem box19941_25_gram55_run : box19941_25_gram51_right.bind (run row19941Orientation.signs 26 0x8496869486b064b0b64060526532b671635184b061b0b6526052653250b180316520b21050b481b354b140b1b671b051b731b031) = box19941_25_gram55_run0 :=
  box19941_25_gram55_run0_eq

def box19941_25_gram55 : Tree 12 := .close 26 0x8496869486b064b0b64060526532b671635184b061b0b6526052653250b180316520b21050b481b354b140b1b671b051b731b031
private theorem box19941_25_gram55_checked : box19941_25_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram51_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram55_run (by decide +kernel)

def box19941_25_gram51 : Tree 12 := .split 2 0x81b0b031 1 11 (38475957199675) box19941_25_gram52 box19941_25_gram55
private theorem box19941_25_gram51_checked : box19941_25_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram45_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram51_run box19941_25_gram51_left_eq box19941_25_gram51_right_eq box19941_25_gram52_checked box19941_25_gram55_checked

def box19941_25_gram45 : Tree 12 := .split 0 0x0 3 11 (-129203739988457) box19941_25_gram46 box19941_25_gram51
theorem box19941_25_gram45_checked : box19941_25_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram44_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram45_run box19941_25_gram45_left_eq box19941_25_gram45_right_eq box19941_25_gram46_checked box19941_25_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
