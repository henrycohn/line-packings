module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram51_run : box19941_24_gram50_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram50_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram50_left

private def box19941_24_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram50_left 0 0 3 11 (-128860601135486) false).map Grid.toRows)
private def box19941_24_gram51_left : Option (Grid 12) := box19941_24_gram51_leftRows.map Grid.ofRows
private theorem box19941_24_gram51_left_eq : splitChild? row19941Orientation.signs box19941_24_gram50_left 0 0 3 11 (-128860601135486) false = box19941_24_gram51_left := by decide +kernel

private def box19941_24_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram50_left 0 0 3 11 (-128860601135486) true).map Grid.toRows)
private def box19941_24_gram51_right : Option (Grid 12) := box19941_24_gram51_rightRows.map Grid.ofRows
private theorem box19941_24_gram51_right_eq : splitChild? row19941Orientation.signs box19941_24_gram50_left 0 0 3 11 (-128860601135486) true = box19941_24_gram51_right := by decide +kernel

private def box19941_24_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram51_left.bind (run row19941Orientation.signs 8 0x431040b1b031b073708393b887b3b731))).map Grid.toRows)
private def box19941_24_gram52_run0 : Option (Grid 12) := box19941_24_gram52_run0Rows.map Grid.ofRows
private theorem box19941_24_gram52_run0_eq : (box19941_24_gram51_left.bind (run row19941Orientation.signs 8 0x431040b1b031b073708393b887b3b731)) = box19941_24_gram52_run0 := by decide +kernel

private theorem box19941_24_gram52_run : box19941_24_gram51_left.bind (run row19941Orientation.signs 8 0x431040b1b031b073708393b887b3b731) = box19941_24_gram52_run0 :=
  box19941_24_gram52_run0_eq

private def box19941_24_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram52_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram52_left : Option (Grid 12) := box19941_24_gram52_leftRows.map Grid.ofRows
private theorem box19941_24_gram52_left_eq : splitChild? row19941Orientation.signs box19941_24_gram52_run0 0 0 1 11 (37951765890127) false = box19941_24_gram52_left := by decide +kernel

private def box19941_24_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram52_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram52_right : Option (Grid 12) := box19941_24_gram52_rightRows.map Grid.ofRows
private theorem box19941_24_gram52_right_eq : splitChild? row19941Orientation.signs box19941_24_gram52_run0 0 0 1 11 (37951765890127) true = box19941_24_gram52_right := by decide +kernel

private def box19941_24_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram52_left.bind (run row19941Orientation.signs 14 0xb671803161b081b34253b65254b143b140b1b671b251b731b03181b0))).map Grid.toRows)
private def box19941_24_gram53_run0 : Option (Grid 12) := box19941_24_gram53_run0Rows.map Grid.ofRows
private theorem box19941_24_gram53_run0_eq : (box19941_24_gram52_left.bind (run row19941Orientation.signs 14 0xb671803161b081b34253b65254b143b140b1b671b251b731b03181b0)) = box19941_24_gram53_run0 := by decide +kernel

private theorem box19941_24_gram53_run : box19941_24_gram52_left.bind (run row19941Orientation.signs 14 0xb671803161b081b34253b65254b143b140b1b671b251b731b03181b0) = box19941_24_gram53_run0 :=
  box19941_24_gram53_run0_eq

private def box19941_24_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram53_run0 0 0 4 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram53_left : Option (Grid 12) := box19941_24_gram53_leftRows.map Grid.ofRows
private theorem box19941_24_gram53_left_eq : splitChild? row19941Orientation.signs box19941_24_gram53_run0 0 0 4 11 (37951765890127) false = box19941_24_gram53_left := by decide +kernel

private def box19941_24_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram53_run0 0 0 4 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram53_right : Option (Grid 12) := box19941_24_gram53_rightRows.map Grid.ofRows
private theorem box19941_24_gram53_right_eq : splitChild? row19941Orientation.signs box19941_24_gram53_run0 0 0 4 11 (37951765890127) true = box19941_24_gram53_right := by decide +kernel

private def box19941_24_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram53_left.bind (run row19941Orientation.signs 31 0x4098809490626052503160949243904390626052653263b160b15341903154ba93b8a5b461b450b4918484b34253b943924354b143b142b140b184b064b0))).map Grid.toRows)
private def box19941_24_gram54_run0 : Option (Grid 12) := box19941_24_gram54_run0Rows.map Grid.ofRows
private theorem box19941_24_gram54_run0_eq : (box19941_24_gram53_left.bind (run row19941Orientation.signs 31 0x4098809490626052503160949243904390626052653263b160b15341903154ba93b8a5b461b450b4918484b34253b943924354b143b142b140b184b064b0)) = box19941_24_gram54_run0 := by decide +kernel

private theorem box19941_24_gram54_run : box19941_24_gram53_left.bind (run row19941Orientation.signs 31 0x4098809490626052503160949243904390626052653263b160b15341903154ba93b8a5b461b450b4918484b34253b943924354b143b142b140b184b064b0) = box19941_24_gram54_run0 :=
  box19941_24_gram54_run0_eq

def box19941_24_gram54 : Tree 12 := .close 31 0x4098809490626052503160949243904390626052653263b160b15341903154ba93b8a5b461b450b4918484b34253b943924354b143b142b140b184b064b0
private theorem box19941_24_gram54_checked : box19941_24_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram53_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram54_run (by decide +kernel)

private def box19941_24_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram53_right.bind (run row19941Orientation.signs 22 0x8130809490626094924390439062903164b093b8b943924342b193b8b943605250b49384918484b343b184b0))).map Grid.toRows)
private def box19941_24_gram55_run0 : Option (Grid 12) := box19941_24_gram55_run0Rows.map Grid.ofRows
private theorem box19941_24_gram55_run0_eq : (box19941_24_gram53_right.bind (run row19941Orientation.signs 22 0x8130809490626094924390439062903164b093b8b943924342b193b8b943605250b49384918484b343b184b0)) = box19941_24_gram55_run0 := by decide +kernel

private theorem box19941_24_gram55_run : box19941_24_gram53_right.bind (run row19941Orientation.signs 22 0x8130809490626094924390439062903164b093b8b943924342b193b8b943605250b49384918484b343b184b0) = box19941_24_gram55_run0 :=
  box19941_24_gram55_run0_eq

def box19941_24_gram55 : Tree 12 := .close 22 0x8130809490626094924390439062903164b093b8b943924342b193b8b943605250b49384918484b343b184b0
private theorem box19941_24_gram55_checked : box19941_24_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram55_run (by decide +kernel)

def box19941_24_gram53 : Tree 12 := .split 14 0xb671803161b081b34253b65254b143b140b1b671b251b731b03181b0 4 11 (37951765890127) box19941_24_gram54 box19941_24_gram55
private theorem box19941_24_gram53_checked : box19941_24_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram52_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram53_run box19941_24_gram53_left_eq box19941_24_gram53_right_eq box19941_24_gram54_checked box19941_24_gram55_checked

private def box19941_24_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram52_right.bind (run row19941Orientation.signs 32 0xb680b6408694b05450626052653264b160b150b140b1b6516351b05161b0b68061b4869450626052653264b160b1635161b0b68061b4869460526532635184b064b061b0b68060b4869460526532b6716351803164b061b081b36052653250b1b6716571534184b081b061b050b484b3b65254b143b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram56_run0 : Option (Grid 12) := box19941_24_gram56_run0Rows.map Grid.ofRows
private theorem box19941_24_gram56_run0_eq : (box19941_24_gram52_right.bind (run row19941Orientation.signs 32 0xb680b6408694b05450626052653264b160b150b140b1b6516351b05161b0b68061b4869450626052653264b160b1635161b0b68061b4869460526532635184b064b061b0b68060b4869460526532b6716351803164b061b081b36052653250b1b6716571534184b081b061b050b484b3b65254b143b140b1b671b251b731b031)) = box19941_24_gram56_run0 := by decide +kernel

private def box19941_24_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram56_run0.bind (run row19941Orientation.signs 32 0xb680b6408694b05450626052653264b160b150b140b1b6516351b05161b0b68061b4869450626052653264b160b1635161b0b68061b4869460526532635184b0))).map Grid.toRows)
private def box19941_24_gram56_run32 : Option (Grid 12) := box19941_24_gram56_run32Rows.map Grid.ofRows
private theorem box19941_24_gram56_run32_eq : (box19941_24_gram56_run0.bind (run row19941Orientation.signs 32 0xb680b6408694b05450626052653264b160b150b140b1b6516351b05161b0b68061b4869450626052653264b160b1635161b0b68061b4869460526532635184b0)) = box19941_24_gram56_run32 := by decide +kernel

private theorem box19941_24_gram56_run : box19941_24_gram52_right.bind (run row19941Orientation.signs 64 0xb680b6408694b05450626052653264b160b150b140b1b6516351b05161b0b68061b4869450626052653264b160b1635161b0b68061b4869460526532635184b064b061b0b68060b4869460526532b6716351803164b061b081b36052653250b1b6716571534184b081b061b050b484b3b65254b143b140b1b671b251b731b031) = box19941_24_gram56_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0xb680b6408694b05450626052653264b160b150b140b1b6516351b05161b0b68061b4869450626052653264b160b1635161b0b68061b4869460526532635184b064b061b0b68060b4869460526532b6716351803164b061b081b36052653250b1b6716571534184b081b061b050b484b3b65254b143b140b1b671b251b731b031 box19941_24_gram56_run0_eq (box19941_24_gram56_run32_eq)

def box19941_24_gram56 : Tree 12 := .close 64 0xb680b6408694b05450626052653264b160b150b140b1b6516351b05161b0b68061b4869450626052653264b160b1635161b0b68061b4869460526532635184b064b061b0b68060b4869460526532b6716351803164b061b081b36052653250b1b6716571534184b081b061b050b484b3b65254b143b140b1b671b251b731b031
private theorem box19941_24_gram56_checked : box19941_24_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram52_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram56_run (by decide +kernel)

def box19941_24_gram52 : Tree 12 := .split 8 0x431040b1b031b073708393b887b3b731 1 11 (37951765890127) box19941_24_gram53 box19941_24_gram56
private theorem box19941_24_gram52_checked : box19941_24_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram52_run box19941_24_gram52_left_eq box19941_24_gram52_right_eq box19941_24_gram53_checked box19941_24_gram56_checked

private def box19941_24_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram51_right.bind (run row19941Orientation.signs 5 0x803181b343b081b0b031))).map Grid.toRows)
private def box19941_24_gram57_run0 : Option (Grid 12) := box19941_24_gram57_run0Rows.map Grid.ofRows
private theorem box19941_24_gram57_run0_eq : (box19941_24_gram51_right.bind (run row19941Orientation.signs 5 0x803181b343b081b0b031)) = box19941_24_gram57_run0 := by decide +kernel

private theorem box19941_24_gram57_run : box19941_24_gram51_right.bind (run row19941Orientation.signs 5 0x803181b343b081b0b031) = box19941_24_gram57_run0 :=
  box19941_24_gram57_run0_eq

private def box19941_24_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram57_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram57_left : Option (Grid 12) := box19941_24_gram57_leftRows.map Grid.ofRows
private theorem box19941_24_gram57_left_eq : splitChild? row19941Orientation.signs box19941_24_gram57_run0 0 0 1 11 (37951765890127) false = box19941_24_gram57_left := by decide +kernel

private def box19941_24_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram57_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram57_right : Option (Grid 12) := box19941_24_gram57_rightRows.map Grid.ofRows
private theorem box19941_24_gram57_right_eq : splitChild? row19941Orientation.signs box19941_24_gram57_run0 0 0 1 11 (37951765890127) true = box19941_24_gram57_right := by decide +kernel

private def box19941_24_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram57_left.bind (run row19941Orientation.signs 13 0x60526571803161b050b481b3b65254b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram58_run0 : Option (Grid 12) := box19941_24_gram58_run0Rows.map Grid.ofRows
private theorem box19941_24_gram58_run0_eq : (box19941_24_gram57_left.bind (run row19941Orientation.signs 13 0x60526571803161b050b481b3b65254b140b1b671b251b731b031)) = box19941_24_gram58_run0 := by decide +kernel

private theorem box19941_24_gram58_run : box19941_24_gram57_left.bind (run row19941Orientation.signs 13 0x60526571803161b050b481b3b65254b140b1b671b251b731b031) = box19941_24_gram58_run0 :=
  box19941_24_gram58_run0_eq

private def box19941_24_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram58_run0 0 0 4 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram58_left : Option (Grid 12) := box19941_24_gram58_leftRows.map Grid.ofRows
private theorem box19941_24_gram58_left_eq : splitChild? row19941Orientation.signs box19941_24_gram58_run0 0 0 4 11 (37951765890127) false = box19941_24_gram58_left := by decide +kernel

private def box19941_24_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram58_run0 0 0 4 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram58_right : Option (Grid 12) := box19941_24_gram58_rightRows.map Grid.ofRows
private theorem box19941_24_gram58_right_eq : splitChild? row19941Orientation.signs box19941_24_gram58_run0 0 0 4 11 (37951765890127) true = box19941_24_gram58_right := by decide +kernel

private def box19941_24_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram58_left.bind (run row19941Orientation.signs 32 0x629092606094904390626052653260329031503164b06320321093b82153b94392436052653263b1534161b054ba93b850b4918484b34253b943b65254b143b142b140b1b210))).map Grid.toRows)
private def box19941_24_gram59_run0 : Option (Grid 12) := box19941_24_gram59_run0Rows.map Grid.ofRows
private theorem box19941_24_gram59_run0_eq : (box19941_24_gram58_left.bind (run row19941Orientation.signs 32 0x629092606094904390626052653260329031503164b06320321093b82153b94392436052653263b1534161b054ba93b850b4918484b34253b943b65254b143b142b140b1b210)) = box19941_24_gram59_run0 := by decide +kernel

private def box19941_24_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram59_run0.bind (run row19941Orientation.signs 3 0x629092606094))).map Grid.toRows)
private def box19941_24_gram59_run32 : Option (Grid 12) := box19941_24_gram59_run32Rows.map Grid.ofRows
private theorem box19941_24_gram59_run32_eq : (box19941_24_gram59_run0.bind (run row19941Orientation.signs 3 0x629092606094)) = box19941_24_gram59_run32 := by decide +kernel

private theorem box19941_24_gram59_run : box19941_24_gram58_left.bind (run row19941Orientation.signs 35 0x629092606094904390626052653260329031503164b06320321093b82153b94392436052653263b1534161b054ba93b850b4918484b34253b943b65254b143b142b140b1b210) = box19941_24_gram59_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x629092606094904390626052653260329031503164b06320321093b82153b94392436052653263b1534161b054ba93b850b4918484b34253b943b65254b143b142b140b1b210 box19941_24_gram59_run0_eq (box19941_24_gram59_run32_eq)

def box19941_24_gram59 : Tree 12 := .close 35 0x629092606094904390626052653260329031503164b06320321093b82153b94392436052653263b1534161b054ba93b850b4918484b34253b943b65254b143b142b140b1b210
private theorem box19941_24_gram59_checked : box19941_24_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram58_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram59_run (by decide +kernel)

private def box19941_24_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram58_right.bind (run row19941Orientation.signs 32 0x409880944093906293b86094b943924390439062603242b1903164b02130321093b842532153b94392436052653263b1534161b050b49384918484b34253b65254b143b142b140b1b67161b0b210))).map Grid.toRows)
private def box19941_24_gram60_run0 : Option (Grid 12) := box19941_24_gram60_run0Rows.map Grid.ofRows
private theorem box19941_24_gram60_run0_eq : (box19941_24_gram58_right.bind (run row19941Orientation.signs 32 0x409880944093906293b86094b943924390439062603242b1903164b02130321093b842532153b94392436052653263b1534161b050b49384918484b34253b65254b143b142b140b1b67161b0b210)) = box19941_24_gram60_run0 := by decide +kernel

private def box19941_24_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram60_run0.bind (run row19941Orientation.signs 7 0x409880944093906293b86094b943))).map Grid.toRows)
private def box19941_24_gram60_run32 : Option (Grid 12) := box19941_24_gram60_run32Rows.map Grid.ofRows
private theorem box19941_24_gram60_run32_eq : (box19941_24_gram60_run0.bind (run row19941Orientation.signs 7 0x409880944093906293b86094b943)) = box19941_24_gram60_run32 := by decide +kernel

private theorem box19941_24_gram60_run : box19941_24_gram58_right.bind (run row19941Orientation.signs 39 0x409880944093906293b86094b943924390439062603242b1903164b02130321093b842532153b94392436052653263b1534161b050b49384918484b34253b65254b143b142b140b1b67161b0b210) = box19941_24_gram60_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x409880944093906293b86094b943924390439062603242b1903164b02130321093b842532153b94392436052653263b1534161b050b49384918484b34253b65254b143b142b140b1b67161b0b210 box19941_24_gram60_run0_eq (box19941_24_gram60_run32_eq)

def box19941_24_gram60 : Tree 12 := .close 39 0x409880944093906293b86094b943924390439062603242b1903164b02130321093b842532153b94392436052653263b1534161b050b49384918484b34253b65254b143b142b140b1b67161b0b210
private theorem box19941_24_gram60_checked : box19941_24_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram58_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram60_run (by decide +kernel)

def box19941_24_gram58 : Tree 12 := .split 13 0x60526571803161b050b481b3b65254b140b1b671b251b731b031 4 11 (37951765890127) box19941_24_gram59 box19941_24_gram60
private theorem box19941_24_gram58_checked : box19941_24_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram58_run box19941_24_gram58_left_eq box19941_24_gram58_right_eq box19941_24_gram59_checked box19941_24_gram60_checked

private def box19941_24_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram57_right.bind (run row19941Orientation.signs 32 0x5096958690868694809464539543604390626052653263b1903186b064b061b0b64093b8b9439243b652605265326032b671635184b061b0b21032109384918484b3425321536052653285b150b1b67143515341803184b061b0652050b495a481b3b652a5b154b143b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_24_gram61_run0 : Option (Grid 12) := box19941_24_gram61_run0Rows.map Grid.ofRows
private theorem box19941_24_gram61_run0_eq : (box19941_24_gram57_right.bind (run row19941Orientation.signs 32 0x5096958690868694809464539543604390626052653263b1903186b064b061b0b64093b8b9439243b652605265326032b671635184b061b0b21032109384918484b3425321536052653285b150b1b67143515341803184b061b0652050b495a481b3b652a5b154b143b140b1b671b251b051b731b031)) = box19941_24_gram61_run0 := by decide +kernel

private def box19941_24_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram61_run0.bind (run row19941Orientation.signs 27 0x5096958690868694809464539543604390626052653263b1903186b064b061b0b64093b8b9439243b652605265326032b671635184b0))).map Grid.toRows)
private def box19941_24_gram61_run32 : Option (Grid 12) := box19941_24_gram61_run32Rows.map Grid.ofRows
private theorem box19941_24_gram61_run32_eq : (box19941_24_gram61_run0.bind (run row19941Orientation.signs 27 0x5096958690868694809464539543604390626052653263b1903186b064b061b0b64093b8b9439243b652605265326032b671635184b0)) = box19941_24_gram61_run32 := by decide +kernel

private theorem box19941_24_gram61_run : box19941_24_gram57_right.bind (run row19941Orientation.signs 59 0x5096958690868694809464539543604390626052653263b1903186b064b061b0b64093b8b9439243b652605265326032b671635184b061b0b21032109384918484b3425321536052653285b150b1b67143515341803184b061b0652050b495a481b3b652a5b154b143b140b1b671b251b051b731b031) = box19941_24_gram61_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x5096958690868694809464539543604390626052653263b1903186b064b061b0b64093b8b9439243b652605265326032b671635184b061b0b21032109384918484b3425321536052653285b150b1b67143515341803184b061b0652050b495a481b3b652a5b154b143b140b1b671b251b051b731b031 box19941_24_gram61_run0_eq (box19941_24_gram61_run32_eq)

def box19941_24_gram61 : Tree 12 := .close 59 0x5096958690868694809464539543604390626052653263b1903186b064b061b0b64093b8b9439243b652605265326032b671635184b061b0b21032109384918484b3425321536052653285b150b1b67143515341803184b061b0652050b495a481b3b652a5b154b143b140b1b671b251b051b731b031
private theorem box19941_24_gram61_checked : box19941_24_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram61_run (by decide +kernel)

def box19941_24_gram57 : Tree 12 := .split 5 0x803181b343b081b0b031 1 11 (37951765890127) box19941_24_gram58 box19941_24_gram61
private theorem box19941_24_gram57_checked : box19941_24_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram57_run box19941_24_gram57_left_eq box19941_24_gram57_right_eq box19941_24_gram58_checked box19941_24_gram61_checked

def box19941_24_gram51 : Tree 12 := .split 0 0x0 3 11 (-128860601135486) box19941_24_gram52 box19941_24_gram57
theorem box19941_24_gram51_checked : box19941_24_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram50_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram51_run box19941_24_gram51_left_eq box19941_24_gram51_right_eq box19941_24_gram52_checked box19941_24_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
