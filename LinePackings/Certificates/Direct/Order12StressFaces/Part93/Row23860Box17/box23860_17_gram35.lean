module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.Bounds

/-! # Gram checks for row 23860 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_17_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram5_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_17_gram35_run0 : Option (Grid 12) := box23860_17_gram35_run0Rows.map Grid.ofRows
private theorem box23860_17_gram35_run0_eq : (box23860_17_gram5_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_17_gram35_run0 := by decide +kernel

private theorem box23860_17_gram35_run : box23860_17_gram5_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_17_gram35_run0 :=
  box23860_17_gram35_run0_eq

private def box23860_17_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram35_run0 0 0 0 5 (186592525021773) false).map Grid.toRows)
private def box23860_17_gram35_left : Option (Grid 12) := box23860_17_gram35_leftRows.map Grid.ofRows
private theorem box23860_17_gram35_left_eq : splitChild? row23860Orientation.signs box23860_17_gram35_run0 0 0 0 5 (186592525021773) false = box23860_17_gram35_left := by decide +kernel

private def box23860_17_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram35_run0 0 0 0 5 (186592525021773) true).map Grid.toRows)
private def box23860_17_gram35_right : Option (Grid 12) := box23860_17_gram35_rightRows.map Grid.ofRows
private theorem box23860_17_gram35_right_eq : splitChild? row23860Orientation.signs box23860_17_gram35_run0 0 0 0 5 (186592525021773) true = box23860_17_gram35_right := by decide +kernel

private def box23860_17_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram35_left.bind (run row23860Orientation.signs 9 0x215321303210738560527032215065405310))).map Grid.toRows)
private def box23860_17_gram36_run0 : Option (Grid 12) := box23860_17_gram36_run0Rows.map Grid.ofRows
private theorem box23860_17_gram36_run0_eq : (box23860_17_gram35_left.bind (run row23860Orientation.signs 9 0x215321303210738560527032215065405310)) = box23860_17_gram36_run0 := by decide +kernel

private theorem box23860_17_gram36_run : box23860_17_gram35_left.bind (run row23860Orientation.signs 9 0x215321303210738560527032215065405310) = box23860_17_gram36_run0 :=
  box23860_17_gram36_run0_eq

private def box23860_17_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram36_run0 0 0 1 11 (102971042530932) false).map Grid.toRows)
private def box23860_17_gram36_left : Option (Grid 12) := box23860_17_gram36_leftRows.map Grid.ofRows
private theorem box23860_17_gram36_left_eq : splitChild? row23860Orientation.signs box23860_17_gram36_run0 0 0 1 11 (102971042530932) false = box23860_17_gram36_left := by decide +kernel

private def box23860_17_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram36_run0 0 0 1 11 (102971042530932) true).map Grid.toRows)
private def box23860_17_gram36_right : Option (Grid 12) := box23860_17_gram36_rightRows.map Grid.ofRows
private theorem box23860_17_gram36_right_eq : splitChild? row23860Orientation.signs box23860_17_gram36_run0 0 0 1 11 (102971042530932) true = box23860_17_gram36_right := by decide +kernel

private def box23860_17_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram36_left.bind (run row23860Orientation.signs 7 0x64b0405161b554b1b05121303210))).map Grid.toRows)
private def box23860_17_gram37_run0 : Option (Grid 12) := box23860_17_gram37_run0Rows.map Grid.ofRows
private theorem box23860_17_gram37_run0_eq : (box23860_17_gram36_left.bind (run row23860Orientation.signs 7 0x64b0405161b554b1b05121303210)) = box23860_17_gram37_run0 := by decide +kernel

private theorem box23860_17_gram37_run : box23860_17_gram36_left.bind (run row23860Orientation.signs 7 0x64b0405161b554b1b05121303210) = box23860_17_gram37_run0 :=
  box23860_17_gram37_run0_eq

private def box23860_17_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram37_run0 0 0 0 5 (176332384382205) false).map Grid.toRows)
private def box23860_17_gram37_left : Option (Grid 12) := box23860_17_gram37_leftRows.map Grid.ofRows
private theorem box23860_17_gram37_left_eq : splitChild? row23860Orientation.signs box23860_17_gram37_run0 0 0 0 5 (176332384382205) false = box23860_17_gram37_left := by decide +kernel

private def box23860_17_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram37_run0 0 0 0 5 (176332384382205) true).map Grid.toRows)
private def box23860_17_gram37_right : Option (Grid 12) := box23860_17_gram37_rightRows.map Grid.ofRows
private theorem box23860_17_gram37_right_eq : splitChild? row23860Orientation.signs box23860_17_gram37_run0 0 0 0 5 (176332384382205) true = box23860_17_gram37_right := by decide +kernel

private def box23860_17_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram37_left.bind (run row23860Orientation.signs 32 0x97a4974074a994a797a497537532946095407420321074a994a795b6738597a497534253605275324251b96094609540654021307420321095b6738542537053605275324251654194b064b061b0b960213032107385605275324351b05140513250215065405310))).map Grid.toRows)
private def box23860_17_gram38_run0 : Option (Grid 12) := box23860_17_gram38_run0Rows.map Grid.ofRows
private theorem box23860_17_gram38_run0_eq : (box23860_17_gram37_left.bind (run row23860Orientation.signs 32 0x97a4974074a994a797a497537532946095407420321074a994a795b6738597a497534253605275324251b96094609540654021307420321095b6738542537053605275324251654194b064b061b0b960213032107385605275324351b05140513250215065405310)) = box23860_17_gram38_run0 := by decide +kernel

private def box23860_17_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram38_run0.bind (run row23860Orientation.signs 20 0x97a4974074a994a797a497537532946095407420321074a994a795b6738597a49753425360527532))).map Grid.toRows)
private def box23860_17_gram38_run32 : Option (Grid 12) := box23860_17_gram38_run32Rows.map Grid.ofRows
private theorem box23860_17_gram38_run32_eq : (box23860_17_gram38_run0.bind (run row23860Orientation.signs 20 0x97a4974074a994a797a497537532946095407420321074a994a795b6738597a49753425360527532)) = box23860_17_gram38_run32 := by decide +kernel

private theorem box23860_17_gram38_run : box23860_17_gram37_left.bind (run row23860Orientation.signs 52 0x97a4974074a994a797a497537532946095407420321074a994a795b6738597a497534253605275324251b96094609540654021307420321095b6738542537053605275324251654194b064b061b0b960213032107385605275324351b05140513250215065405310) = box23860_17_gram38_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x97a4974074a994a797a497537532946095407420321074a994a795b6738597a497534253605275324251b96094609540654021307420321095b6738542537053605275324251654194b064b061b0b960213032107385605275324351b05140513250215065405310 box23860_17_gram38_run0_eq (box23860_17_gram38_run32_eq)

def box23860_17_gram38 : Tree 12 := .close 52 0x97a4974074a994a797a497537532946095407420321074a994a795b6738597a497534253605275324251b96094609540654021307420321095b6738542537053605275324251654194b064b061b0b960213032107385605275324351b05140513250215065405310
private theorem box23860_17_gram38_checked : box23860_17_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram37_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram38_run (by decide +kernel)

private def box23860_17_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram37_right.bind (run row23860Orientation.signs 23 0x73857532843073857532a2437385a5b480b4a3944253753294b0b9603210738575324351b0514051325021505310))).map Grid.toRows)
private def box23860_17_gram39_run0 : Option (Grid 12) := box23860_17_gram39_run0Rows.map Grid.ofRows
private theorem box23860_17_gram39_run0_eq : (box23860_17_gram37_right.bind (run row23860Orientation.signs 23 0x73857532843073857532a2437385a5b480b4a3944253753294b0b9603210738575324351b0514051325021505310)) = box23860_17_gram39_run0 := by decide +kernel

private theorem box23860_17_gram39_run : box23860_17_gram37_right.bind (run row23860Orientation.signs 23 0x73857532843073857532a2437385a5b480b4a3944253753294b0b9603210738575324351b0514051325021505310) = box23860_17_gram39_run0 :=
  box23860_17_gram39_run0_eq

private def box23860_17_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram39_run0 0 0 1 11 (97242680792129) false).map Grid.toRows)
private def box23860_17_gram39_left : Option (Grid 12) := box23860_17_gram39_leftRows.map Grid.ofRows
private theorem box23860_17_gram39_left_eq : splitChild? row23860Orientation.signs box23860_17_gram39_run0 0 0 1 11 (97242680792129) false = box23860_17_gram39_left := by decide +kernel

private def box23860_17_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram39_run0 0 0 1 11 (97242680792129) true).map Grid.toRows)
private def box23860_17_gram39_right : Option (Grid 12) := box23860_17_gram39_rightRows.map Grid.ofRows
private theorem box23860_17_gram39_right_eq : splitChild? row23860Orientation.signs box23860_17_gram39_run0 0 0 1 11 (97242680792129) true = box23860_17_gram39_right := by decide +kernel

private def box23860_17_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram39_left.bind (run row23860Orientation.signs 30 0x43a9a375a54343a9a3957385a375a543753285b132408130738580b4a394753243514051954194b091b0b9608430738580b4425385b184b154b1b051))).map Grid.toRows)
private def box23860_17_gram40_run0 : Option (Grid 12) := box23860_17_gram40_run0Rows.map Grid.ofRows
private theorem box23860_17_gram40_run0_eq : (box23860_17_gram39_left.bind (run row23860Orientation.signs 30 0x43a9a375a54343a9a3957385a375a543753285b132408130738580b4a394753243514051954194b091b0b9608430738580b4425385b184b154b1b051)) = box23860_17_gram40_run0 := by decide +kernel

private theorem box23860_17_gram40_run : box23860_17_gram39_left.bind (run row23860Orientation.signs 30 0x43a9a375a54343a9a3957385a375a543753285b132408130738580b4a394753243514051954194b091b0b9608430738580b4425385b184b154b1b051) = box23860_17_gram40_run0 :=
  box23860_17_gram40_run0_eq

def box23860_17_gram40 : Tree 12 := .close 30 0x43a9a375a54343a9a3957385a375a543753285b132408130738580b4a394753243514051954194b091b0b9608430738580b4425385b184b154b1b051
private theorem box23860_17_gram40_checked : box23860_17_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram39_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram40_run (by decide +kernel)

private def box23860_17_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram39_right.bind (run row23860Orientation.signs 32 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b3406340324084308130a3b974a943a994a795b697a5a3957385a37580b497534253a543a2436052753285b184b1654194b064b061b0b960ba409540324084308130742095b67385a37580b4a3944253a543a0726052753243514051654194b064b061b0b9608430b31061b5738580b470536052753285b165b184b154b1b05161b0))).map Grid.toRows)
private def box23860_17_gram41_run0 : Option (Grid 12) := box23860_17_gram41_run0Rows.map Grid.ofRows
private theorem box23860_17_gram41_run0_eq : (box23860_17_gram39_right.bind (run row23860Orientation.signs 32 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b3406340324084308130a3b974a943a994a795b697a5a3957385a37580b497534253a543a2436052753285b184b1654194b064b061b0b960ba409540324084308130742095b67385a37580b4a3944253a543a0726052753243514051654194b064b061b0b9608430b31061b5738580b470536052753285b165b184b154b1b05161b0)) = box23860_17_gram41_run0 := by decide +kernel

private def box23860_17_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram41_run0.bind (run row23860Orientation.signs 32 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b3406340324084308130a3b974a943a994a795b697a5a3957385a37580b497534253a543a2436052753285b184b1654194b064b061b0b960ba409540324084308130))).map Grid.toRows)
private def box23860_17_gram41_run32 : Option (Grid 12) := box23860_17_gram41_run32Rows.map Grid.ofRows
private theorem box23860_17_gram41_run32_eq : (box23860_17_gram41_run0.bind (run row23860Orientation.signs 32 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b3406340324084308130a3b974a943a994a795b697a5a3957385a37580b497534253a543a2436052753285b184b1654194b064b061b0b960ba409540324084308130)) = box23860_17_gram41_run32 := by decide +kernel

private def box23860_17_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram41_run32.bind (run row23860Orientation.signs 32 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b340))).map Grid.toRows)
private def box23860_17_gram41_run64 : Option (Grid 12) := box23860_17_gram41_run64Rows.map Grid.ofRows
private theorem box23860_17_gram41_run64_eq : (box23860_17_gram41_run32.bind (run row23860Orientation.signs 32 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b340)) = box23860_17_gram41_run64 := by decide +kernel

private theorem box23860_17_gram41_run : box23860_17_gram39_right.bind (run row23860Orientation.signs 96 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b3406340324084308130a3b974a943a994a795b697a5a3957385a37580b497534253a543a2436052753285b184b1654194b064b061b0b960ba409540324084308130742095b67385a37580b4a3944253a543a0726052753243514051654194b064b061b0b9608430b31061b5738580b470536052753285b165b184b154b1b05161b0) = box23860_17_gram41_run64 :=
  run_from_eq row23860Orientation.signs 32 64 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b3406340324084308130a3b974a943a994a795b697a5a3957385a37580b497534253a543a2436052753285b184b1654194b064b061b0b960ba409540324084308130742095b67385a37580b4a3944253a543a0726052753243514051654194b064b061b0b9608430b31061b5738580b470536052753285b165b184b154b1b05161b0 box23860_17_gram41_run0_eq (run_from_eq row23860Orientation.signs 32 32 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b3406340324084308130a3b974a943a994a795b697a5a3957385a37580b497534253a543a2436052753285b184b1654194b064b061b0b960ba409540324084308130 box23860_17_gram41_run32_eq (box23860_17_gram41_run64_eq))

def box23860_17_gram41 : Tree 12 := .close 96 0x8097908798a597a59785a875987580b497a470a4a06498b395a394a3a693a643a5439543a0439043a07260526342753285b184b16541534164b061b0b960b3406340324084308130a3b974a943a994a795b697a5a3957385a37580b497534253a543a2436052753285b184b1654194b064b061b0b960ba409540324084308130742095b67385a37580b4a3944253a543a0726052753243514051654194b064b061b0b9608430b31061b5738580b470536052753285b165b184b154b1b05161b0
private theorem box23860_17_gram41_checked : box23860_17_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram39_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram41_run (by decide +kernel)

def box23860_17_gram39 : Tree 12 := .split 23 0x73857532843073857532a2437385a5b480b4a3944253753294b0b9603210738575324351b0514051325021505310 1 11 (97242680792129) box23860_17_gram40 box23860_17_gram41
private theorem box23860_17_gram39_checked : box23860_17_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram37_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram39_run box23860_17_gram39_left_eq box23860_17_gram39_right_eq box23860_17_gram40_checked box23860_17_gram41_checked

def box23860_17_gram37 : Tree 12 := .split 7 0x64b0405161b554b1b05121303210 0 5 (176332384382205) box23860_17_gram38 box23860_17_gram39
private theorem box23860_17_gram37_checked : box23860_17_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram36_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram37_run box23860_17_gram37_left_eq box23860_17_gram37_right_eq box23860_17_gram38_checked box23860_17_gram39_checked

private def box23860_17_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram36_right.bind (run row23860Orientation.signs 13 0xa5b495b64051654194b064b061b0b96061b554b1b05121303210))).map Grid.toRows)
private def box23860_17_gram42_run0 : Option (Grid 12) := box23860_17_gram42_run0Rows.map Grid.ofRows
private theorem box23860_17_gram42_run0_eq : (box23860_17_gram36_right.bind (run row23860Orientation.signs 13 0xa5b495b64051654194b064b061b0b96061b554b1b05121303210)) = box23860_17_gram42_run0 := by decide +kernel

private theorem box23860_17_gram42_run : box23860_17_gram36_right.bind (run row23860Orientation.signs 13 0xa5b495b64051654194b064b061b0b96061b554b1b05121303210) = box23860_17_gram42_run0 :=
  box23860_17_gram42_run0_eq

private def box23860_17_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram42_run0 0 0 0 5 (176332384382205) false).map Grid.toRows)
private def box23860_17_gram42_left : Option (Grid 12) := box23860_17_gram42_leftRows.map Grid.ofRows
private theorem box23860_17_gram42_left_eq : splitChild? row23860Orientation.signs box23860_17_gram42_run0 0 0 0 5 (176332384382205) false = box23860_17_gram42_left := by decide +kernel

private def box23860_17_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram42_run0 0 0 0 5 (176332384382205) true).map Grid.toRows)
private def box23860_17_gram42_right : Option (Grid 12) := box23860_17_gram42_rightRows.map Grid.ofRows
private theorem box23860_17_gram42_right_eq : splitChild? row23860Orientation.signs box23860_17_gram42_run0 0 0 0 5 (176332384382205) true = box23860_17_gram42_right := by decide +kernel

private def box23860_17_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram42_left.bind (run row23860Orientation.signs 32 0x94a797a497537532946095407420321074a994a795b6738597a497537532425194b064b0b96095604260213074203210738595b37053605275324261b3514251b051405132502150954065405310))).map Grid.toRows)
private def box23860_17_gram43_run0 : Option (Grid 12) := box23860_17_gram43_run0Rows.map Grid.ofRows
private theorem box23860_17_gram43_run0_eq : (box23860_17_gram42_left.bind (run row23860Orientation.signs 32 0x94a797a497537532946095407420321074a994a795b6738597a497537532425194b064b0b96095604260213074203210738595b37053605275324261b3514251b051405132502150954065405310)) = box23860_17_gram43_run0 := by decide +kernel

private def box23860_17_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram43_run0.bind (run row23860Orientation.signs 7 0x94a797a497537532946095407420))).map Grid.toRows)
private def box23860_17_gram43_run32 : Option (Grid 12) := box23860_17_gram43_run32Rows.map Grid.ofRows
private theorem box23860_17_gram43_run32_eq : (box23860_17_gram43_run0.bind (run row23860Orientation.signs 7 0x94a797a497537532946095407420)) = box23860_17_gram43_run32 := by decide +kernel

private theorem box23860_17_gram43_run : box23860_17_gram42_left.bind (run row23860Orientation.signs 39 0x94a797a497537532946095407420321074a994a795b6738597a497537532425194b064b0b96095604260213074203210738595b37053605275324261b3514251b051405132502150954065405310) = box23860_17_gram43_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x94a797a497537532946095407420321074a994a795b6738597a497537532425194b064b0b96095604260213074203210738595b37053605275324261b3514251b051405132502150954065405310 box23860_17_gram43_run0_eq (box23860_17_gram43_run32_eq)

def box23860_17_gram43 : Tree 12 := .close 39 0x94a797a497537532946095407420321074a994a795b6738597a497537532425194b064b0b96095604260213074203210738595b37053605275324261b3514251b051405132502150954065405310
private theorem box23860_17_gram43_checked : box23860_17_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram42_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram43_run (by decide +kernel)

private def box23860_17_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram42_right.bind (run row23860Orientation.signs 32 0x63a9a375a543a532a640a3b9a0b9a395a543a072ba4095b6a395738595b37053a543a243a0727532b960426095b67385a394a243a372635260527532654194b064b061b0b96032107385425370536052b3514351b05132502150954065405310))).map Grid.toRows)
private def box23860_17_gram44_run0 : Option (Grid 12) := box23860_17_gram44_run0Rows.map Grid.ofRows
private theorem box23860_17_gram44_run0_eq : (box23860_17_gram42_right.bind (run row23860Orientation.signs 32 0x63a9a375a543a532a640a3b9a0b9a395a543a072ba4095b6a395738595b37053a543a243a0727532b960426095b67385a394a243a372635260527532654194b064b061b0b96032107385425370536052b3514351b05132502150954065405310)) = box23860_17_gram44_run0 := by decide +kernel

private def box23860_17_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram44_run0.bind (run row23860Orientation.signs 16 0x63a9a375a543a532a640a3b9a0b9a395a543a072ba4095b6a395738595b37053))).map Grid.toRows)
private def box23860_17_gram44_run32 : Option (Grid 12) := box23860_17_gram44_run32Rows.map Grid.ofRows
private theorem box23860_17_gram44_run32_eq : (box23860_17_gram44_run0.bind (run row23860Orientation.signs 16 0x63a9a375a543a532a640a3b9a0b9a395a543a072ba4095b6a395738595b37053)) = box23860_17_gram44_run32 := by decide +kernel

private theorem box23860_17_gram44_run : box23860_17_gram42_right.bind (run row23860Orientation.signs 48 0x63a9a375a543a532a640a3b9a0b9a395a543a072ba4095b6a395738595b37053a543a243a0727532b960426095b67385a394a243a372635260527532654194b064b061b0b96032107385425370536052b3514351b05132502150954065405310) = box23860_17_gram44_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x63a9a375a543a532a640a3b9a0b9a395a543a072ba4095b6a395738595b37053a543a243a0727532b960426095b67385a394a243a372635260527532654194b064b061b0b96032107385425370536052b3514351b05132502150954065405310 box23860_17_gram44_run0_eq (box23860_17_gram44_run32_eq)

def box23860_17_gram44 : Tree 12 := .close 48 0x63a9a375a543a532a640a3b9a0b9a395a543a072ba4095b6a395738595b37053a543a243a0727532b960426095b67385a394a243a372635260527532654194b064b061b0b96032107385425370536052b3514351b05132502150954065405310
private theorem box23860_17_gram44_checked : box23860_17_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram42_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram44_run (by decide +kernel)

def box23860_17_gram42 : Tree 12 := .split 13 0xa5b495b64051654194b064b061b0b96061b554b1b05121303210 0 5 (176332384382205) box23860_17_gram43 box23860_17_gram44
private theorem box23860_17_gram42_checked : box23860_17_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram36_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram42_run box23860_17_gram42_left_eq box23860_17_gram42_right_eq box23860_17_gram43_checked box23860_17_gram44_checked

def box23860_17_gram36 : Tree 12 := .split 9 0x215321303210738560527032215065405310 1 11 (102971042530932) box23860_17_gram37 box23860_17_gram42
private theorem box23860_17_gram36_checked : box23860_17_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram35_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram36_run box23860_17_gram36_left_eq box23860_17_gram36_right_eq box23860_17_gram37_checked box23860_17_gram42_checked

private theorem box23860_17_gram45_run : box23860_17_gram35_right.bind (run row23860Orientation.signs 0 0x0) = box23860_17_gram35_right :=
  run_from_zero row23860Orientation.signs 0 box23860_17_gram35_right

private def box23860_17_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram35_right 0 0 1 11 (102971042530932) false).map Grid.toRows)
private def box23860_17_gram45_left : Option (Grid 12) := box23860_17_gram45_leftRows.map Grid.ofRows
private theorem box23860_17_gram45_left_eq : splitChild? row23860Orientation.signs box23860_17_gram35_right 0 0 1 11 (102971042530932) false = box23860_17_gram45_left := by decide +kernel

private def box23860_17_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram35_right 0 0 1 11 (102971042530932) true).map Grid.toRows)
private def box23860_17_gram45_right : Option (Grid 12) := box23860_17_gram45_rightRows.map Grid.ofRows
private theorem box23860_17_gram45_right_eq : splitChild? row23860Orientation.signs box23860_17_gram35_right 0 0 1 11 (102971042530932) true = box23860_17_gram45_right := by decide +kernel

private def box23860_17_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram45_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_17_gram46_run0 : Option (Grid 12) := box23860_17_gram46_run0Rows.map Grid.ofRows
private theorem box23860_17_gram46_run0_eq : (box23860_17_gram45_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_17_gram46_run0 := by decide +kernel

private theorem box23860_17_gram46_run : box23860_17_gram45_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_17_gram46_run0 :=
  box23860_17_gram46_run0_eq

private def box23860_17_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram46_run0 0 0 0 5 (196852665661340) false).map Grid.toRows)
private def box23860_17_gram46_left : Option (Grid 12) := box23860_17_gram46_leftRows.map Grid.ofRows
private theorem box23860_17_gram46_left_eq : splitChild? row23860Orientation.signs box23860_17_gram46_run0 0 0 0 5 (196852665661340) false = box23860_17_gram46_left := by decide +kernel

private def box23860_17_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram46_run0 0 0 0 5 (196852665661340) true).map Grid.toRows)
private def box23860_17_gram46_right : Option (Grid 12) := box23860_17_gram46_rightRows.map Grid.ofRows
private theorem box23860_17_gram46_right_eq : splitChild? row23860Orientation.signs box23860_17_gram46_run0 0 0 0 5 (196852665661340) true = box23860_17_gram46_right := by decide +kernel

private def box23860_17_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram46_left.bind (run row23860Orientation.signs 10 0xa5413210a1436052435140512150654095305310))).map Grid.toRows)
private def box23860_17_gram47_run0 : Option (Grid 12) := box23860_17_gram47_run0Rows.map Grid.ofRows
private theorem box23860_17_gram47_run0_eq : (box23860_17_gram46_left.bind (run row23860Orientation.signs 10 0xa5413210a1436052435140512150654095305310)) = box23860_17_gram47_run0 := by decide +kernel

private theorem box23860_17_gram47_run : box23860_17_gram46_left.bind (run row23860Orientation.signs 10 0xa5413210a1436052435140512150654095305310) = box23860_17_gram47_run0 :=
  box23860_17_gram47_run0_eq

private def box23860_17_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram47_run0 0 0 1 11 (97242680792129) false).map Grid.toRows)
private def box23860_17_gram47_left : Option (Grid 12) := box23860_17_gram47_leftRows.map Grid.ofRows
private theorem box23860_17_gram47_left_eq : splitChild? row23860Orientation.signs box23860_17_gram47_run0 0 0 1 11 (97242680792129) false = box23860_17_gram47_left := by decide +kernel

private def box23860_17_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram47_run0 0 0 1 11 (97242680792129) true).map Grid.toRows)
private def box23860_17_gram47_right : Option (Grid 12) := box23860_17_gram47_rightRows.map Grid.ofRows
private theorem box23860_17_gram47_right_eq : splitChild? row23860Orientation.signs box23860_17_gram47_run0 0 0 1 11 (97242680792129) true = box23860_17_gram47_right := by decide +kernel

private def box23860_17_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram47_left.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a853a543a3b9a395a543ba40a395a07275327032a5439543a2437385a39442534351405194b0b960b31085b154b1b051))).map Grid.toRows)
private def box23860_17_gram48_run0 : Option (Grid 12) := box23860_17_gram48_run0Rows.map Grid.ofRows
private theorem box23860_17_gram48_run0_eq : (box23860_17_gram47_left.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a853a543a3b9a395a543ba40a395a07275327032a5439543a2437385a39442534351405194b0b960b31085b154b1b051)) = box23860_17_gram48_run0 := by decide +kernel

private theorem box23860_17_gram48_run : box23860_17_gram47_left.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a853a543a3b9a395a543ba40a395a07275327032a5439543a2437385a39442534351405194b0b960b31085b154b1b051) = box23860_17_gram48_run0 :=
  box23860_17_gram48_run0_eq

def box23860_17_gram48 : Tree 12 := .close 27 0x43a9a3b8a875a853a543a3b9a395a543ba40a395a07275327032a5439543a2437385a39442534351405194b0b960b31085b154b1b051
private theorem box23860_17_gram48_checked : box23860_17_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram47_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram48_run (by decide +kernel)

private def box23860_17_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram47_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753294a0ba90ba40a3b9a0b9a395a543a072ba40a395a054a543a243a0727032954194b03240a394ba6498b34253a243a3724351405194b064b091b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_17_gram49_run0 : Option (Grid 12) := box23860_17_gram49_run0Rows.map Grid.ofRows
private theorem box23860_17_gram49_run0_eq : (box23860_17_gram47_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753294a0ba90ba40a3b9a0b9a395a543a072ba40a395a054a543a243a0727032954194b03240a394ba6498b34253a243a3724351405194b064b091b0b9603240b3107385425385b154b1b051)) = box23860_17_gram49_run0 := by decide +kernel

private def box23860_17_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram49_run0.bind (run row23860Orientation.signs 12 0x43a9a3b8a895a875a5439543753294a0ba90ba40a3b9a0b9))).map Grid.toRows)
private def box23860_17_gram49_run32 : Option (Grid 12) := box23860_17_gram49_run32Rows.map Grid.ofRows
private theorem box23860_17_gram49_run32_eq : (box23860_17_gram49_run0.bind (run row23860Orientation.signs 12 0x43a9a3b8a895a875a5439543753294a0ba90ba40a3b9a0b9)) = box23860_17_gram49_run32 := by decide +kernel

private theorem box23860_17_gram49_run : box23860_17_gram47_right.bind (run row23860Orientation.signs 44 0x43a9a3b8a895a875a5439543753294a0ba90ba40a3b9a0b9a395a543a072ba40a395a054a543a243a0727032954194b03240a394ba6498b34253a243a3724351405194b064b091b0b9603240b3107385425385b154b1b051) = box23860_17_gram49_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0x43a9a3b8a895a875a5439543753294a0ba90ba40a3b9a0b9a395a543a072ba40a395a054a543a243a0727032954194b03240a394ba6498b34253a243a3724351405194b064b091b0b9603240b3107385425385b154b1b051 box23860_17_gram49_run0_eq (box23860_17_gram49_run32_eq)

def box23860_17_gram49 : Tree 12 := .close 44 0x43a9a3b8a895a875a5439543753294a0ba90ba40a3b9a0b9a395a543a072ba40a395a054a543a243a0727032954194b03240a394ba6498b34253a243a3724351405194b064b091b0b9603240b3107385425385b154b1b051
private theorem box23860_17_gram49_checked : box23860_17_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram47_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram49_run (by decide +kernel)

def box23860_17_gram47 : Tree 12 := .split 10 0xa5413210a1436052435140512150654095305310 1 11 (97242680792129) box23860_17_gram48 box23860_17_gram49
private theorem box23860_17_gram47_checked : box23860_17_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram46_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram47_run box23860_17_gram47_left_eq box23860_17_gram47_right_eq box23860_17_gram48_checked box23860_17_gram49_checked

private def box23860_17_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram46_right.bind (run row23860Orientation.signs 17 0xa243a372321042532153a243a372a541324073854253a14343514051215095305310))).map Grid.toRows)
private def box23860_17_gram50_run0 : Option (Grid 12) := box23860_17_gram50_run0Rows.map Grid.ofRows
private theorem box23860_17_gram50_run0_eq : (box23860_17_gram46_right.bind (run row23860Orientation.signs 17 0xa243a372321042532153a243a372a541324073854253a14343514051215095305310)) = box23860_17_gram50_run0 := by decide +kernel

private theorem box23860_17_gram50_run : box23860_17_gram46_right.bind (run row23860Orientation.signs 17 0xa243a372321042532153a243a372a541324073854253a14343514051215095305310) = box23860_17_gram50_run0 :=
  box23860_17_gram50_run0_eq

private def box23860_17_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram50_run0 0 0 1 11 (97242680792129) false).map Grid.toRows)
private def box23860_17_gram50_left : Option (Grid 12) := box23860_17_gram50_leftRows.map Grid.ofRows
private theorem box23860_17_gram50_left_eq : splitChild? row23860Orientation.signs box23860_17_gram50_run0 0 0 1 11 (97242680792129) false = box23860_17_gram50_left := by decide +kernel

private def box23860_17_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram50_run0 0 0 1 11 (97242680792129) true).map Grid.toRows)
private def box23860_17_gram50_right : Option (Grid 12) := box23860_17_gram50_rightRows.map Grid.ofRows
private theorem box23860_17_gram50_right_eq : splitChild? row23860Orientation.signs box23860_17_gram50_run0 0 0 1 11 (97242680792129) true = box23860_17_gram50_right := by decide +kernel

private def box23860_17_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram50_left.bind (run row23860Orientation.signs 30 0x43a9a3b8a895a87598b3a543a3b9ba40a395a543a043a0727032a395a543a2433240a395a3944253a54395434351405194b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_17_gram51_run0 : Option (Grid 12) := box23860_17_gram51_run0Rows.map Grid.ofRows
private theorem box23860_17_gram51_run0_eq : (box23860_17_gram50_left.bind (run row23860Orientation.signs 30 0x43a9a3b8a895a87598b3a543a3b9ba40a395a543a043a0727032a395a543a2433240a395a3944253a54395434351405194b0b96085b154b1b351b051)) = box23860_17_gram51_run0 := by decide +kernel

private theorem box23860_17_gram51_run : box23860_17_gram50_left.bind (run row23860Orientation.signs 30 0x43a9a3b8a895a87598b3a543a3b9ba40a395a543a043a0727032a395a543a2433240a395a3944253a54395434351405194b0b96085b154b1b351b051) = box23860_17_gram51_run0 :=
  box23860_17_gram51_run0_eq

def box23860_17_gram51 : Tree 12 := .close 30 0x43a9a3b8a895a87598b3a543a3b9ba40a395a543a043a0727032a395a543a2433240a395a3944253a54395434351405194b0b96085b154b1b351b051
private theorem box23860_17_gram51_checked : box23860_17_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram50_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram51_run (by decide +kernel)

private def box23860_17_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram50_right.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875987595a3a543a3b9a3b897a5a895a87598b3a543b960ba40a395a094a543a043a072a395a5439543a24360427532703294b0b9603240a395a3944253a5439543a372604243514051953194b091b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_17_gram52_run0 : Option (Grid 12) := box23860_17_gram52_run0Rows.map Grid.ofRows
private theorem box23860_17_gram52_run0_eq : (box23860_17_gram50_right.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875987595a3a543a3b9a3b897a5a895a87598b3a543b960ba40a395a094a543a043a072a395a5439543a24360427532703294b0b9603240a395a3944253a5439543a372604243514051953194b091b0b9603240425385b154b1b351b051)) = box23860_17_gram52_run0 := by decide +kernel

private def box23860_17_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram52_run0.bind (run row23860Orientation.signs 23 0xa59895a7a587958798a597a5a8959785a875987595a3a543a3b9a3b897a5a895a87598b3a543b960ba40a395a094))).map Grid.toRows)
private def box23860_17_gram52_run32 : Option (Grid 12) := box23860_17_gram52_run32Rows.map Grid.ofRows
private theorem box23860_17_gram52_run32_eq : (box23860_17_gram52_run0.bind (run row23860Orientation.signs 23 0xa59895a7a587958798a597a5a8959785a875987595a3a543a3b9a3b897a5a895a87598b3a543b960ba40a395a094)) = box23860_17_gram52_run32 := by decide +kernel

private theorem box23860_17_gram52_run : box23860_17_gram50_right.bind (run row23860Orientation.signs 55 0xa59895a7a587958798a597a5a8959785a875987595a3a543a3b9a3b897a5a895a87598b3a543b960ba40a395a094a543a043a072a395a5439543a24360427532703294b0b9603240a395a3944253a5439543a372604243514051953194b091b0b9603240425385b154b1b351b051) = box23860_17_gram52_run32 :=
  run_from_eq row23860Orientation.signs 32 23 0xa59895a7a587958798a597a5a8959785a875987595a3a543a3b9a3b897a5a895a87598b3a543b960ba40a395a094a543a043a072a395a5439543a24360427532703294b0b9603240a395a3944253a5439543a372604243514051953194b091b0b9603240425385b154b1b351b051 box23860_17_gram52_run0_eq (box23860_17_gram52_run32_eq)

def box23860_17_gram52 : Tree 12 := .close 55 0xa59895a7a587958798a597a5a8959785a875987595a3a543a3b9a3b897a5a895a87598b3a543b960ba40a395a094a543a043a072a395a5439543a24360427532703294b0b9603240a395a3944253a5439543a372604243514051953194b091b0b9603240425385b154b1b351b051
private theorem box23860_17_gram52_checked : box23860_17_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram50_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram52_run (by decide +kernel)

def box23860_17_gram50 : Tree 12 := .split 17 0xa243a372321042532153a243a372a541324073854253a14343514051215095305310 1 11 (97242680792129) box23860_17_gram51 box23860_17_gram52
private theorem box23860_17_gram50_checked : box23860_17_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram46_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram50_run box23860_17_gram50_left_eq box23860_17_gram50_right_eq box23860_17_gram51_checked box23860_17_gram52_checked

def box23860_17_gram46 : Tree 12 := .split 1 0x54b1 0 5 (196852665661340) box23860_17_gram47 box23860_17_gram50
private theorem box23860_17_gram46_checked : box23860_17_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram45_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram46_run box23860_17_gram46_left_eq box23860_17_gram46_right_eq box23860_17_gram47_checked box23860_17_gram50_checked

private def box23860_17_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram45_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_17_gram53_run0 : Option (Grid 12) := box23860_17_gram53_run0Rows.map Grid.ofRows
private theorem box23860_17_gram53_run0_eq : (box23860_17_gram45_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_17_gram53_run0 := by decide +kernel

private theorem box23860_17_gram53_run : box23860_17_gram45_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_17_gram53_run0 :=
  box23860_17_gram53_run0_eq

private def box23860_17_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram53_run0 0 0 0 5 (196852665661340) false).map Grid.toRows)
private def box23860_17_gram53_left : Option (Grid 12) := box23860_17_gram53_leftRows.map Grid.ofRows
private theorem box23860_17_gram53_left_eq : splitChild? row23860Orientation.signs box23860_17_gram53_run0 0 0 0 5 (196852665661340) false = box23860_17_gram53_left := by decide +kernel

private def box23860_17_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram53_run0 0 0 0 5 (196852665661340) true).map Grid.toRows)
private def box23860_17_gram53_right : Option (Grid 12) := box23860_17_gram53_rightRows.map Grid.ofRows
private theorem box23860_17_gram53_right_eq : splitChild? row23860Orientation.signs box23860_17_gram53_run0 0 0 0 5 (196852665661340) true = box23860_17_gram53_right := by decide +kernel

private def box23860_17_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram53_left.bind (run row23860Orientation.signs 32 0x613063a9a3b861b5a875a853a5436052a5326532ba90b960ba40a640a3b9a0b963a9a3b8b3a8a875a853a543a2439043a0726052a532654161b094a0ba40a640a540a340a240a3b9a0b9a07260526541a3b0ba40a240a0b9ba40a072a243a3944253705394b064b061b0b96061403210738560527032b3514351b0514051215065405310))).map Grid.toRows)
private def box23860_17_gram54_run0 : Option (Grid 12) := box23860_17_gram54_run0Rows.map Grid.ofRows
private theorem box23860_17_gram54_run0_eq : (box23860_17_gram53_left.bind (run row23860Orientation.signs 32 0x613063a9a3b861b5a875a853a5436052a5326532ba90b960ba40a640a3b9a0b963a9a3b8b3a8a875a853a543a2439043a0726052a532654161b094a0ba40a640a540a340a240a3b9a0b9a07260526541a3b0ba40a240a0b9ba40a072a243a3944253705394b064b061b0b96061403210738560527032b3514351b0514051215065405310)) = box23860_17_gram54_run0 := by decide +kernel

private def box23860_17_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram54_run0.bind (run row23860Orientation.signs 32 0x613063a9a3b861b5a875a853a5436052a5326532ba90b960ba40a640a3b9a0b963a9a3b8b3a8a875a853a543a2439043a0726052a532654161b094a0ba40a640a540a340))).map Grid.toRows)
private def box23860_17_gram54_run32 : Option (Grid 12) := box23860_17_gram54_run32Rows.map Grid.ofRows
private theorem box23860_17_gram54_run32_eq : (box23860_17_gram54_run0.bind (run row23860Orientation.signs 32 0x613063a9a3b861b5a875a853a5436052a5326532ba90b960ba40a640a3b9a0b963a9a3b8b3a8a875a853a543a2439043a0726052a532654161b094a0ba40a640a540a340)) = box23860_17_gram54_run32 := by decide +kernel

private def box23860_17_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram54_run32.bind (run row23860Orientation.signs 2 0x613063a9))).map Grid.toRows)
private def box23860_17_gram54_run64 : Option (Grid 12) := box23860_17_gram54_run64Rows.map Grid.ofRows
private theorem box23860_17_gram54_run64_eq : (box23860_17_gram54_run32.bind (run row23860Orientation.signs 2 0x613063a9)) = box23860_17_gram54_run64 := by decide +kernel

private theorem box23860_17_gram54_run : box23860_17_gram53_left.bind (run row23860Orientation.signs 66 0x613063a9a3b861b5a875a853a5436052a5326532ba90b960ba40a640a3b9a0b963a9a3b8b3a8a875a853a543a2439043a0726052a532654161b094a0ba40a640a540a340a240a3b9a0b9a07260526541a3b0ba40a240a0b9ba40a072a243a3944253705394b064b061b0b96061403210738560527032b3514351b0514051215065405310) = box23860_17_gram54_run64 :=
  run_from_eq row23860Orientation.signs 32 34 0x613063a9a3b861b5a875a853a5436052a5326532ba90b960ba40a640a3b9a0b963a9a3b8b3a8a875a853a543a2439043a0726052a532654161b094a0ba40a640a540a340a240a3b9a0b9a07260526541a3b0ba40a240a0b9ba40a072a243a3944253705394b064b061b0b96061403210738560527032b3514351b0514051215065405310 box23860_17_gram54_run0_eq (run_from_eq row23860Orientation.signs 32 2 0x613063a9a3b861b5a875a853a5436052a5326532ba90b960ba40a640a3b9a0b963a9a3b8b3a8a875a853a543a2439043a0726052a532654161b094a0ba40a640a540a340 box23860_17_gram54_run32_eq (box23860_17_gram54_run64_eq))

def box23860_17_gram54 : Tree 12 := .close 66 0x613063a9a3b861b5a875a853a5436052a5326532ba90b960ba40a640a3b9a0b963a9a3b8b3a8a875a853a543a2439043a0726052a532654161b094a0ba40a640a540a340a240a3b9a0b9a07260526541a3b0ba40a240a0b9ba40a072a243a3944253705394b064b061b0b96061403210738560527032b3514351b0514051215065405310
private theorem box23860_17_gram54_checked : box23860_17_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram53_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram54_run (by decide +kernel)

private def box23860_17_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram53_right.bind (run row23860Orientation.signs 26 0xa243a072321042532153a24370323210a394ba6442532153a541953194b064b091b0b960321073854351b0514051215095305310))).map Grid.toRows)
private def box23860_17_gram55_run0 : Option (Grid 12) := box23860_17_gram55_run0Rows.map Grid.ofRows
private theorem box23860_17_gram55_run0_eq : (box23860_17_gram53_right.bind (run row23860Orientation.signs 26 0xa243a072321042532153a24370323210a394ba6442532153a541953194b064b091b0b960321073854351b0514051215095305310)) = box23860_17_gram55_run0 := by decide +kernel

private theorem box23860_17_gram55_run : box23860_17_gram53_right.bind (run row23860Orientation.signs 26 0xa243a072321042532153a24370323210a394ba6442532153a541953194b064b091b0b960321073854351b0514051215095305310) = box23860_17_gram55_run0 :=
  box23860_17_gram55_run0_eq

private def box23860_17_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram55_run0 0 0 1 11 (108699404269735) false).map Grid.toRows)
private def box23860_17_gram55_left : Option (Grid 12) := box23860_17_gram55_leftRows.map Grid.ofRows
private theorem box23860_17_gram55_left_eq : splitChild? row23860Orientation.signs box23860_17_gram55_run0 0 0 1 11 (108699404269735) false = box23860_17_gram55_left := by decide +kernel

private def box23860_17_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram55_run0 0 0 1 11 (108699404269735) true).map Grid.toRows)
private def box23860_17_gram55_right : Option (Grid 12) := box23860_17_gram55_rightRows.map Grid.ofRows
private theorem box23860_17_gram55_right_eq : splitChild? row23860Orientation.signs box23860_17_gram55_run0 0 0 1 11 (108699404269735) true = box23860_17_gram55_right := by decide +kernel

private def box23860_17_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram55_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543ba40a3b9a0b9a395a543a072a0b1954191b0ba40a1b4a394a243a07270324351405194b0b960ba403240425385b154b1b351b051))).map Grid.toRows)
private def box23860_17_gram56_run0 : Option (Grid 12) := box23860_17_gram56_run0Rows.map Grid.ofRows
private theorem box23860_17_gram56_run0_eq : (box23860_17_gram55_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543ba40a3b9a0b9a395a543a072a0b1954191b0ba40a1b4a394a243a07270324351405194b0b960ba403240425385b154b1b351b051)) = box23860_17_gram56_run0 := by decide +kernel

private theorem box23860_17_gram56_run : box23860_17_gram55_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543ba40a3b9a0b9a395a543a072a0b1954191b0ba40a1b4a394a243a07270324351405194b0b960ba403240425385b154b1b351b051) = box23860_17_gram56_run0 :=
  box23860_17_gram56_run0_eq

def box23860_17_gram56 : Tree 12 := .close 32 0x43a9a3b8a895a87598b3a543ba40a3b9a0b9a395a543a072a0b1954191b0ba40a1b4a394a243a07270324351405194b0b960ba403240425385b154b1b351b051
private theorem box23860_17_gram56_checked : box23860_17_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram55_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram56_run (by decide +kernel)

private def box23860_17_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram55_right.bind (run row23860Orientation.signs 31 0x43a9a3b8a895a87598b3a5439543a53294b094a0ba40a3b9a0b9a395a543a0727032b960ba403240a3944253a24343514051954194b0425354b1b351b051))).map Grid.toRows)
private def box23860_17_gram57_run0 : Option (Grid 12) := box23860_17_gram57_run0Rows.map Grid.ofRows
private theorem box23860_17_gram57_run0_eq : (box23860_17_gram55_right.bind (run row23860Orientation.signs 31 0x43a9a3b8a895a87598b3a5439543a53294b094a0ba40a3b9a0b9a395a543a0727032b960ba403240a3944253a24343514051954194b0425354b1b351b051)) = box23860_17_gram57_run0 := by decide +kernel

private theorem box23860_17_gram57_run : box23860_17_gram55_right.bind (run row23860Orientation.signs 31 0x43a9a3b8a895a87598b3a5439543a53294b094a0ba40a3b9a0b9a395a543a0727032b960ba403240a3944253a24343514051954194b0425354b1b351b051) = box23860_17_gram57_run0 :=
  box23860_17_gram57_run0_eq

def box23860_17_gram57 : Tree 12 := .close 31 0x43a9a3b8a895a87598b3a5439543a53294b094a0ba40a3b9a0b9a395a543a0727032b960ba403240a3944253a24343514051954194b0425354b1b351b051
private theorem box23860_17_gram57_checked : box23860_17_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram55_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram57_run (by decide +kernel)

def box23860_17_gram55 : Tree 12 := .split 26 0xa243a072321042532153a24370323210a394ba6442532153a541953194b064b091b0b960321073854351b0514051215095305310 1 11 (108699404269735) box23860_17_gram56 box23860_17_gram57
private theorem box23860_17_gram55_checked : box23860_17_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram53_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram55_run box23860_17_gram55_left_eq box23860_17_gram55_right_eq box23860_17_gram56_checked box23860_17_gram57_checked

def box23860_17_gram53 : Tree 12 := .split 1 0x54b1 0 5 (196852665661340) box23860_17_gram54 box23860_17_gram55
private theorem box23860_17_gram53_checked : box23860_17_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram45_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram53_run box23860_17_gram53_left_eq box23860_17_gram53_right_eq box23860_17_gram54_checked box23860_17_gram55_checked

def box23860_17_gram45 : Tree 12 := .split 0 0x0 1 11 (102971042530932) box23860_17_gram46 box23860_17_gram53
private theorem box23860_17_gram45_checked : box23860_17_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram35_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram45_run box23860_17_gram45_left_eq box23860_17_gram45_right_eq box23860_17_gram46_checked box23860_17_gram53_checked

def box23860_17_gram35 : Tree 12 := .split 1 0x54b1 0 5 (186592525021773) box23860_17_gram36 box23860_17_gram45
theorem box23860_17_gram35_checked : box23860_17_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram35_run box23860_17_gram35_left_eq box23860_17_gram35_right_eq box23860_17_gram36_checked box23860_17_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
