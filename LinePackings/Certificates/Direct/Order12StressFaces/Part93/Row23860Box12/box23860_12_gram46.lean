module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12.Bounds

/-! # Gram checks for row 23860 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram0_right.bind (run row23860Orientation.signs 8 0x32102153502121303210215321303210))).map Grid.toRows)
private def box23860_12_gram46_run0 : Option (Grid 12) := box23860_12_gram46_run0Rows.map Grid.ofRows
private theorem box23860_12_gram46_run0_eq : (box23860_12_gram0_right.bind (run row23860Orientation.signs 8 0x32102153502121303210215321303210)) = box23860_12_gram46_run0 := by decide +kernel

private theorem box23860_12_gram46_run : box23860_12_gram0_right.bind (run row23860Orientation.signs 8 0x32102153502121303210215321303210) = box23860_12_gram46_run0 :=
  box23860_12_gram46_run0_eq

private def box23860_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram46_run0 0 0 1 11 (159657939421676) false).map Grid.toRows)
private def box23860_12_gram46_left : Option (Grid 12) := box23860_12_gram46_leftRows.map Grid.ofRows
private theorem box23860_12_gram46_left_eq : splitChild? row23860Orientation.signs box23860_12_gram46_run0 0 0 1 11 (159657939421676) false = box23860_12_gram46_left := by decide +kernel

private def box23860_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram46_run0 0 0 1 11 (159657939421676) true).map Grid.toRows)
private def box23860_12_gram46_right : Option (Grid 12) := box23860_12_gram46_rightRows.map Grid.ofRows
private theorem box23860_12_gram46_right_eq : splitChild? row23860Orientation.signs box23860_12_gram46_run0 0 0 1 11 (159657939421676) true = box23860_12_gram46_right := by decide +kernel

private def box23860_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram46_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_12_gram47_run0 : Option (Grid 12) := box23860_12_gram47_run0Rows.map Grid.ofRows
private theorem box23860_12_gram47_run0_eq : (box23860_12_gram46_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_12_gram47_run0 := by decide +kernel

private theorem box23860_12_gram47_run : box23860_12_gram46_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_12_gram47_run0 :=
  box23860_12_gram47_run0_eq

private def box23860_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram47_run0 0 0 0 5 (165042088305376) false).map Grid.toRows)
private def box23860_12_gram47_left : Option (Grid 12) := box23860_12_gram47_leftRows.map Grid.ofRows
private theorem box23860_12_gram47_left_eq : splitChild? row23860Orientation.signs box23860_12_gram47_run0 0 0 0 5 (165042088305376) false = box23860_12_gram47_left := by decide +kernel

private def box23860_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram47_run0 0 0 0 5 (165042088305376) true).map Grid.toRows)
private def box23860_12_gram47_right : Option (Grid 12) := box23860_12_gram47_rightRows.map Grid.ofRows
private theorem box23860_12_gram47_right_eq : splitChild? row23860Orientation.signs box23860_12_gram47_run0 0 0 0 5 (165042088305376) true = box23860_12_gram47_right := by decide +kernel

private def box23860_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram47_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753295609460954065407420531042103210738570539562605275324051923150219460546042609160215021305320321061b573856052405150215460215065405310))).map Grid.toRows)
private def box23860_12_gram48_run0 : Option (Grid 12) := box23860_12_gram48_run0Rows.map Grid.ofRows
private theorem box23860_12_gram48_run0_eq : (box23860_12_gram47_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753295609460954065407420531042103210738570539562605275324051923150219460546042609160215021305320321061b573856052405150215460215065405310)) = box23860_12_gram48_run0 := by decide +kernel

private def box23860_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram48_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975375329560))).map Grid.toRows)
private def box23860_12_gram48_run32 : Option (Grid 12) := box23860_12_gram48_run32Rows.map Grid.ofRows
private theorem box23860_12_gram48_run32_eq : (box23860_12_gram48_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975375329560)) = box23860_12_gram48_run32 := by decide +kernel

private theorem box23860_12_gram48_run : box23860_12_gram47_left.bind (run row23860Orientation.signs 38 0x74a994a797a49753753295609460954065407420531042103210738570539562605275324051923150219460546042609160215021305320321061b573856052405150215460215065405310) = box23860_12_gram48_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x74a994a797a49753753295609460954065407420531042103210738570539562605275324051923150219460546042609160215021305320321061b573856052405150215460215065405310 box23860_12_gram48_run0_eq (box23860_12_gram48_run32_eq)

def box23860_12_gram48 : Tree 12 := .close 38 0x74a994a797a49753753295609460954065407420531042103210738570539562605275324051923150219460546042609160215021305320321061b573856052405150215460215065405310
private theorem box23860_12_gram48_checked : box23860_12_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram48_run (by decide +kernel)

private theorem box23860_12_gram49_run : box23860_12_gram47_right.bind (run row23860Orientation.signs 0 0x0) = box23860_12_gram47_right :=
  run_from_zero row23860Orientation.signs 0 box23860_12_gram47_right

private def box23860_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram47_right 0 0 1 11 (136392300865726) false).map Grid.toRows)
private def box23860_12_gram49_left : Option (Grid 12) := box23860_12_gram49_leftRows.map Grid.ofRows
private theorem box23860_12_gram49_left_eq : splitChild? row23860Orientation.signs box23860_12_gram47_right 0 0 1 11 (136392300865726) false = box23860_12_gram49_left := by decide +kernel

private def box23860_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram47_right 0 0 1 11 (136392300865726) true).map Grid.toRows)
private def box23860_12_gram49_right : Option (Grid 12) := box23860_12_gram49_rightRows.map Grid.ofRows
private theorem box23860_12_gram49_right_eq : splitChild? row23860Orientation.signs box23860_12_gram47_right 0 0 1 11 (136392300865726) true = box23860_12_gram49_right := by decide +kernel

private def box23860_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram49_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_12_gram50_run0 : Option (Grid 12) := box23860_12_gram50_run0Rows.map Grid.ofRows
private theorem box23860_12_gram50_run0_eq : (box23860_12_gram49_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_12_gram50_run0 := by decide +kernel

private theorem box23860_12_gram50_run : box23860_12_gram49_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_12_gram50_run0 :=
  box23860_12_gram50_run0_eq

private def box23860_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram50_run0 0 0 0 5 (185615652419476) false).map Grid.toRows)
private def box23860_12_gram50_left : Option (Grid 12) := box23860_12_gram50_leftRows.map Grid.ofRows
private theorem box23860_12_gram50_left_eq : splitChild? row23860Orientation.signs box23860_12_gram50_run0 0 0 0 5 (185615652419476) false = box23860_12_gram50_left := by decide +kernel

private def box23860_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram50_run0 0 0 0 5 (185615652419476) true).map Grid.toRows)
private def box23860_12_gram50_right : Option (Grid 12) := box23860_12_gram50_rightRows.map Grid.ofRows
private theorem box23860_12_gram50_right_eq : splitChild? row23860Orientation.signs box23860_12_gram50_run0 0 0 0 5 (185615652419476) true = box23860_12_gram50_right := by decide +kernel

private def box23860_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram50_left.bind (run row23860Orientation.signs 15 0x738521536052753264b0654021303210738560527032b051405121505310))).map Grid.toRows)
private def box23860_12_gram51_run0 : Option (Grid 12) := box23860_12_gram51_run0Rows.map Grid.ofRows
private theorem box23860_12_gram51_run0_eq : (box23860_12_gram50_left.bind (run row23860Orientation.signs 15 0x738521536052753264b0654021303210738560527032b051405121505310)) = box23860_12_gram51_run0 := by decide +kernel

private theorem box23860_12_gram51_run : box23860_12_gram50_left.bind (run row23860Orientation.signs 15 0x738521536052753264b0654021303210738560527032b051405121505310) = box23860_12_gram51_run0 :=
  box23860_12_gram51_run0_eq

private def box23860_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram51_run0 0 0 1 11 (124759481587751) false).map Grid.toRows)
private def box23860_12_gram51_left : Option (Grid 12) := box23860_12_gram51_leftRows.map Grid.ofRows
private theorem box23860_12_gram51_left_eq : splitChild? row23860Orientation.signs box23860_12_gram51_run0 0 0 1 11 (124759481587751) false = box23860_12_gram51_left := by decide +kernel

private def box23860_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram51_run0 0 0 1 11 (124759481587751) true).map Grid.toRows)
private def box23860_12_gram51_right : Option (Grid 12) := box23860_12_gram51_rightRows.map Grid.ofRows
private theorem box23860_12_gram51_right_eq : splitChild? row23860Orientation.signs box23860_12_gram51_run0 0 0 1 11 (124759481587751) true = box23860_12_gram51_right := by decide +kernel

private def box23860_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram51_left.bind (run row23860Orientation.signs 32 0x539773969576738597a476427532425176216340321074a994a771b497a4975321b09460b720742074a994a795b621b5738597a49753b7327532b261425164b021b0b96094604260954074207120b3106310321095b621b573857053605275327681b261b061b251425164b021b0b960946042606540321021b5738560527532b261b0614351405164b061b0654061b57385753286b154b1b05121303210))).map Grid.toRows)
private def box23860_12_gram52_run0 : Option (Grid 12) := box23860_12_gram52_run0Rows.map Grid.ofRows
private theorem box23860_12_gram52_run0_eq : (box23860_12_gram51_left.bind (run row23860Orientation.signs 32 0x539773969576738597a476427532425176216340321074a994a771b497a4975321b09460b720742074a994a795b621b5738597a49753b7327532b261425164b021b0b96094604260954074207120b3106310321095b621b573857053605275327681b261b061b251425164b021b0b960946042606540321021b5738560527532b261b0614351405164b061b0654061b57385753286b154b1b05121303210)) = box23860_12_gram52_run0 := by decide +kernel

private def box23860_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram52_run0.bind (run row23860Orientation.signs 32 0x539773969576738597a476427532425176216340321074a994a771b497a4975321b09460b720742074a994a795b621b5738597a49753b7327532b261425164b021b0b96094604260954074207120b3106310321095b621b5738570536052))).map Grid.toRows)
private def box23860_12_gram52_run32 : Option (Grid 12) := box23860_12_gram52_run32Rows.map Grid.ofRows
private theorem box23860_12_gram52_run32_eq : (box23860_12_gram52_run0.bind (run row23860Orientation.signs 32 0x539773969576738597a476427532425176216340321074a994a771b497a4975321b09460b720742074a994a795b621b5738597a49753b7327532b261425164b021b0b96094604260954074207120b3106310321095b621b5738570536052)) = box23860_12_gram52_run32 := by decide +kernel

private def box23860_12_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram52_run32.bind (run row23860Orientation.signs 15 0x539773969576738597a476427532425176216340321074a994a771b497a4))).map Grid.toRows)
private def box23860_12_gram52_run64 : Option (Grid 12) := box23860_12_gram52_run64Rows.map Grid.ofRows
private theorem box23860_12_gram52_run64_eq : (box23860_12_gram52_run32.bind (run row23860Orientation.signs 15 0x539773969576738597a476427532425176216340321074a994a771b497a4)) = box23860_12_gram52_run64 := by decide +kernel

private theorem box23860_12_gram52_run : box23860_12_gram51_left.bind (run row23860Orientation.signs 79 0x539773969576738597a476427532425176216340321074a994a771b497a4975321b09460b720742074a994a795b621b5738597a49753b7327532b261425164b021b0b96094604260954074207120b3106310321095b621b573857053605275327681b261b061b251425164b021b0b960946042606540321021b5738560527532b261b0614351405164b061b0654061b57385753286b154b1b05121303210) = box23860_12_gram52_run64 :=
  run_from_eq row23860Orientation.signs 32 47 0x539773969576738597a476427532425176216340321074a994a771b497a4975321b09460b720742074a994a795b621b5738597a49753b7327532b261425164b021b0b96094604260954074207120b3106310321095b621b573857053605275327681b261b061b251425164b021b0b960946042606540321021b5738560527532b261b0614351405164b061b0654061b57385753286b154b1b05121303210 box23860_12_gram52_run0_eq (run_from_eq row23860Orientation.signs 32 15 0x539773969576738597a476427532425176216340321074a994a771b497a4975321b09460b720742074a994a795b621b5738597a49753b7327532b261425164b021b0b96094604260954074207120b3106310321095b621b5738570536052 box23860_12_gram52_run32_eq (box23860_12_gram52_run64_eq))

def box23860_12_gram52 : Tree 12 := .close 79 0x539773969576738597a476427532425176216340321074a994a771b497a4975321b09460b720742074a994a795b621b5738597a49753b7327532b261425164b021b0b96094604260954074207120b3106310321095b621b573857053605275327681b261b061b251425164b021b0b960946042606540321021b5738560527532b261b0614351405164b061b0654061b57385753286b154b1b05121303210
private theorem box23860_12_gram52_checked : box23860_12_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram52_run (by decide +kernel)

private def box23860_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram51_right.bind (run row23860Orientation.signs 16 0xb26121b0b1206120b21021b5b26121b061b521b5b261b061b05161b021303210))).map Grid.toRows)
private def box23860_12_gram53_run0 : Option (Grid 12) := box23860_12_gram53_run0Rows.map Grid.ofRows
private theorem box23860_12_gram53_run0_eq : (box23860_12_gram51_right.bind (run row23860Orientation.signs 16 0xb26121b0b1206120b21021b5b26121b061b521b5b261b061b05161b021303210)) = box23860_12_gram53_run0 := by decide +kernel

private theorem box23860_12_gram53_run : box23860_12_gram51_right.bind (run row23860Orientation.signs 16 0xb26121b0b1206120b21021b5b26121b061b521b5b261b061b05161b021303210) = box23860_12_gram53_run0 :=
  box23860_12_gram53_run0_eq

def box23860_12_gram53 : Tree 12 := .close 16 0xb26121b0b1206120b21021b5b26121b061b521b5b261b061b05161b021303210
private theorem box23860_12_gram53_checked : box23860_12_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram53_run (by decide +kernel)

def box23860_12_gram51 : Tree 12 := .split 15 0x738521536052753264b0654021303210738560527032b051405121505310 1 11 (124759481587751) box23860_12_gram52 box23860_12_gram53
private theorem box23860_12_gram51_checked : box23860_12_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram51_run box23860_12_gram51_left_eq box23860_12_gram51_right_eq box23860_12_gram52_checked box23860_12_gram53_checked

private def box23860_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram50_right.bind (run row23860Orientation.signs 5 0x32107385215321505310))).map Grid.toRows)
private def box23860_12_gram54_run0 : Option (Grid 12) := box23860_12_gram54_run0Rows.map Grid.ofRows
private theorem box23860_12_gram54_run0_eq : (box23860_12_gram50_right.bind (run row23860Orientation.signs 5 0x32107385215321505310)) = box23860_12_gram54_run0 := by decide +kernel

private theorem box23860_12_gram54_run : box23860_12_gram50_right.bind (run row23860Orientation.signs 5 0x32107385215321505310) = box23860_12_gram54_run0 :=
  box23860_12_gram54_run0_eq

private def box23860_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram54_run0 0 0 1 11 (124759481587751) false).map Grid.toRows)
private def box23860_12_gram54_left : Option (Grid 12) := box23860_12_gram54_leftRows.map Grid.ofRows
private theorem box23860_12_gram54_left_eq : splitChild? row23860Orientation.signs box23860_12_gram54_run0 0 0 1 11 (124759481587751) false = box23860_12_gram54_left := by decide +kernel

private def box23860_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram54_run0 0 0 1 11 (124759481587751) true).map Grid.toRows)
private def box23860_12_gram54_right : Option (Grid 12) := box23860_12_gram54_rightRows.map Grid.ofRows
private theorem box23860_12_gram54_right_eq : splitChild? row23860Orientation.signs box23860_12_gram54_run0 0 0 1 11 (124759481587751) true = box23860_12_gram54_right := by decide +kernel

private def box23860_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram54_left.bind (run row23860Orientation.signs 10 0xa39494b064b0425343514051a541b96054b1b051))).map Grid.toRows)
private def box23860_12_gram55_run0 : Option (Grid 12) := box23860_12_gram55_run0Rows.map Grid.ofRows
private theorem box23860_12_gram55_run0_eq : (box23860_12_gram54_left.bind (run row23860Orientation.signs 10 0xa39494b064b0425343514051a541b96054b1b051)) = box23860_12_gram55_run0 := by decide +kernel

private theorem box23860_12_gram55_run : box23860_12_gram54_left.bind (run row23860Orientation.signs 10 0xa39494b064b0425343514051a541b96054b1b051) = box23860_12_gram55_run0 :=
  box23860_12_gram55_run0_eq

private def box23860_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram55_run0 0 0 0 5 (195902434476526) false).map Grid.toRows)
private def box23860_12_gram55_left : Option (Grid 12) := box23860_12_gram55_leftRows.map Grid.ofRows
private theorem box23860_12_gram55_left_eq : splitChild? row23860Orientation.signs box23860_12_gram55_run0 0 0 0 5 (195902434476526) false = box23860_12_gram55_left := by decide +kernel

private def box23860_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram55_run0 0 0 0 5 (195902434476526) true).map Grid.toRows)
private def box23860_12_gram55_right : Option (Grid 12) := box23860_12_gram55_rightRows.map Grid.ofRows
private theorem box23860_12_gram55_right_eq : splitChild? row23860Orientation.signs box23860_12_gram55_run0 0 0 0 5 (195902434476526) true = box23860_12_gram55_right := by decide +kernel

private def box23860_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram55_left.bind (run row23860Orientation.signs 32 0x53b8b3a885a75397a587957697a576a573a597857385a875987597a4a853a543954376a2a3729562a532753292b094a0a690a6406540a340a240a3b9a0b9738590a4a07260527532ba40654074207385a39498b34253a243a072753294b064b0b960426032107385a394b25342537053a24360527032b3514351b2514251b05140513250215065405310))).map Grid.toRows)
private def box23860_12_gram56_run0 : Option (Grid 12) := box23860_12_gram56_run0Rows.map Grid.ofRows
private theorem box23860_12_gram56_run0_eq : (box23860_12_gram55_left.bind (run row23860Orientation.signs 32 0x53b8b3a885a75397a587957697a576a573a597857385a875987597a4a853a543954376a2a3729562a532753292b094a0a690a6406540a340a240a3b9a0b9738590a4a07260527532ba40654074207385a39498b34253a243a072753294b064b0b960426032107385a394b25342537053a24360527032b3514351b2514251b05140513250215065405310)) = box23860_12_gram56_run0 := by decide +kernel

private def box23860_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram56_run0.bind (run row23860Orientation.signs 32 0x53b8b3a885a75397a587957697a576a573a597857385a875987597a4a853a543954376a2a3729562a532753292b094a0a690a6406540a340a240a3b9a0b9738590a4a07260527532ba40))).map Grid.toRows)
private def box23860_12_gram56_run32 : Option (Grid 12) := box23860_12_gram56_run32Rows.map Grid.ofRows
private theorem box23860_12_gram56_run32_eq : (box23860_12_gram56_run0.bind (run row23860Orientation.signs 32 0x53b8b3a885a75397a587957697a576a573a597857385a875987597a4a853a543954376a2a3729562a532753292b094a0a690a6406540a340a240a3b9a0b9738590a4a07260527532ba40)) = box23860_12_gram56_run32 := by decide +kernel

private def box23860_12_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram56_run32.bind (run row23860Orientation.signs 5 0x53b8b3a885a75397a587))).map Grid.toRows)
private def box23860_12_gram56_run64 : Option (Grid 12) := box23860_12_gram56_run64Rows.map Grid.ofRows
private theorem box23860_12_gram56_run64_eq : (box23860_12_gram56_run32.bind (run row23860Orientation.signs 5 0x53b8b3a885a75397a587)) = box23860_12_gram56_run64 := by decide +kernel

private theorem box23860_12_gram56_run : box23860_12_gram55_left.bind (run row23860Orientation.signs 69 0x53b8b3a885a75397a587957697a576a573a597857385a875987597a4a853a543954376a2a3729562a532753292b094a0a690a6406540a340a240a3b9a0b9738590a4a07260527532ba40654074207385a39498b34253a243a072753294b064b0b960426032107385a394b25342537053a24360527032b3514351b2514251b05140513250215065405310) = box23860_12_gram56_run64 :=
  run_from_eq row23860Orientation.signs 32 37 0x53b8b3a885a75397a587957697a576a573a597857385a875987597a4a853a543954376a2a3729562a532753292b094a0a690a6406540a340a240a3b9a0b9738590a4a07260527532ba40654074207385a39498b34253a243a072753294b064b0b960426032107385a394b25342537053a24360527032b3514351b2514251b05140513250215065405310 box23860_12_gram56_run0_eq (run_from_eq row23860Orientation.signs 32 5 0x53b8b3a885a75397a587957697a576a573a597857385a875987597a4a853a543954376a2a3729562a532753292b094a0a690a6406540a340a240a3b9a0b9738590a4a07260527532ba40 box23860_12_gram56_run32_eq (box23860_12_gram56_run64_eq))

def box23860_12_gram56 : Tree 12 := .close 69 0x53b8b3a885a75397a587957697a576a573a597857385a875987597a4a853a543954376a2a3729562a532753292b094a0a690a6406540a340a240a3b9a0b9738590a4a07260527532ba40654074207385a39498b34253a243a072753294b064b0b960426032107385a394b25342537053a24360527032b3514351b2514251b05140513250215065405310
private theorem box23860_12_gram56_checked : box23860_12_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram56_run (by decide +kernel)

private def box23860_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram55_right.bind (run row23860Orientation.signs 31 0x43a9a3b8a875a543a532ba40a3b9a394a07294b0b960ba40ba64a054a543a243a0726052703232107385a3942153a243b3514351b0513250215065405310))).map Grid.toRows)
private def box23860_12_gram57_run0 : Option (Grid 12) := box23860_12_gram57_run0Rows.map Grid.ofRows
private theorem box23860_12_gram57_run0_eq : (box23860_12_gram55_right.bind (run row23860Orientation.signs 31 0x43a9a3b8a875a543a532ba40a3b9a394a07294b0b960ba40ba64a054a543a243a0726052703232107385a3942153a243b3514351b0513250215065405310)) = box23860_12_gram57_run0 := by decide +kernel

private theorem box23860_12_gram57_run : box23860_12_gram55_right.bind (run row23860Orientation.signs 31 0x43a9a3b8a875a543a532ba40a3b9a394a07294b0b960ba40ba64a054a543a243a0726052703232107385a3942153a243b3514351b0513250215065405310) = box23860_12_gram57_run0 :=
  box23860_12_gram57_run0_eq

def box23860_12_gram57 : Tree 12 := .close 31 0x43a9a3b8a875a543a532ba40a3b9a394a07294b0b960ba40ba64a054a543a243a0726052703232107385a3942153a243b3514351b0513250215065405310
private theorem box23860_12_gram57_checked : box23860_12_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram57_run (by decide +kernel)

def box23860_12_gram55 : Tree 12 := .split 10 0xa39494b064b0425343514051a541b96054b1b051 0 5 (195902434476526) box23860_12_gram56 box23860_12_gram57
private theorem box23860_12_gram55_checked : box23860_12_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram55_run box23860_12_gram55_left_eq box23860_12_gram55_right_eq box23860_12_gram56_checked box23860_12_gram57_checked

private def box23860_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram54_right.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba406540321021b5a1b471b42153a07260527032b261ba4065407420321021b52153a243a07260527032b261321021b5a243b26121b5a394ba6442532153b261a04194b064b042606540321021b52153b26143514051b960321061b521b5a1b4b25354b1b261b351b251b051))).map Grid.toRows)
private def box23860_12_gram58_run0 : Option (Grid 12) := box23860_12_gram58_run0Rows.map Grid.ofRows
private theorem box23860_12_gram58_run0_eq : (box23860_12_gram54_right.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba406540321021b5a1b471b42153a07260527032b261ba4065407420321021b52153a243a07260527032b261321021b5a243b26121b5a394ba6442532153b261a04194b064b042606540321021b52153b26143514051b960321061b521b5a1b4b25354b1b261b351b251b051)) = box23860_12_gram58_run0 := by decide +kernel

private def box23860_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram58_run0.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba406540321021b5a1b471b42153a07260527032b261ba4065407420321021b52153a243a07260527032b261))).map Grid.toRows)
private def box23860_12_gram58_run32 : Option (Grid 12) := box23860_12_gram58_run32Rows.map Grid.ofRows
private theorem box23860_12_gram58_run32_eq : (box23860_12_gram58_run0.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba406540321021b5a1b471b42153a07260527032b261ba4065407420321021b52153a243a07260527032b261)) = box23860_12_gram58_run32 := by decide +kernel

private def box23860_12_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram58_run32.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1))).map Grid.toRows)
private def box23860_12_gram58_run64 : Option (Grid 12) := box23860_12_gram58_run64Rows.map Grid.ofRows
private theorem box23860_12_gram58_run64_eq : (box23860_12_gram58_run32.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1)) = box23860_12_gram58_run64 := by decide +kernel

private def box23860_12_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram58_run64.bind (run row23860Orientation.signs 10 0xa1b4a0727032a2b1768161b0ba403210a1b42153))).map Grid.toRows)
private def box23860_12_gram58_run96 : Option (Grid 12) := box23860_12_gram58_run96Rows.map Grid.ofRows
private theorem box23860_12_gram58_run96_eq : (box23860_12_gram58_run64.bind (run row23860Orientation.signs 10 0xa1b4a0727032a2b1768161b0ba403210a1b42153)) = box23860_12_gram58_run96 := by decide +kernel

private theorem box23860_12_gram58_run : box23860_12_gram54_right.bind (run row23860Orientation.signs 106 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba406540321021b5a1b471b42153a07260527032b261ba4065407420321021b52153a243a07260527032b261321021b5a243b26121b5a394ba6442532153b261a04194b064b042606540321021b52153b26143514051b960321061b521b5a1b4b25354b1b261b351b251b051) = box23860_12_gram58_run96 :=
  run_from_eq row23860Orientation.signs 32 74 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba406540321021b5a1b471b42153a07260527032b261ba4065407420321021b52153a243a07260527032b261321021b5a243b26121b5a394ba6442532153b261a04194b064b042606540321021b52153b26143514051b960321061b521b5a1b4b25354b1b261b351b251b051 box23860_12_gram58_run0_eq (run_from_eq row23860Orientation.signs 32 42 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba406540321021b5a1b471b42153a07260527032b261ba4065407420321021b52153a243a07260527032b261 box23860_12_gram58_run32_eq (run_from_eq row23860Orientation.signs 32 10 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1 box23860_12_gram58_run64_eq (box23860_12_gram58_run96_eq)))

private def box23860_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram58_run96 0 0 0 5 (195902434476526) false).map Grid.toRows)
private def box23860_12_gram58_left : Option (Grid 12) := box23860_12_gram58_leftRows.map Grid.ofRows
private theorem box23860_12_gram58_left_eq : splitChild? row23860Orientation.signs box23860_12_gram58_run96 0 0 0 5 (195902434476526) false = box23860_12_gram58_left := by decide +kernel

private def box23860_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram58_run96 0 0 0 5 (195902434476526) true).map Grid.toRows)
private def box23860_12_gram58_right : Option (Grid 12) := box23860_12_gram58_rightRows.map Grid.ofRows
private theorem box23860_12_gram58_right_eq : splitChild? row23860Orientation.signs box23860_12_gram58_run96 0 0 0 5 (195902434476526) true = box23860_12_gram58_right := by decide +kernel

private def box23860_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram58_left.bind (run row23860Orientation.signs 22 0x94a0943090a4a0727032a2b194b0b960ba40321021b5b253a0726052a2b1b261b3514351b051405121505310))).map Grid.toRows)
private def box23860_12_gram59_run0 : Option (Grid 12) := box23860_12_gram59_run0Rows.map Grid.ofRows
private theorem box23860_12_gram59_run0_eq : (box23860_12_gram58_left.bind (run row23860Orientation.signs 22 0x94a0943090a4a0727032a2b194b0b960ba40321021b5b253a0726052a2b1b261b3514351b051405121505310)) = box23860_12_gram59_run0 := by decide +kernel

private theorem box23860_12_gram59_run : box23860_12_gram58_left.bind (run row23860Orientation.signs 22 0x94a0943090a4a0727032a2b194b0b960ba40321021b5b253a0726052a2b1b261b3514351b051405121505310) = box23860_12_gram59_run0 :=
  box23860_12_gram59_run0_eq

def box23860_12_gram59 : Tree 12 := .close 22 0x94a0943090a4a0727032a2b194b0b960ba40321021b5b253a0726052a2b1b261b3514351b051405121505310
private theorem box23860_12_gram59_checked : box23860_12_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram59_run (by decide +kernel)

private def box23860_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram58_right.bind (run row23860Orientation.signs 32 0x613063a9a675a37573a4a54365b26052a532a2b1b261762161b0ba40a6406540742071203210a3b942a7a1b471b470b4a394b7537453b25342532153a543a0726052a2b1b3514351b05140512150ba406540b7205310))).map Grid.toRows)
private def box23860_12_gram60_run0 : Option (Grid 12) := box23860_12_gram60_run0Rows.map Grid.ofRows
private theorem box23860_12_gram60_run0_eq : (box23860_12_gram58_right.bind (run row23860Orientation.signs 32 0x613063a9a675a37573a4a54365b26052a532a2b1b261762161b0ba40a6406540742071203210a3b942a7a1b471b470b4a394b7537453b25342532153a543a0726052a2b1b3514351b05140512150ba406540b7205310)) = box23860_12_gram60_run0 := by decide +kernel

private def box23860_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram60_run0.bind (run row23860Orientation.signs 11 0x613063a9a675a37573a4a54365b26052a532a2b1b261))).map Grid.toRows)
private def box23860_12_gram60_run32 : Option (Grid 12) := box23860_12_gram60_run32Rows.map Grid.ofRows
private theorem box23860_12_gram60_run32_eq : (box23860_12_gram60_run0.bind (run row23860Orientation.signs 11 0x613063a9a675a37573a4a54365b26052a532a2b1b261)) = box23860_12_gram60_run32 := by decide +kernel

private theorem box23860_12_gram60_run : box23860_12_gram58_right.bind (run row23860Orientation.signs 43 0x613063a9a675a37573a4a54365b26052a532a2b1b261762161b0ba40a6406540742071203210a3b942a7a1b471b470b4a394b7537453b25342532153a543a0726052a2b1b3514351b05140512150ba406540b7205310) = box23860_12_gram60_run32 :=
  run_from_eq row23860Orientation.signs 32 11 0x613063a9a675a37573a4a54365b26052a532a2b1b261762161b0ba40a6406540742071203210a3b942a7a1b471b470b4a394b7537453b25342532153a543a0726052a2b1b3514351b05140512150ba406540b7205310 box23860_12_gram60_run0_eq (box23860_12_gram60_run32_eq)

def box23860_12_gram60 : Tree 12 := .close 43 0x613063a9a675a37573a4a54365b26052a532a2b1b261762161b0ba40a6406540742071203210a3b942a7a1b471b470b4a394b7537453b25342532153a543a0726052a2b1b3514351b05140512150ba406540b7205310
private theorem box23860_12_gram60_checked : box23860_12_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram60_run (by decide +kernel)

def box23860_12_gram58 : Tree 12 := .split 106 0xa1b4a0727032a2b1768161b0ba403210a1b42153a07260527032a2b1ba406540321021b5a1b4a0726052a2b1b261ba40654021b5a1b42153a07260527032a2b1b261ba40321021b5a1b42153a07271327032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba406540321021b5a1b471b42153a07260527032b261ba4065407420321021b52153a243a07260527032b261321021b5a243b26121b5a394ba6442532153b261a04194b064b042606540321021b52153b26143514051b960321061b521b5a1b4b25354b1b261b351b251b051 0 5 (195902434476526) box23860_12_gram59 box23860_12_gram60
private theorem box23860_12_gram58_checked : box23860_12_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram58_run box23860_12_gram58_left_eq box23860_12_gram58_right_eq box23860_12_gram59_checked box23860_12_gram60_checked

def box23860_12_gram54 : Tree 12 := .split 5 0x32107385215321505310 1 11 (124759481587751) box23860_12_gram55 box23860_12_gram58
private theorem box23860_12_gram54_checked : box23860_12_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram54_run box23860_12_gram54_left_eq box23860_12_gram54_right_eq box23860_12_gram55_checked box23860_12_gram58_checked

def box23860_12_gram50 : Tree 12 := .split 3 0x61b5654054b1 0 5 (185615652419476) box23860_12_gram51 box23860_12_gram54
private theorem box23860_12_gram50_checked : box23860_12_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram50_run box23860_12_gram50_left_eq box23860_12_gram50_right_eq box23860_12_gram51_checked box23860_12_gram54_checked

private def box23860_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram49_right.bind (run row23860Orientation.signs 12 0x21b5b26161b543514251405165402130a1b4215354b143b1))).map Grid.toRows)
private def box23860_12_gram61_run0 : Option (Grid 12) := box23860_12_gram61_run0Rows.map Grid.ofRows
private theorem box23860_12_gram61_run0_eq : (box23860_12_gram49_right.bind (run row23860Orientation.signs 12 0x21b5b26161b543514251405165402130a1b4215354b143b1)) = box23860_12_gram61_run0 := by decide +kernel

private theorem box23860_12_gram61_run : box23860_12_gram49_right.bind (run row23860Orientation.signs 12 0x21b5b26161b543514251405165402130a1b4215354b143b1) = box23860_12_gram61_run0 :=
  box23860_12_gram61_run0_eq

private def box23860_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram61_run0 0 0 0 5 (185615652419476) false).map Grid.toRows)
private def box23860_12_gram61_left : Option (Grid 12) := box23860_12_gram61_leftRows.map Grid.ofRows
private theorem box23860_12_gram61_left_eq : splitChild? row23860Orientation.signs box23860_12_gram61_run0 0 0 0 5 (185615652419476) false = box23860_12_gram61_left := by decide +kernel

private def box23860_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram61_run0 0 0 0 5 (185615652419476) true).map Grid.toRows)
private def box23860_12_gram61_right : Option (Grid 12) := box23860_12_gram61_rightRows.map Grid.ofRows
private theorem box23860_12_gram61_right_eq : splitChild? row23860Orientation.signs box23860_12_gram61_run0 0 0 0 5 (185615652419476) true = box23860_12_gram61_right := by decide +kernel

private def box23860_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram61_left.bind (run row23860Orientation.signs 20 0x10b3b352b26161b021b06120321021b5b253b3526052b261b061b351b251b0512150654053103210))).map Grid.toRows)
private def box23860_12_gram62_run0 : Option (Grid 12) := box23860_12_gram62_run0Rows.map Grid.ofRows
private theorem box23860_12_gram62_run0_eq : (box23860_12_gram61_left.bind (run row23860Orientation.signs 20 0x10b3b352b26161b021b06120321021b5b253b3526052b261b061b351b251b0512150654053103210)) = box23860_12_gram62_run0 := by decide +kernel

private theorem box23860_12_gram62_run : box23860_12_gram61_left.bind (run row23860Orientation.signs 20 0x10b3b352b26161b021b06120321021b5b253b3526052b261b061b351b251b0512150654053103210) = box23860_12_gram62_run0 :=
  box23860_12_gram62_run0_eq

def box23860_12_gram62 : Tree 12 := .close 20 0x10b3b352b26161b021b06120321021b5b253b3526052b261b061b351b251b0512150654053103210
private theorem box23860_12_gram62_checked : box23860_12_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram62_run (by decide +kernel)

private def box23860_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram61_right.bind (run row23860Orientation.signs 32 0x61b521b5b2532153a24365b2a372b3526052b26142314321321061b521b5b2532153a24365b2a372b352b26142314321321021b52153b261321061b521b52153a24365b2a372b261423143214260321021b56052b26161b521b5215365b2b261a04132107385b2532153b351405153103210))).map Grid.toRows)
private def box23860_12_gram63_run0 : Option (Grid 12) := box23860_12_gram63_run0Rows.map Grid.ofRows
private theorem box23860_12_gram63_run0_eq : (box23860_12_gram61_right.bind (run row23860Orientation.signs 32 0x61b521b5b2532153a24365b2a372b3526052b26142314321321061b521b5b2532153a24365b2a372b352b26142314321321021b52153b261321061b521b52153a24365b2a372b261423143214260321021b56052b26161b521b5215365b2b261a04132107385b2532153b351405153103210)) = box23860_12_gram63_run0 := by decide +kernel

private def box23860_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram63_run0.bind (run row23860Orientation.signs 25 0x61b521b5b2532153a24365b2a372b3526052b26142314321321061b521b5b2532153a24365b2a372b352b261423143213210))).map Grid.toRows)
private def box23860_12_gram63_run32 : Option (Grid 12) := box23860_12_gram63_run32Rows.map Grid.ofRows
private theorem box23860_12_gram63_run32_eq : (box23860_12_gram63_run0.bind (run row23860Orientation.signs 25 0x61b521b5b2532153a24365b2a372b3526052b26142314321321061b521b5b2532153a24365b2a372b352b261423143213210)) = box23860_12_gram63_run32 := by decide +kernel

private theorem box23860_12_gram63_run : box23860_12_gram61_right.bind (run row23860Orientation.signs 57 0x61b521b5b2532153a24365b2a372b3526052b26142314321321061b521b5b2532153a24365b2a372b352b26142314321321021b52153b261321061b521b52153a24365b2a372b261423143214260321021b56052b26161b521b5215365b2b261a04132107385b2532153b351405153103210) = box23860_12_gram63_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0x61b521b5b2532153a24365b2a372b3526052b26142314321321061b521b5b2532153a24365b2a372b352b26142314321321021b52153b261321061b521b52153a24365b2a372b261423143214260321021b56052b26161b521b5215365b2b261a04132107385b2532153b351405153103210 box23860_12_gram63_run0_eq (box23860_12_gram63_run32_eq)

private def box23860_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram63_run32 0 0 1 11 (148025120143701) false).map Grid.toRows)
private def box23860_12_gram63_left : Option (Grid 12) := box23860_12_gram63_leftRows.map Grid.ofRows
private theorem box23860_12_gram63_left_eq : splitChild? row23860Orientation.signs box23860_12_gram63_run32 0 0 1 11 (148025120143701) false = box23860_12_gram63_left := by decide +kernel

private def box23860_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_12_gram63_run32 0 0 1 11 (148025120143701) true).map Grid.toRows)
private def box23860_12_gram63_right : Option (Grid 12) := box23860_12_gram63_rightRows.map Grid.ofRows
private theorem box23860_12_gram63_right_eq : splitChild? row23860Orientation.signs box23860_12_gram63_run32 0 0 1 11 (148025120143701) true = box23860_12_gram63_right := by decide +kernel

private def box23860_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram63_left.bind (run row23860Orientation.signs 32 0xa193916391434362a3426342634142314321321043a921b5a342a2b1b2614231432194b061b021b04260ba40321021b5ba64b2532153a072b35260527032b2614351405164b0b960321061b521b5b2532153a24365b2a37254b142b1b261b351b051432142603210))).map Grid.toRows)
private def box23860_12_gram64_run0 : Option (Grid 12) := box23860_12_gram64_run0Rows.map Grid.ofRows
private theorem box23860_12_gram64_run0_eq : (box23860_12_gram63_left.bind (run row23860Orientation.signs 32 0xa193916391434362a3426342634142314321321043a921b5a342a2b1b2614231432194b061b021b04260ba40321021b5ba64b2532153a072b35260527032b2614351405164b0b960321061b521b5b2532153a24365b2a37254b142b1b261b351b051432142603210)) = box23860_12_gram64_run0 := by decide +kernel

private def box23860_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram64_run0.bind (run row23860Orientation.signs 20 0xa193916391434362a3426342634142314321321043a921b5a342a2b1b2614231432194b061b021b0))).map Grid.toRows)
private def box23860_12_gram64_run32 : Option (Grid 12) := box23860_12_gram64_run32Rows.map Grid.ofRows
private theorem box23860_12_gram64_run32_eq : (box23860_12_gram64_run0.bind (run row23860Orientation.signs 20 0xa193916391434362a3426342634142314321321043a921b5a342a2b1b2614231432194b061b021b0)) = box23860_12_gram64_run32 := by decide +kernel

private theorem box23860_12_gram64_run : box23860_12_gram63_left.bind (run row23860Orientation.signs 52 0xa193916391434362a3426342634142314321321043a921b5a342a2b1b2614231432194b061b021b04260ba40321021b5ba64b2532153a072b35260527032b2614351405164b0b960321061b521b5b2532153a24365b2a37254b142b1b261b351b051432142603210) = box23860_12_gram64_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0xa193916391434362a3426342634142314321321043a921b5a342a2b1b2614231432194b061b021b04260ba40321021b5ba64b2532153a072b35260527032b2614351405164b0b960321061b521b5b2532153a24365b2a37254b142b1b261b351b051432142603210 box23860_12_gram64_run0_eq (box23860_12_gram64_run32_eq)

def box23860_12_gram64 : Tree 12 := .close 52 0xa193916391434362a3426342634142314321321043a921b5a342a2b1b2614231432194b061b021b04260ba40321021b5ba64b2532153a072b35260527032b2614351405164b0b960321061b521b5b2532153a24365b2a37254b142b1b261b351b051432142603210
private theorem box23860_12_gram64_checked : box23860_12_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box23860_12_gram64_run (by decide +kernel)

private def box23860_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram63_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_12_gram65_run0 : Option (Grid 12) := box23860_12_gram65_run0Rows.map Grid.ofRows
private theorem box23860_12_gram65_run0_eq : (box23860_12_gram63_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051)) = box23860_12_gram65_run0 := by decide +kernel

private theorem box23860_12_gram65_run : box23860_12_gram63_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051) = box23860_12_gram65_run0 :=
  box23860_12_gram65_run0_eq

def box23860_12_gram65 : Tree 12 := .close 11 0xb532b2613251b32121b0612021b5b253b261b351b051
private theorem box23860_12_gram65_checked : box23860_12_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram65_run (by decide +kernel)

def box23860_12_gram63 : Tree 12 := .split 57 0x61b521b5b2532153a24365b2a372b3526052b26142314321321061b521b5b2532153a24365b2a372b352b26142314321321021b52153b261321061b521b52153a24365b2a372b261423143214260321021b56052b26161b521b5215365b2b261a04132107385b2532153b351405153103210 1 11 (148025120143701) box23860_12_gram64 box23860_12_gram65
private theorem box23860_12_gram63_checked : box23860_12_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram63_run box23860_12_gram63_left_eq box23860_12_gram63_right_eq box23860_12_gram64_checked box23860_12_gram65_checked

def box23860_12_gram61 : Tree 12 := .split 12 0x21b5b26161b543514251405165402130a1b4215354b143b1 0 5 (185615652419476) box23860_12_gram62 box23860_12_gram63
private theorem box23860_12_gram61_checked : box23860_12_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram61_run box23860_12_gram61_left_eq box23860_12_gram61_right_eq box23860_12_gram62_checked box23860_12_gram63_checked

def box23860_12_gram49 : Tree 12 := .split 0 0x0 1 11 (136392300865726) box23860_12_gram50 box23860_12_gram61
private theorem box23860_12_gram49_checked : box23860_12_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram49_run box23860_12_gram49_left_eq box23860_12_gram49_right_eq box23860_12_gram50_checked box23860_12_gram61_checked

def box23860_12_gram47 : Tree 12 := .split 1 0x54b1 0 5 (165042088305376) box23860_12_gram48 box23860_12_gram49
private theorem box23860_12_gram47_checked : box23860_12_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box23860_12_gram47_run box23860_12_gram47_left_eq box23860_12_gram47_right_eq box23860_12_gram48_checked box23860_12_gram49_checked

private def box23860_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_12_gram46_right.bind (run row23860Orientation.signs 28 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b321321021b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_12_gram66_run0 : Option (Grid 12) := box23860_12_gram66_run0Rows.map Grid.ofRows
private theorem box23860_12_gram66_run0_eq : (box23860_12_gram46_right.bind (run row23860Orientation.signs 28 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b321321021b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051)) = box23860_12_gram66_run0 := by decide +kernel

private theorem box23860_12_gram66_run : box23860_12_gram46_right.bind (run row23860Orientation.signs 28 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b321321021b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051) = box23860_12_gram66_run0 :=
  box23860_12_gram66_run0_eq

def box23860_12_gram66 : Tree 12 := .close 28 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b321321021b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051
private theorem box23860_12_gram66_checked : box23860_12_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box23860_12_gram66_run (by decide +kernel)

def box23860_12_gram46 : Tree 12 := .split 8 0x32102153502121303210215321303210 1 11 (159657939421676) box23860_12_gram47 box23860_12_gram66
theorem box23860_12_gram46_checked : box23860_12_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_12_gram46_run box23860_12_gram46_left_eq box23860_12_gram46_right_eq box23860_12_gram47_checked box23860_12_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
