module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box07.Bounds

/-! # Gram checks for row 23860 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
private def box23860_7_gram5_run0 : Option (Grid 12) := box23860_7_gram5_run0Rows.map Grid.ofRows
private theorem box23860_7_gram5_run0_eq : (box23860_7_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_7_gram5_run0 := by decide +kernel

private theorem box23860_7_gram5_run : box23860_7_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_7_gram5_run0 :=
  box23860_7_gram5_run0_eq

private def box23860_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram5_run0 0 0 0 5 (163995149921026) false).map Grid.toRows)
private def box23860_7_gram5_left : Option (Grid 12) := box23860_7_gram5_leftRows.map Grid.ofRows
private theorem box23860_7_gram5_left_eq : splitChild? row23860Orientation.signs box23860_7_gram5_run0 0 0 0 5 (163995149921026) false = box23860_7_gram5_left := by decide +kernel

private def box23860_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram5_run0 0 0 0 5 (163995149921026) true).map Grid.toRows)
private def box23860_7_gram5_right : Option (Grid 12) := box23860_7_gram5_rightRows.map Grid.ofRows
private theorem box23860_7_gram5_right_eq : splitChild? row23860Orientation.signs box23860_7_gram5_run0 0 0 0 5 (163995149921026) true = box23860_7_gram5_right := by decide +kernel

private def box23860_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram5_left.bind (run row23860Orientation.signs 32 0x7420421074a994a797a497537053953275327432703292314321956094604260215065402130531042103210738595626052753240519231502164b0926091602150614021305310321061b5738560527532b05140515021215065405310))).map Grid.toRows)
private def box23860_7_gram6_run0 : Option (Grid 12) := box23860_7_gram6_run0Rows.map Grid.ofRows
private theorem box23860_7_gram6_run0_eq : (box23860_7_gram5_left.bind (run row23860Orientation.signs 32 0x7420421074a994a797a497537053953275327432703292314321956094604260215065402130531042103210738595626052753240519231502164b0926091602150614021305310321061b5738560527532b05140515021215065405310)) = box23860_7_gram6_run0 := by decide +kernel

private def box23860_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram6_run0.bind (run row23860Orientation.signs 15 0x7420421074a994a797a49753705395327532743270329231432195609460))).map Grid.toRows)
private def box23860_7_gram6_run32 : Option (Grid 12) := box23860_7_gram6_run32Rows.map Grid.ofRows
private theorem box23860_7_gram6_run32_eq : (box23860_7_gram6_run0.bind (run row23860Orientation.signs 15 0x7420421074a994a797a49753705395327532743270329231432195609460)) = box23860_7_gram6_run32 := by decide +kernel

private theorem box23860_7_gram6_run : box23860_7_gram5_left.bind (run row23860Orientation.signs 47 0x7420421074a994a797a497537053953275327432703292314321956094604260215065402130531042103210738595626052753240519231502164b0926091602150614021305310321061b5738560527532b05140515021215065405310) = box23860_7_gram6_run32 :=
  run_from_eq row23860Orientation.signs 32 15 0x7420421074a994a797a497537053953275327432703292314321956094604260215065402130531042103210738595626052753240519231502164b0926091602150614021305310321061b5738560527532b05140515021215065405310 box23860_7_gram6_run0_eq (box23860_7_gram6_run32_eq)

def box23860_7_gram6 : Tree 12 := .close 47 0x7420421074a994a797a497537053953275327432703292314321956094604260215065402130531042103210738595626052753240519231502164b0926091602150614021305310321061b5738560527532b05140515021215065405310
private theorem box23860_7_gram6_checked : box23860_7_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram6_run (by decide +kernel)

private def box23860_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram5_right.bind (run row23860Orientation.signs 1 0x4251))).map Grid.toRows)
private def box23860_7_gram7_run0 : Option (Grid 12) := box23860_7_gram7_run0Rows.map Grid.ofRows
private theorem box23860_7_gram7_run0_eq : (box23860_7_gram5_right.bind (run row23860Orientation.signs 1 0x4251)) = box23860_7_gram7_run0 := by decide +kernel

private theorem box23860_7_gram7_run : box23860_7_gram5_right.bind (run row23860Orientation.signs 1 0x4251) = box23860_7_gram7_run0 :=
  box23860_7_gram7_run0_eq

private def box23860_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram7_run0 0 0 1 11 (87828585099816) false).map Grid.toRows)
private def box23860_7_gram7_left : Option (Grid 12) := box23860_7_gram7_leftRows.map Grid.ofRows
private theorem box23860_7_gram7_left_eq : splitChild? row23860Orientation.signs box23860_7_gram7_run0 0 0 1 11 (87828585099816) false = box23860_7_gram7_left := by decide +kernel

private def box23860_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram7_run0 0 0 1 11 (87828585099816) true).map Grid.toRows)
private def box23860_7_gram7_right : Option (Grid 12) := box23860_7_gram7_rightRows.map Grid.ofRows
private theorem box23860_7_gram7_right_eq : splitChild? row23860Orientation.signs box23860_7_gram7_run0 0 0 1 11 (87828585099816) true = box23860_7_gram7_right := by decide +kernel

private def box23860_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1))).map Grid.toRows)
private def box23860_7_gram8_run0 : Option (Grid 12) := box23860_7_gram8_run0Rows.map Grid.ofRows
private theorem box23860_7_gram8_run0_eq : (box23860_7_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1)) = box23860_7_gram8_run0 := by decide +kernel

private theorem box23860_7_gram8_run : box23860_7_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1) = box23860_7_gram8_run0 :=
  box23860_7_gram8_run0_eq

private def box23860_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram8_run0 0 0 0 5 (184630388343635) false).map Grid.toRows)
private def box23860_7_gram8_left : Option (Grid 12) := box23860_7_gram8_leftRows.map Grid.ofRows
private theorem box23860_7_gram8_left_eq : splitChild? row23860Orientation.signs box23860_7_gram8_run0 0 0 0 5 (184630388343635) false = box23860_7_gram8_left := by decide +kernel

private def box23860_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram8_run0 0 0 0 5 (184630388343635) true).map Grid.toRows)
private def box23860_7_gram8_right : Option (Grid 12) := box23860_7_gram8_rightRows.map Grid.ofRows
private theorem box23860_7_gram8_right_eq : splitChild? row23860Orientation.signs box23860_7_gram8_run0 0 0 0 5 (184630388343635) true = box23860_7_gram8_right := by decide +kernel

private def box23860_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram8_left.bind (run row23860Orientation.signs 32 0x21303210738521536052753265402130321073852153605275326540213032107385215360527532654021303210738575322130321073854051215095305310))).map Grid.toRows)
private def box23860_7_gram9_run0 : Option (Grid 12) := box23860_7_gram9_run0Rows.map Grid.ofRows
private theorem box23860_7_gram9_run0_eq : (box23860_7_gram8_left.bind (run row23860Orientation.signs 32 0x21303210738521536052753265402130321073852153605275326540213032107385215360527532654021303210738575322130321073854051215095305310)) = box23860_7_gram9_run0 := by decide +kernel

private theorem box23860_7_gram9_run : box23860_7_gram8_left.bind (run row23860Orientation.signs 32 0x21303210738521536052753265402130321073852153605275326540213032107385215360527532654021303210738575322130321073854051215095305310) = box23860_7_gram9_run0 :=
  box23860_7_gram9_run0_eq

private def box23860_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram9_run0 0 0 1 11 (76084880933173) false).map Grid.toRows)
private def box23860_7_gram9_left : Option (Grid 12) := box23860_7_gram9_leftRows.map Grid.ofRows
private theorem box23860_7_gram9_left_eq : splitChild? row23860Orientation.signs box23860_7_gram9_run0 0 0 1 11 (76084880933173) false = box23860_7_gram9_left := by decide +kernel

private def box23860_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram9_run0 0 0 1 11 (76084880933173) true).map Grid.toRows)
private def box23860_7_gram9_right : Option (Grid 12) := box23860_7_gram9_rightRows.map Grid.ofRows
private theorem box23860_7_gram9_right_eq : splitChild? row23860Orientation.signs box23860_7_gram9_run0 0 0 1 11 (76084880933173) true = box23860_7_gram9_right := by decide +kernel

private def box23860_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram9_left.bind (run row23860Orientation.signs 32 0xb187b79571b497a4b7549573954373427132b781b79071b974a994a797a4975374a994a7738597a49753954375327432b96094603240213074a994a7738597a4975342539543605275327432b7819460654032404310738542537153605275324351405164b0654073857532713254b1b051))).map Grid.toRows)
private def box23860_7_gram10_run0 : Option (Grid 12) := box23860_7_gram10_run0Rows.map Grid.ofRows
private theorem box23860_7_gram10_run0_eq : (box23860_7_gram9_left.bind (run row23860Orientation.signs 32 0xb187b79571b497a4b7549573954373427132b781b79071b974a994a797a4975374a994a7738597a49753954375327432b96094603240213074a994a7738597a4975342539543605275327432b7819460654032404310738542537153605275324351405164b0654073857532713254b1b051)) = box23860_7_gram10_run0 := by decide +kernel

private def box23860_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram10_run0.bind (run row23860Orientation.signs 25 0xb187b79571b497a4b7549573954373427132b781b79071b974a994a797a4975374a994a7738597a49753954375327432b960))).map Grid.toRows)
private def box23860_7_gram10_run32 : Option (Grid 12) := box23860_7_gram10_run32Rows.map Grid.ofRows
private theorem box23860_7_gram10_run32_eq : (box23860_7_gram10_run0.bind (run row23860Orientation.signs 25 0xb187b79571b497a4b7549573954373427132b781b79071b974a994a797a4975374a994a7738597a49753954375327432b960)) = box23860_7_gram10_run32 := by decide +kernel

private theorem box23860_7_gram10_run : box23860_7_gram9_left.bind (run row23860Orientation.signs 57 0xb187b79571b497a4b7549573954373427132b781b79071b974a994a797a4975374a994a7738597a49753954375327432b96094603240213074a994a7738597a4975342539543605275327432b7819460654032404310738542537153605275324351405164b0654073857532713254b1b051) = box23860_7_gram10_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0xb187b79571b497a4b7549573954373427132b781b79071b974a994a797a4975374a994a7738597a49753954375327432b96094603240213074a994a7738597a4975342539543605275327432b7819460654032404310738542537153605275324351405164b0654073857532713254b1b051 box23860_7_gram10_run0_eq (box23860_7_gram10_run32_eq)

def box23860_7_gram10 : Tree 12 := .close 57 0xb187b79571b497a4b7549573954373427132b781b79071b974a994a797a4975374a994a7738597a49753954375327432b96094603240213074a994a7738597a4975342539543605275327432b7819460654032404310738542537153605275324351405164b0654073857532713254b1b051
private theorem box23860_7_gram10_checked : box23860_7_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram10_run (by decide +kernel)

private def box23860_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram9_right.bind (run row23860Orientation.signs 32 0xb761b79076909740764070b974a994a771b497a4975375327032b781b751b7909540742074a994a7738597a4975342537153705375327132703232402130742074a994a7738597a4975374534253753270329460324074a995b6738597a49753745342537053753264b0b96094603240431095b661b573854253605275324351405164b061b0b96065407385753254b1b0513210))).map Grid.toRows)
private def box23860_7_gram11_run0 : Option (Grid 12) := box23860_7_gram11_run0Rows.map Grid.ofRows
private theorem box23860_7_gram11_run0_eq : (box23860_7_gram9_right.bind (run row23860Orientation.signs 32 0xb761b79076909740764070b974a994a771b497a4975375327032b781b751b7909540742074a994a7738597a4975342537153705375327132703232402130742074a994a7738597a4975374534253753270329460324074a995b6738597a49753745342537053753264b0b96094603240431095b661b573854253605275324351405164b061b0b96065407385753254b1b0513210)) = box23860_7_gram11_run0 := by decide +kernel

private def box23860_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram11_run0.bind (run row23860Orientation.signs 32 0xb761b79076909740764070b974a994a771b497a4975375327032b781b751b7909540742074a994a7738597a4975342537153705375327132703232402130742074a994a7738597a4975374534253753270329460))).map Grid.toRows)
private def box23860_7_gram11_run32 : Option (Grid 12) := box23860_7_gram11_run32Rows.map Grid.ofRows
private theorem box23860_7_gram11_run32_eq : (box23860_7_gram11_run0.bind (run row23860Orientation.signs 32 0xb761b79076909740764070b974a994a771b497a4975375327032b781b751b7909540742074a994a7738597a4975342537153705375327132703232402130742074a994a7738597a4975374534253753270329460)) = box23860_7_gram11_run32 := by decide +kernel

private def box23860_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram11_run32.bind (run row23860Orientation.signs 10 0xb761b79076909740764070b974a994a771b497a4))).map Grid.toRows)
private def box23860_7_gram11_run64 : Option (Grid 12) := box23860_7_gram11_run64Rows.map Grid.ofRows
private theorem box23860_7_gram11_run64_eq : (box23860_7_gram11_run32.bind (run row23860Orientation.signs 10 0xb761b79076909740764070b974a994a771b497a4)) = box23860_7_gram11_run64 := by decide +kernel

private theorem box23860_7_gram11_run : box23860_7_gram9_right.bind (run row23860Orientation.signs 74 0xb761b79076909740764070b974a994a771b497a4975375327032b781b751b7909540742074a994a7738597a4975342537153705375327132703232402130742074a994a7738597a4975374534253753270329460324074a995b6738597a49753745342537053753264b0b96094603240431095b661b573854253605275324351405164b061b0b96065407385753254b1b0513210) = box23860_7_gram11_run64 :=
  run_from_eq row23860Orientation.signs 32 42 0xb761b79076909740764070b974a994a771b497a4975375327032b781b751b7909540742074a994a7738597a4975342537153705375327132703232402130742074a994a7738597a4975374534253753270329460324074a995b6738597a49753745342537053753264b0b96094603240431095b661b573854253605275324351405164b061b0b96065407385753254b1b0513210 box23860_7_gram11_run0_eq (run_from_eq row23860Orientation.signs 32 10 0xb761b79076909740764070b974a994a771b497a4975375327032b781b751b7909540742074a994a7738597a4975342537153705375327132703232402130742074a994a7738597a4975374534253753270329460 box23860_7_gram11_run32_eq (box23860_7_gram11_run64_eq))

def box23860_7_gram11 : Tree 12 := .close 74 0xb761b79076909740764070b974a994a771b497a4975375327032b781b751b7909540742074a994a7738597a4975342537153705375327132703232402130742074a994a7738597a4975374534253753270329460324074a995b6738597a49753745342537053753264b0b96094603240431095b661b573854253605275324351405164b061b0b96065407385753254b1b0513210
private theorem box23860_7_gram11_checked : box23860_7_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram11_run (by decide +kernel)

def box23860_7_gram9 : Tree 12 := .split 32 0x21303210738521536052753265402130321073852153605275326540213032107385215360527532654021303210738575322130321073854051215095305310 1 11 (76084880933173) box23860_7_gram10 box23860_7_gram11
private theorem box23860_7_gram9_checked : box23860_7_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_7_gram9_run box23860_7_gram9_left_eq box23860_7_gram9_right_eq box23860_7_gram10_checked box23860_7_gram11_checked

private def box23860_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram8_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_7_gram12_run0 : Option (Grid 12) := box23860_7_gram12_run0Rows.map Grid.ofRows
private theorem box23860_7_gram12_run0_eq : (box23860_7_gram8_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_7_gram12_run0 := by decide +kernel

private theorem box23860_7_gram12_run : box23860_7_gram8_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_7_gram12_run0 :=
  box23860_7_gram12_run0_eq

private def box23860_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram12_run0 0 0 1 11 (76084880933173) false).map Grid.toRows)
private def box23860_7_gram12_left : Option (Grid 12) := box23860_7_gram12_leftRows.map Grid.ofRows
private theorem box23860_7_gram12_left_eq : splitChild? row23860Orientation.signs box23860_7_gram12_run0 0 0 1 11 (76084880933173) false = box23860_7_gram12_left := by decide +kernel

private def box23860_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram12_run0 0 0 1 11 (76084880933173) true).map Grid.toRows)
private def box23860_7_gram12_right : Option (Grid 12) := box23860_7_gram12_rightRows.map Grid.ofRows
private theorem box23860_7_gram12_right_eq : splitChild? row23860Orientation.signs box23860_7_gram12_run0 0 0 1 11 (76084880933173) true = box23860_7_gram12_right := by decide +kernel

private def box23860_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram12_left.bind (run row23860Orientation.signs 24 0x73857532738575327385753273857532738565436342753273854253753294b0324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_7_gram13_run0 : Option (Grid 12) := box23860_7_gram13_run0Rows.map Grid.ofRows
private theorem box23860_7_gram13_run0_eq : (box23860_7_gram12_left.bind (run row23860Orientation.signs 24 0x73857532738575327385753273857532738565436342753273854253753294b0324042534351405191b0b96054b1b051)) = box23860_7_gram13_run0 := by decide +kernel

private theorem box23860_7_gram13_run : box23860_7_gram12_left.bind (run row23860Orientation.signs 24 0x73857532738575327385753273857532738565436342753273854253753294b0324042534351405191b0b96054b1b051) = box23860_7_gram13_run0 :=
  box23860_7_gram13_run0_eq

private def box23860_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram13_run0 0 0 0 5 (194948007554940) false).map Grid.toRows)
private def box23860_7_gram13_left : Option (Grid 12) := box23860_7_gram13_leftRows.map Grid.ofRows
private theorem box23860_7_gram13_left_eq : splitChild? row23860Orientation.signs box23860_7_gram13_run0 0 0 0 5 (194948007554940) false = box23860_7_gram13_left := by decide +kernel

private def box23860_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram13_run0 0 0 0 5 (194948007554940) true).map Grid.toRows)
private def box23860_7_gram13_right : Option (Grid 12) := box23860_7_gram13_rightRows.map Grid.ofRows
private theorem box23860_7_gram13_right_eq : splitChild? row23860Orientation.signs box23860_7_gram13_run0 0 0 0 5 (194948007554940) true = box23860_7_gram13_right := by decide +kernel

private def box23860_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram13_left.bind (run row23860Orientation.signs 22 0x94a797a497539543743294b0b96074a994a7738597a49753945395436052753274324351b051405195315310))).map Grid.toRows)
private def box23860_7_gram14_run0 : Option (Grid 12) := box23860_7_gram14_run0Rows.map Grid.ofRows
private theorem box23860_7_gram14_run0_eq : (box23860_7_gram13_left.bind (run row23860Orientation.signs 22 0x94a797a497539543743294b0b96074a994a7738597a49753945395436052753274324351b051405195315310)) = box23860_7_gram14_run0 := by decide +kernel

private theorem box23860_7_gram14_run : box23860_7_gram13_left.bind (run row23860Orientation.signs 22 0x94a797a497539543743294b0b96074a994a7738597a49753945395436052753274324351b051405195315310) = box23860_7_gram14_run0 :=
  box23860_7_gram14_run0_eq

def box23860_7_gram14 : Tree 12 := .close 22 0x94a797a497539543743294b0b96074a994a7738597a49753945395436052753274324351b051405195315310
private theorem box23860_7_gram14_checked : box23860_7_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram14_run (by decide +kernel)

private def box23860_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram13_right.bind (run row23860Orientation.signs 32 0x5297958792878296987597a4975382539543924373427532743298b186b1923194b061b0b960324074a994a797a461939853975394534253215395439043634274324351b0514051953121505310))).map Grid.toRows)
private def box23860_7_gram15_run0 : Option (Grid 12) := box23860_7_gram15_run0Rows.map Grid.ofRows
private theorem box23860_7_gram15_run0_eq : (box23860_7_gram13_right.bind (run row23860Orientation.signs 32 0x5297958792878296987597a4975382539543924373427532743298b186b1923194b061b0b960324074a994a797a461939853975394534253215395439043634274324351b0514051953121505310)) = box23860_7_gram15_run0 := by decide +kernel

private def box23860_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram15_run0.bind (run row23860Orientation.signs 7 0x5297958792878296987597a49753))).map Grid.toRows)
private def box23860_7_gram15_run32 : Option (Grid 12) := box23860_7_gram15_run32Rows.map Grid.ofRows
private theorem box23860_7_gram15_run32_eq : (box23860_7_gram15_run0.bind (run row23860Orientation.signs 7 0x5297958792878296987597a49753)) = box23860_7_gram15_run32 := by decide +kernel

private theorem box23860_7_gram15_run : box23860_7_gram13_right.bind (run row23860Orientation.signs 39 0x5297958792878296987597a4975382539543924373427532743298b186b1923194b061b0b960324074a994a797a461939853975394534253215395439043634274324351b0514051953121505310) = box23860_7_gram15_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x5297958792878296987597a4975382539543924373427532743298b186b1923194b061b0b960324074a994a797a461939853975394534253215395439043634274324351b0514051953121505310 box23860_7_gram15_run0_eq (box23860_7_gram15_run32_eq)

def box23860_7_gram15 : Tree 12 := .close 39 0x5297958792878296987597a4975382539543924373427532743298b186b1923194b061b0b960324074a994a797a461939853975394534253215395439043634274324351b0514051953121505310
private theorem box23860_7_gram15_checked : box23860_7_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram15_run (by decide +kernel)

def box23860_7_gram13 : Tree 12 := .split 24 0x73857532738575327385753273857532738565436342753273854253753294b0324042534351405191b0b96054b1b051 0 5 (194948007554940) box23860_7_gram14 box23860_7_gram15
private theorem box23860_7_gram13_checked : box23860_7_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box23860_7_gram13_run box23860_7_gram13_left_eq box23860_7_gram13_right_eq box23860_7_gram14_checked box23860_7_gram15_checked

private def box23860_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram12_right.bind (run row23860Orientation.signs 19 0x738575327385753273857532738575323240425394b0324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_7_gram16_run0 : Option (Grid 12) := box23860_7_gram16_run0Rows.map Grid.ofRows
private theorem box23860_7_gram16_run0_eq : (box23860_7_gram12_right.bind (run row23860Orientation.signs 19 0x738575327385753273857532738575323240425394b0324042534351405191b0b96054b1b051)) = box23860_7_gram16_run0 := by decide +kernel

private theorem box23860_7_gram16_run : box23860_7_gram12_right.bind (run row23860Orientation.signs 19 0x738575327385753273857532738575323240425394b0324042534351405191b0b96054b1b051) = box23860_7_gram16_run0 :=
  box23860_7_gram16_run0_eq

private def box23860_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram16_run0 0 0 0 5 (194948007554940) false).map Grid.toRows)
private def box23860_7_gram16_left : Option (Grid 12) := box23860_7_gram16_leftRows.map Grid.ofRows
private theorem box23860_7_gram16_left_eq : splitChild? row23860Orientation.signs box23860_7_gram16_run0 0 0 0 5 (194948007554940) false = box23860_7_gram16_left := by decide +kernel

private def box23860_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram16_run0 0 0 0 5 (194948007554940) true).map Grid.toRows)
private def box23860_7_gram16_right : Option (Grid 12) := box23860_7_gram16_rightRows.map Grid.ofRows
private theorem box23860_7_gram16_right_eq : splitChild? row23860Orientation.signs box23860_7_gram16_run0 0 0 0 5 (194948007554940) true = box23860_7_gram16_right := by decide +kernel

private def box23860_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram16_left.bind (run row23860Orientation.signs 23 0x437274a994a7738597a497534253954375327432953194b0b960324073854253605275324351b051405165405310))).map Grid.toRows)
private def box23860_7_gram17_run0 : Option (Grid 12) := box23860_7_gram17_run0Rows.map Grid.ofRows
private theorem box23860_7_gram17_run0_eq : (box23860_7_gram16_left.bind (run row23860Orientation.signs 23 0x437274a994a7738597a497534253954375327432953194b0b960324073854253605275324351b051405165405310)) = box23860_7_gram17_run0 := by decide +kernel

private theorem box23860_7_gram17_run : box23860_7_gram16_left.bind (run row23860Orientation.signs 23 0x437274a994a7738597a497534253954375327432953194b0b960324073854253605275324351b051405165405310) = box23860_7_gram17_run0 :=
  box23860_7_gram17_run0_eq

def box23860_7_gram17 : Tree 12 := .close 23 0x437274a994a7738597a497534253954375327432953194b0b960324073854253605275324351b051405165405310
private theorem box23860_7_gram17_checked : box23860_7_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram17_run (by decide +kernel)

private def box23860_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram16_right.bind (run row23860Orientation.signs 20 0x74a994a797a497539543743294b0b96074a994a797a4975394534253954374324351b05195315310))).map Grid.toRows)
private def box23860_7_gram18_run0 : Option (Grid 12) := box23860_7_gram18_run0Rows.map Grid.ofRows
private theorem box23860_7_gram18_run0_eq : (box23860_7_gram16_right.bind (run row23860Orientation.signs 20 0x74a994a797a497539543743294b0b96074a994a797a4975394534253954374324351b05195315310)) = box23860_7_gram18_run0 := by decide +kernel

private theorem box23860_7_gram18_run : box23860_7_gram16_right.bind (run row23860Orientation.signs 20 0x74a994a797a497539543743294b0b96074a994a797a4975394534253954374324351b05195315310) = box23860_7_gram18_run0 :=
  box23860_7_gram18_run0_eq

def box23860_7_gram18 : Tree 12 := .close 20 0x74a994a797a497539543743294b0b96074a994a797a4975394534253954374324351b05195315310
private theorem box23860_7_gram18_checked : box23860_7_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram18_run (by decide +kernel)

def box23860_7_gram16 : Tree 12 := .split 19 0x738575327385753273857532738575323240425394b0324042534351405191b0b96054b1b051 0 5 (194948007554940) box23860_7_gram17 box23860_7_gram18
private theorem box23860_7_gram16_checked : box23860_7_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram16_run box23860_7_gram16_left_eq box23860_7_gram16_right_eq box23860_7_gram17_checked box23860_7_gram18_checked

def box23860_7_gram12 : Tree 12 := .split 2 0x95305310 1 11 (76084880933173) box23860_7_gram13 box23860_7_gram16
private theorem box23860_7_gram12_checked : box23860_7_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram12_run box23860_7_gram12_left_eq box23860_7_gram12_right_eq box23860_7_gram13_checked box23860_7_gram16_checked

def box23860_7_gram8 : Tree 12 := .split 3 0x4321425354b1 0 5 (184630388343635) box23860_7_gram9 box23860_7_gram12
private theorem box23860_7_gram8_checked : box23860_7_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_7_gram8_run box23860_7_gram8_left_eq box23860_7_gram8_right_eq box23860_7_gram9_checked box23860_7_gram12_checked

private def box23860_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram7_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_7_gram19_run0 : Option (Grid 12) := box23860_7_gram19_run0Rows.map Grid.ofRows
private theorem box23860_7_gram19_run0_eq : (box23860_7_gram7_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_7_gram19_run0 := by decide +kernel

private theorem box23860_7_gram19_run : box23860_7_gram7_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_7_gram19_run0 :=
  box23860_7_gram19_run0_eq

private def box23860_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram19_run0 0 0 0 5 (184630388343635) false).map Grid.toRows)
private def box23860_7_gram19_left : Option (Grid 12) := box23860_7_gram19_leftRows.map Grid.ofRows
private theorem box23860_7_gram19_left_eq : splitChild? row23860Orientation.signs box23860_7_gram19_run0 0 0 0 5 (184630388343635) false = box23860_7_gram19_left := by decide +kernel

private def box23860_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram19_run0 0 0 0 5 (184630388343635) true).map Grid.toRows)
private def box23860_7_gram19_right : Option (Grid 12) := box23860_7_gram19_rightRows.map Grid.ofRows
private theorem box23860_7_gram19_right_eq : splitChild? row23860Orientation.signs box23860_7_gram19_run0 0 0 0 5 (184630388343635) true = box23860_7_gram19_right := by decide +kernel

private def box23860_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram19_left.bind (run row23860Orientation.signs 24 0x7385213032107532213032107385215375322130321073852153753242602130321061b5738560524051215065405310))).map Grid.toRows)
private def box23860_7_gram20_run0 : Option (Grid 12) := box23860_7_gram20_run0Rows.map Grid.ofRows
private theorem box23860_7_gram20_run0_eq : (box23860_7_gram19_left.bind (run row23860Orientation.signs 24 0x7385213032107532213032107385215375322130321073852153753242602130321061b5738560524051215065405310)) = box23860_7_gram20_run0 := by decide +kernel

private theorem box23860_7_gram20_run : box23860_7_gram19_left.bind (run row23860Orientation.signs 24 0x7385213032107532213032107385215375322130321073852153753242602130321061b5738560524051215065405310) = box23860_7_gram20_run0 :=
  box23860_7_gram20_run0_eq

private def box23860_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram20_run0 0 0 1 11 (99572289266459) false).map Grid.toRows)
private def box23860_7_gram20_left : Option (Grid 12) := box23860_7_gram20_leftRows.map Grid.ofRows
private theorem box23860_7_gram20_left_eq : splitChild? row23860Orientation.signs box23860_7_gram20_run0 0 0 1 11 (99572289266459) false = box23860_7_gram20_left := by decide +kernel

private def box23860_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram20_run0 0 0 1 11 (99572289266459) true).map Grid.toRows)
private def box23860_7_gram20_right : Option (Grid 12) := box23860_7_gram20_rightRows.map Grid.ofRows
private theorem box23860_7_gram20_right_eq : splitChild? row23860Orientation.signs box23860_7_gram20_run0 0 0 1 11 (99572289266459) true = box23860_7_gram20_right := by decide +kernel

private def box23860_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram20_left.bind (run row23860Orientation.signs 24 0x94a797a49753954074a994a7738597a4975394609540742095b642537053753243514051954194b064b0b96054b1b051))).map Grid.toRows)
private def box23860_7_gram21_run0 : Option (Grid 12) := box23860_7_gram21_run0Rows.map Grid.ofRows
private theorem box23860_7_gram21_run0_eq : (box23860_7_gram20_left.bind (run row23860Orientation.signs 24 0x94a797a49753954074a994a7738597a4975394609540742095b642537053753243514051954194b064b0b96054b1b051)) = box23860_7_gram21_run0 := by decide +kernel

private theorem box23860_7_gram21_run : box23860_7_gram20_left.bind (run row23860Orientation.signs 24 0x94a797a49753954074a994a7738597a4975394609540742095b642537053753243514051954194b064b0b96054b1b051) = box23860_7_gram21_run0 :=
  box23860_7_gram21_run0_eq

def box23860_7_gram21 : Tree 12 := .close 24 0x94a797a49753954074a994a7738597a4975394609540742095b642537053753243514051954194b064b0b96054b1b051
private theorem box23860_7_gram21_checked : box23860_7_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram21_run (by decide +kernel)

private def box23860_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram20_right.bind (run row23860Orientation.signs 32 0x64727642762164b061b0426076407140742074a994a797a497534253705360527532703294b094604260954065407420431095b67385425370536052753276814351405194b064b061b0b960654073857532713286b154b1b05121303210))).map Grid.toRows)
private def box23860_7_gram22_run0 : Option (Grid 12) := box23860_7_gram22_run0Rows.map Grid.ofRows
private theorem box23860_7_gram22_run0_eq : (box23860_7_gram20_right.bind (run row23860Orientation.signs 32 0x64727642762164b061b0426076407140742074a994a797a497534253705360527532703294b094604260954065407420431095b67385425370536052753276814351405194b064b061b0b960654073857532713286b154b1b05121303210)) = box23860_7_gram22_run0 := by decide +kernel

private def box23860_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram22_run0.bind (run row23860Orientation.signs 15 0x64727642762164b061b0426076407140742074a994a797a4975342537053))).map Grid.toRows)
private def box23860_7_gram22_run32 : Option (Grid 12) := box23860_7_gram22_run32Rows.map Grid.ofRows
private theorem box23860_7_gram22_run32_eq : (box23860_7_gram22_run0.bind (run row23860Orientation.signs 15 0x64727642762164b061b0426076407140742074a994a797a4975342537053)) = box23860_7_gram22_run32 := by decide +kernel

private theorem box23860_7_gram22_run : box23860_7_gram20_right.bind (run row23860Orientation.signs 47 0x64727642762164b061b0426076407140742074a994a797a497534253705360527532703294b094604260954065407420431095b67385425370536052753276814351405194b064b061b0b960654073857532713286b154b1b05121303210) = box23860_7_gram22_run32 :=
  run_from_eq row23860Orientation.signs 32 15 0x64727642762164b061b0426076407140742074a994a797a497534253705360527532703294b094604260954065407420431095b67385425370536052753276814351405194b064b061b0b960654073857532713286b154b1b05121303210 box23860_7_gram22_run0_eq (box23860_7_gram22_run32_eq)

def box23860_7_gram22 : Tree 12 := .close 47 0x64727642762164b061b0426076407140742074a994a797a497534253705360527532703294b094604260954065407420431095b67385425370536052753276814351405194b064b061b0b960654073857532713286b154b1b05121303210
private theorem box23860_7_gram22_checked : box23860_7_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram22_run (by decide +kernel)

def box23860_7_gram20 : Tree 12 := .split 24 0x7385213032107532213032107385215375322130321073852153753242602130321061b5738560524051215065405310 1 11 (99572289266459) box23860_7_gram21 box23860_7_gram22
private theorem box23860_7_gram20_checked : box23860_7_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box23860_7_gram20_run box23860_7_gram20_left_eq box23860_7_gram20_right_eq box23860_7_gram21_checked box23860_7_gram22_checked

private def box23860_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram19_right.bind (run row23860Orientation.signs 3 0x61b5b0515310))).map Grid.toRows)
private def box23860_7_gram23_run0 : Option (Grid 12) := box23860_7_gram23_run0Rows.map Grid.ofRows
private theorem box23860_7_gram23_run0_eq : (box23860_7_gram19_right.bind (run row23860Orientation.signs 3 0x61b5b0515310)) = box23860_7_gram23_run0 := by decide +kernel

private theorem box23860_7_gram23_run : box23860_7_gram19_right.bind (run row23860Orientation.signs 3 0x61b5b0515310) = box23860_7_gram23_run0 :=
  box23860_7_gram23_run0_eq

private def box23860_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram23_run0 0 0 1 11 (99572289266459) false).map Grid.toRows)
private def box23860_7_gram23_left : Option (Grid 12) := box23860_7_gram23_leftRows.map Grid.ofRows
private theorem box23860_7_gram23_left_eq : splitChild? row23860Orientation.signs box23860_7_gram23_run0 0 0 1 11 (99572289266459) false = box23860_7_gram23_left := by decide +kernel

private def box23860_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram23_run0 0 0 1 11 (99572289266459) true).map Grid.toRows)
private def box23860_7_gram23_right : Option (Grid 12) := box23860_7_gram23_rightRows.map Grid.ofRows
private theorem box23860_7_gram23_right_eq : splitChild? row23860Orientation.signs box23860_7_gram23_run0 0 0 1 11 (99572289266459) true = box23860_7_gram23_right := by decide +kernel

private def box23860_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram23_left.bind (run row23860Orientation.signs 17 0x7385753273857532738575327385753294b0324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_7_gram24_run0 : Option (Grid 12) := box23860_7_gram24_run0Rows.map Grid.ofRows
private theorem box23860_7_gram24_run0_eq : (box23860_7_gram23_left.bind (run row23860Orientation.signs 17 0x7385753273857532738575327385753294b0324042534351405191b0b96054b1b051)) = box23860_7_gram24_run0 := by decide +kernel

private theorem box23860_7_gram24_run : box23860_7_gram23_left.bind (run row23860Orientation.signs 17 0x7385753273857532738575327385753294b0324042534351405191b0b96054b1b051) = box23860_7_gram24_run0 :=
  box23860_7_gram24_run0_eq

private def box23860_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram24_run0 0 0 0 5 (194948007554940) false).map Grid.toRows)
private def box23860_7_gram24_left : Option (Grid 12) := box23860_7_gram24_leftRows.map Grid.ofRows
private theorem box23860_7_gram24_left_eq : splitChild? row23860Orientation.signs box23860_7_gram24_run0 0 0 0 5 (194948007554940) false = box23860_7_gram24_left := by decide +kernel

private def box23860_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram24_run0 0 0 0 5 (194948007554940) true).map Grid.toRows)
private def box23860_7_gram24_right : Option (Grid 12) := box23860_7_gram24_rightRows.map Grid.ofRows
private theorem box23860_7_gram24_right_eq : splitChild? row23860Orientation.signs box23860_7_gram24_run0 0 0 0 5 (194948007554940) true = box23860_7_gram24_right := by decide +kernel

private def box23860_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram24_left.bind (run row23860Orientation.signs 28 0x4372734074a994a7738597a4975374534253705375329541953194b091b0b96032107385605275324351b051405132502150654095305310))).map Grid.toRows)
private def box23860_7_gram25_run0 : Option (Grid 12) := box23860_7_gram25_run0Rows.map Grid.ofRows
private theorem box23860_7_gram25_run0_eq : (box23860_7_gram24_left.bind (run row23860Orientation.signs 28 0x4372734074a994a7738597a4975374534253705375329541953194b091b0b96032107385605275324351b051405132502150654095305310)) = box23860_7_gram25_run0 := by decide +kernel

private theorem box23860_7_gram25_run : box23860_7_gram24_left.bind (run row23860Orientation.signs 28 0x4372734074a994a7738597a4975374534253705375329541953194b091b0b96032107385605275324351b051405132502150654095305310) = box23860_7_gram25_run0 :=
  box23860_7_gram25_run0_eq

def box23860_7_gram25 : Tree 12 := .close 28 0x4372734074a994a7738597a4975374534253705375329541953194b091b0b96032107385605275324351b051405132502150654095305310
private theorem box23860_7_gram25_checked : box23860_7_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram25_run (by decide +kernel)

private def box23860_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram24_right.bind (run row23860Orientation.signs 25 0x74a994a7978597a498b37532743294b0b960324074a994a7978597a498b3745342539543b3514351b0514051953195305310))).map Grid.toRows)
private def box23860_7_gram26_run0 : Option (Grid 12) := box23860_7_gram26_run0Rows.map Grid.ofRows
private theorem box23860_7_gram26_run0_eq : (box23860_7_gram24_right.bind (run row23860Orientation.signs 25 0x74a994a7978597a498b37532743294b0b960324074a994a7978597a498b3745342539543b3514351b0514051953195305310)) = box23860_7_gram26_run0 := by decide +kernel

private theorem box23860_7_gram26_run : box23860_7_gram24_right.bind (run row23860Orientation.signs 25 0x74a994a7978597a498b37532743294b0b960324074a994a7978597a498b3745342539543b3514351b0514051953195305310) = box23860_7_gram26_run0 :=
  box23860_7_gram26_run0_eq

def box23860_7_gram26 : Tree 12 := .close 25 0x74a994a7978597a498b37532743294b0b960324074a994a7978597a498b3745342539543b3514351b0514051953195305310
private theorem box23860_7_gram26_checked : box23860_7_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram26_run (by decide +kernel)

def box23860_7_gram24 : Tree 12 := .split 17 0x7385753273857532738575327385753294b0324042534351405191b0b96054b1b051 0 5 (194948007554940) box23860_7_gram25 box23860_7_gram26
private theorem box23860_7_gram24_checked : box23860_7_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box23860_7_gram24_run box23860_7_gram24_left_eq box23860_7_gram24_right_eq box23860_7_gram25_checked box23860_7_gram26_checked

private def box23860_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram23_right.bind (run row23860Orientation.signs 21 0x3240738542537153753273857532713294b03240425386b14351405191b0b96061b554b1b051654161b0))).map Grid.toRows)
private def box23860_7_gram27_run0 : Option (Grid 12) := box23860_7_gram27_run0Rows.map Grid.ofRows
private theorem box23860_7_gram27_run0_eq : (box23860_7_gram23_right.bind (run row23860Orientation.signs 21 0x3240738542537153753273857532713294b03240425386b14351405191b0b96061b554b1b051654161b0)) = box23860_7_gram27_run0 := by decide +kernel

private theorem box23860_7_gram27_run : box23860_7_gram23_right.bind (run row23860Orientation.signs 21 0x3240738542537153753273857532713294b03240425386b14351405191b0b96061b554b1b051654161b0) = box23860_7_gram27_run0 :=
  box23860_7_gram27_run0_eq

private def box23860_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram27_run0 0 0 0 5 (194948007554940) false).map Grid.toRows)
private def box23860_7_gram27_left : Option (Grid 12) := box23860_7_gram27_leftRows.map Grid.ofRows
private theorem box23860_7_gram27_left_eq : splitChild? row23860Orientation.signs box23860_7_gram27_run0 0 0 0 5 (194948007554940) false = box23860_7_gram27_left := by decide +kernel

private def box23860_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_7_gram27_run0 0 0 0 5 (194948007554940) true).map Grid.toRows)
private def box23860_7_gram27_right : Option (Grid 12) := box23860_7_gram27_rightRows.map Grid.ofRows
private theorem box23860_7_gram27_right_eq : splitChild? row23860Orientation.signs box23860_7_gram27_run0 0 0 0 5 (194948007554940) true = box23860_7_gram27_right := by decide +kernel

private def box23860_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram27_left.bind (run row23860Orientation.signs 32 0x746276424231762161b0764074a943a994a7a37597a497537453425371537053a54375327132954194b064b091b0b96032107385a5b4a394ba7474536052b73275327681b3514351b251b051405195313250215095305310))).map Grid.toRows)
private def box23860_7_gram28_run0 : Option (Grid 12) := box23860_7_gram28_run0Rows.map Grid.ofRows
private theorem box23860_7_gram28_run0_eq : (box23860_7_gram27_left.bind (run row23860Orientation.signs 32 0x746276424231762161b0764074a943a994a7a37597a497537453425371537053a54375327132954194b064b091b0b96032107385a5b4a394ba7474536052b73275327681b3514351b251b051405195313250215095305310)) = box23860_7_gram28_run0 := by decide +kernel

private def box23860_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram28_run0.bind (run row23860Orientation.signs 12 0x746276424231762161b0764074a943a994a7a37597a49753))).map Grid.toRows)
private def box23860_7_gram28_run32 : Option (Grid 12) := box23860_7_gram28_run32Rows.map Grid.ofRows
private theorem box23860_7_gram28_run32_eq : (box23860_7_gram28_run0.bind (run row23860Orientation.signs 12 0x746276424231762161b0764074a943a994a7a37597a49753)) = box23860_7_gram28_run32 := by decide +kernel

private theorem box23860_7_gram28_run : box23860_7_gram27_left.bind (run row23860Orientation.signs 44 0x746276424231762161b0764074a943a994a7a37597a497537453425371537053a54375327132954194b064b091b0b96032107385a5b4a394ba7474536052b73275327681b3514351b251b051405195313250215095305310) = box23860_7_gram28_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0x746276424231762161b0764074a943a994a7a37597a497537453425371537053a54375327132954194b064b091b0b96032107385a5b4a394ba7474536052b73275327681b3514351b251b051405195313250215095305310 box23860_7_gram28_run0_eq (box23860_7_gram28_run32_eq)

def box23860_7_gram28 : Tree 12 := .close 44 0x746276424231762161b0764074a943a994a7a37597a497537453425371537053a54375327132954194b064b091b0b96032107385a5b4a394ba7474536052b73275327681b3514351b251b051405195313250215095305310
private theorem box23860_7_gram28_checked : box23860_7_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box23860_7_gram28_run (by decide +kernel)

private def box23860_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_7_gram27_right.bind (run row23860Orientation.signs 30 0x74a994a79785987597a498b374537532954194b091b0b960321074a994a79785738597a498b37453215395437532b3514351b0519531215095305310))).map Grid.toRows)
private def box23860_7_gram29_run0 : Option (Grid 12) := box23860_7_gram29_run0Rows.map Grid.ofRows
private theorem box23860_7_gram29_run0_eq : (box23860_7_gram27_right.bind (run row23860Orientation.signs 30 0x74a994a79785987597a498b374537532954194b091b0b960321074a994a79785738597a498b37453215395437532b3514351b0519531215095305310)) = box23860_7_gram29_run0 := by decide +kernel

private theorem box23860_7_gram29_run : box23860_7_gram27_right.bind (run row23860Orientation.signs 30 0x74a994a79785987597a498b374537532954194b091b0b960321074a994a79785738597a498b37453215395437532b3514351b0519531215095305310) = box23860_7_gram29_run0 :=
  box23860_7_gram29_run0_eq

def box23860_7_gram29 : Tree 12 := .close 30 0x74a994a79785987597a498b374537532954194b091b0b960321074a994a79785738597a498b37453215395437532b3514351b0519531215095305310
private theorem box23860_7_gram29_checked : box23860_7_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box23860_7_gram29_run (by decide +kernel)

def box23860_7_gram27 : Tree 12 := .split 21 0x3240738542537153753273857532713294b03240425386b14351405191b0b96061b554b1b051654161b0 0 5 (194948007554940) box23860_7_gram28 box23860_7_gram29
private theorem box23860_7_gram27_checked : box23860_7_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram27_run box23860_7_gram27_left_eq box23860_7_gram27_right_eq box23860_7_gram28_checked box23860_7_gram29_checked

def box23860_7_gram23 : Tree 12 := .split 3 0x61b5b0515310 1 11 (99572289266459) box23860_7_gram24 box23860_7_gram27
private theorem box23860_7_gram23_checked : box23860_7_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram23_run box23860_7_gram23_left_eq box23860_7_gram23_right_eq box23860_7_gram24_checked box23860_7_gram27_checked

def box23860_7_gram19 : Tree 12 := .split 1 0x54b1 0 5 (184630388343635) box23860_7_gram20 box23860_7_gram23
private theorem box23860_7_gram19_checked : box23860_7_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram19_run box23860_7_gram19_left_eq box23860_7_gram19_right_eq box23860_7_gram20_checked box23860_7_gram23_checked

def box23860_7_gram7 : Tree 12 := .split 1 0x4251 1 11 (87828585099816) box23860_7_gram8 box23860_7_gram19
private theorem box23860_7_gram7_checked : box23860_7_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram7_run box23860_7_gram7_left_eq box23860_7_gram7_right_eq box23860_7_gram8_checked box23860_7_gram19_checked

def box23860_7_gram5 : Tree 12 := .split 3 0x4381845154b1 0 5 (163995149921026) box23860_7_gram6 box23860_7_gram7
theorem box23860_7_gram5_checked : box23860_7_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_7_gram5_run box23860_7_gram5_left_eq box23860_7_gram5_right_eq box23860_7_gram6_checked box23860_7_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
