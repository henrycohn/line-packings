module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1576_right.bind (run row27686Orientation.signs 14 0x6120827321303210213032102130a27392739173a371437132718731))).map Grid.toRows)
private def box27686_18_gram1616_run0 : Option (Grid 12) := box27686_18_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1616_run0_eq : (box27686_18_gram1576_right.bind (run row27686Orientation.signs 14 0x6120827321303210213032102130a27392739173a371437132718731)) = box27686_18_gram1616_run0 := by decide +kernel

private theorem box27686_18_gram1616_run : box27686_18_gram1576_right.bind (run row27686Orientation.signs 14 0x6120827321303210213032102130a27392739173a371437132718731) = box27686_18_gram1616_run0 :=
  box27686_18_gram1616_run0_eq

private def box27686_18_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1616_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram1616_left : Option (Grid 12) := box27686_18_gram1616_leftRows.map Grid.ofRows
private theorem box27686_18_gram1616_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1616_run0 0 0 1 10 (92309950884086) false = box27686_18_gram1616_left := by decide +kernel

private def box27686_18_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1616_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram1616_right : Option (Grid 12) := box27686_18_gram1616_rightRows.map Grid.ofRows
private theorem box27686_18_gram1616_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1616_run0 0 0 1 10 (92309950884086) true = box27686_18_gram1616_right := by decide +kernel

private def box27686_18_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1616_left.bind (run row27686Orientation.signs 32 0x8562865285a152a18571a27182712180862086b982a781a721a7a187608440937183847381738073645396726472607287a1738198718471547163714371a2719271827142717651974197318731923170319174978371837083817387a175a1))).map Grid.toRows)
private def box27686_18_gram1617_run0 : Option (Grid 12) := box27686_18_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1617_run0_eq : (box27686_18_gram1616_left.bind (run row27686Orientation.signs 32 0x8562865285a152a18571a27182712180862086b982a781a721a7a187608440937183847381738073645396726472607287a1738198718471547163714371a2719271827142717651974197318731923170319174978371837083817387a175a1)) = box27686_18_gram1617_run0 := by decide +kernel

private def box27686_18_gram1617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1617_run0.bind (run row27686Orientation.signs 16 0x8562865285a152a18571a27182712180862086b982a781a721a7a18760844093))).map Grid.toRows)
private def box27686_18_gram1617_run32 : Option (Grid 12) := box27686_18_gram1617_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1617_run32_eq : (box27686_18_gram1617_run0.bind (run row27686Orientation.signs 16 0x8562865285a152a18571a27182712180862086b982a781a721a7a18760844093)) = box27686_18_gram1617_run32 := by decide +kernel

private theorem box27686_18_gram1617_run : box27686_18_gram1616_left.bind (run row27686Orientation.signs 48 0x8562865285a152a18571a27182712180862086b982a781a721a7a187608440937183847381738073645396726472607287a1738198718471547163714371a2719271827142717651974197318731923170319174978371837083817387a175a1) = box27686_18_gram1617_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x8562865285a152a18571a27182712180862086b982a781a721a7a187608440937183847381738073645396726472607287a1738198718471547163714371a2719271827142717651974197318731923170319174978371837083817387a175a1 box27686_18_gram1617_run0_eq (box27686_18_gram1617_run32_eq)

def box27686_18_gram1617 : Tree 12 := .close 48 0x8562865285a152a18571a27182712180862086b982a781a721a7a187608440937183847381738073645396726472607287a1738198718471547163714371a2719271827142717651974197318731923170319174978371837083817387a175a1
private theorem box27686_18_gram1617_checked : box27686_18_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1616_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1617_run (by decide +kernel)

private def box27686_18_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1616_right.bind (run row27686Orientation.signs 11 0x439087a1a051504387a275a154a182a1a271a9414031))).map Grid.toRows)
private def box27686_18_gram1618_run0 : Option (Grid 12) := box27686_18_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1618_run0_eq : (box27686_18_gram1616_right.bind (run row27686Orientation.signs 11 0x439087a1a051504387a275a154a182a1a271a9414031)) = box27686_18_gram1618_run0 := by decide +kernel

private theorem box27686_18_gram1618_run : box27686_18_gram1616_right.bind (run row27686Orientation.signs 11 0x439087a1a051504387a275a154a182a1a271a9414031) = box27686_18_gram1618_run0 :=
  box27686_18_gram1618_run0_eq

private def box27686_18_gram1618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1618_run0 0 0 1 7 (-38537042007360) false).map Grid.toRows)
private def box27686_18_gram1618_left : Option (Grid 12) := box27686_18_gram1618_leftRows.map Grid.ofRows
private theorem box27686_18_gram1618_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1618_run0 0 0 1 7 (-38537042007360) false = box27686_18_gram1618_left := by decide +kernel

private def box27686_18_gram1618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1618_run0 0 0 1 7 (-38537042007360) true).map Grid.toRows)
private def box27686_18_gram1618_right : Option (Grid 12) := box27686_18_gram1618_rightRows.map Grid.ofRows
private theorem box27686_18_gram1618_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1618_run0 0 0 1 7 (-38537042007360) true = box27686_18_gram1618_right := by decide +kernel

private def box27686_18_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1618_left.bind (run row27686Orientation.signs 5 0x81a771a5a17587317531))).map Grid.toRows)
private def box27686_18_gram1619_run0 : Option (Grid 12) := box27686_18_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1619_run0_eq : (box27686_18_gram1618_left.bind (run row27686Orientation.signs 5 0x81a771a5a17587317531)) = box27686_18_gram1619_run0 := by decide +kernel

private theorem box27686_18_gram1619_run : box27686_18_gram1618_left.bind (run row27686Orientation.signs 5 0x81a771a5a17587317531) = box27686_18_gram1619_run0 :=
  box27686_18_gram1619_run0_eq

def box27686_18_gram1619 : Tree 12 := .close 5 0x81a771a5a17587317531
private theorem box27686_18_gram1619_checked : box27686_18_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1618_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1619_run (by decide +kernel)

private def box27686_18_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1618_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675862176216175762121306120321076929672827197419731923192a02130321091437692607298719571a2717051a941923192a04390a980213082a732a74093a073807391439043a37275a1a971a471a3714371a2717051974197317031))).map Grid.toRows)
private def box27686_18_gram1620_run0 : Option (Grid 12) := box27686_18_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1620_run0_eq : (box27686_18_gram1618_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675862176216175762121306120321076929672827197419731923192a02130321091437692607298719571a2717051a941923192a04390a980213082a732a74093a073807391439043a37275a1a971a471a3714371a2717051974197317031)) = box27686_18_gram1620_run0 := by decide +kernel

private def box27686_18_gram1620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1620_run0.bind (run row27686Orientation.signs 19 0x86b996b898b69675862176216175762121306120321076929672827197419731923192a02130))).map Grid.toRows)
private def box27686_18_gram1620_run32 : Option (Grid 12) := box27686_18_gram1620_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1620_run32_eq : (box27686_18_gram1620_run0.bind (run row27686Orientation.signs 19 0x86b996b898b69675862176216175762121306120321076929672827197419731923192a02130)) = box27686_18_gram1620_run32 := by decide +kernel

private theorem box27686_18_gram1620_run : box27686_18_gram1618_right.bind (run row27686Orientation.signs 51 0x86b996b898b69675862176216175762121306120321076929672827197419731923192a02130321091437692607298719571a2717051a941923192a04390a980213082a732a74093a073807391439043a37275a1a971a471a3714371a2717051974197317031) = box27686_18_gram1620_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b69675862176216175762121306120321076929672827197419731923192a02130321091437692607298719571a2717051a941923192a04390a980213082a732a74093a073807391439043a37275a1a971a471a3714371a2717051974197317031 box27686_18_gram1620_run0_eq (box27686_18_gram1620_run32_eq)

def box27686_18_gram1620 : Tree 12 := .close 51 0x86b996b898b69675862176216175762121306120321076929672827197419731923192a02130321091437692607298719571a2717051a941923192a04390a980213082a732a74093a073807391439043a37275a1a971a471a3714371a2717051974197317031
private theorem box27686_18_gram1620_checked : box27686_18_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1618_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1620_run (by decide +kernel)

def box27686_18_gram1618 : Tree 12 := .split 11 0x439087a1a051504387a275a154a182a1a271a9414031 1 7 (-38537042007360) box27686_18_gram1619 box27686_18_gram1620
private theorem box27686_18_gram1618_checked : box27686_18_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1616_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1618_run box27686_18_gram1618_left_eq box27686_18_gram1618_right_eq box27686_18_gram1619_checked box27686_18_gram1620_checked

def box27686_18_gram1616 : Tree 12 := .split 14 0x6120827321303210213032102130a27392739173a371437132718731 1 10 (92309950884086) box27686_18_gram1617 box27686_18_gram1618
theorem box27686_18_gram1616_checked : box27686_18_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1576_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1616_run box27686_18_gram1616_left_eq box27686_18_gram1616_right_eq box27686_18_gram1617_checked box27686_18_gram1618_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
