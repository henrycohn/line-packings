module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.Bounds

/-! # Gram checks for row 21995 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_3_gram35_run : box21995_3_gram13_right.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram13_right :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram13_right

private def box21995_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram13_right 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box21995_3_gram35_left : Option (Grid 12) := box21995_3_gram35_leftRows.map Grid.ofRows
private theorem box21995_3_gram35_left_eq : splitChild? row21995Orientation.signs box21995_3_gram13_right 0 0 0 5 (183703308021025) false = box21995_3_gram35_left := by decide +kernel

private def box21995_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram13_right 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box21995_3_gram35_right : Option (Grid 12) := box21995_3_gram35_rightRows.map Grid.ofRows
private theorem box21995_3_gram35_right_eq : splitChild? row21995Orientation.signs box21995_3_gram13_right 0 0 0 5 (183703308021025) true = box21995_3_gram35_right := by decide +kernel

private def box21995_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram35_left.bind (run row21995Orientation.signs 7 0x2130321073852130321021505310))).map Grid.toRows)
private def box21995_3_gram36_run0 : Option (Grid 12) := box21995_3_gram36_run0Rows.map Grid.ofRows
private theorem box21995_3_gram36_run0_eq : (box21995_3_gram35_left.bind (run row21995Orientation.signs 7 0x2130321073852130321021505310)) = box21995_3_gram36_run0 := by decide +kernel

private theorem box21995_3_gram36_run : box21995_3_gram35_left.bind (run row21995Orientation.signs 7 0x2130321073852130321021505310) = box21995_3_gram36_run0 :=
  box21995_3_gram36_run0_eq

private def box21995_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram36_run0 0 0 1 11 (99269610860842) false).map Grid.toRows)
private def box21995_3_gram36_left : Option (Grid 12) := box21995_3_gram36_leftRows.map Grid.ofRows
private theorem box21995_3_gram36_left_eq : splitChild? row21995Orientation.signs box21995_3_gram36_run0 0 0 1 11 (99269610860842) false = box21995_3_gram36_left := by decide +kernel

private def box21995_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram36_run0 0 0 1 11 (99269610860842) true).map Grid.toRows)
private def box21995_3_gram36_right : Option (Grid 12) := box21995_3_gram36_rightRows.map Grid.ofRows
private theorem box21995_3_gram36_right_eq : splitChild? row21995Orientation.signs box21995_3_gram36_run0 0 0 1 11 (99269610860842) true = box21995_3_gram36_right := by decide +kernel

private def box21995_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram36_left.bind (run row21995Orientation.signs 17 0x73857532738575327385753265b154b191b061b0b690b49073857532b05121303210))).map Grid.toRows)
private def box21995_3_gram37_run0 : Option (Grid 12) := box21995_3_gram37_run0Rows.map Grid.ofRows
private theorem box21995_3_gram37_run0_eq : (box21995_3_gram36_left.bind (run row21995Orientation.signs 17 0x73857532738575327385753265b154b191b061b0b690b49073857532b05121303210)) = box21995_3_gram37_run0 := by decide +kernel

private theorem box21995_3_gram37_run : box21995_3_gram36_left.bind (run row21995Orientation.signs 17 0x73857532738575327385753265b154b191b061b0b690b49073857532b05121303210) = box21995_3_gram37_run0 :=
  box21995_3_gram37_run0_eq

private def box21995_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram37_run0 0 0 0 5 (172922148648415) false).map Grid.toRows)
private def box21995_3_gram37_left : Option (Grid 12) := box21995_3_gram37_leftRows.map Grid.ofRows
private theorem box21995_3_gram37_left_eq : splitChild? row21995Orientation.signs box21995_3_gram37_run0 0 0 0 5 (172922148648415) false = box21995_3_gram37_left := by decide +kernel

private def box21995_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram37_run0 0 0 0 5 (172922148648415) true).map Grid.toRows)
private def box21995_3_gram37_right : Option (Grid 12) := box21995_3_gram37_rightRows.map Grid.ofRows
private theorem box21995_3_gram37_right_eq : splitChild? row21995Orientation.signs box21995_3_gram37_run0 0 0 0 5 (172922148648415) true = box21995_3_gram37_right := by decide +kernel

private def box21995_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram37_left.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a1649783a8b261b29762b732713276b1b7817451b251a6b091b0b69021309210321074baa0877385718598b382538153715380537053a8b2a0b2b7627652b732753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_3_gram38_run0 : Option (Grid 12) := box21995_3_gram38_run0Rows.map Grid.ofRows
private theorem box21995_3_gram38_run0_eq : (box21995_3_gram37_left.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a1649783a8b261b29762b732713276b1b7817451b251a6b091b0b69021309210321074baa0877385718598b382538153715380537053a8b2a0b2b7627652b732753282b1b351b251b051325021505310)) = box21995_3_gram38_run0 := by decide +kernel

private def box21995_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram38_run0.bind (run row21995Orientation.signs 12 0xb1a7a187a1947194a1649783a8b261b29762b732713276b1))).map Grid.toRows)
private def box21995_3_gram38_run32 : Option (Grid 12) := box21995_3_gram38_run32Rows.map Grid.ofRows
private theorem box21995_3_gram38_run32_eq : (box21995_3_gram38_run0.bind (run row21995Orientation.signs 12 0xb1a7a187a1947194a1649783a8b261b29762b732713276b1)) = box21995_3_gram38_run32 := by decide +kernel

private theorem box21995_3_gram38_run : box21995_3_gram37_left.bind (run row21995Orientation.signs 44 0xb1a7a187a1947194a1649783a8b261b29762b732713276b1b7817451b251a6b091b0b69021309210321074baa0877385718598b382538153715380537053a8b2a0b2b7627652b732753282b1b351b251b051325021505310) = box21995_3_gram38_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb1a7a187a1947194a1649783a8b261b29762b732713276b1b7817451b251a6b091b0b69021309210321074baa0877385718598b382538153715380537053a8b2a0b2b7627652b732753282b1b351b251b051325021505310 box21995_3_gram38_run0_eq (box21995_3_gram38_run32_eq)

def box21995_3_gram38 : Tree 12 := .close 44 0xb1a7a187a1947194a1649783a8b261b29762b732713276b1b7817451b251a6b091b0b69021309210321074baa0877385718598b382538153715380537053a8b2a0b2b7627652b732753282b1b351b251b051325021505310
private theorem box21995_3_gram38_checked : box21995_3_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram38_run (by decide +kernel)

private def box21995_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram37_right.bind (run row21995Orientation.signs 32 0xb475b7a4b754b4537453753254714371745143515431437571949762713274b176b07450921074ba97b8738571537053b73275327132703254b1b781b4603210738598b37153b762765275327132b351b251b05121505310))).map Grid.toRows)
private def box21995_3_gram39_run0 : Option (Grid 12) := box21995_3_gram39_run0Rows.map Grid.ofRows
private theorem box21995_3_gram39_run0_eq : (box21995_3_gram37_right.bind (run row21995Orientation.signs 32 0xb475b7a4b754b4537453753254714371745143515431437571949762713274b176b07450921074ba97b8738571537053b73275327132703254b1b781b4603210738598b37153b762765275327132b351b251b05121505310)) = box21995_3_gram39_run0 := by decide +kernel

private def box21995_3_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram39_run0.bind (run row21995Orientation.signs 12 0xb475b7a4b754b45374537532547143717451435154314375))).map Grid.toRows)
private def box21995_3_gram39_run32 : Option (Grid 12) := box21995_3_gram39_run32Rows.map Grid.ofRows
private theorem box21995_3_gram39_run32_eq : (box21995_3_gram39_run0.bind (run row21995Orientation.signs 12 0xb475b7a4b754b45374537532547143717451435154314375)) = box21995_3_gram39_run32 := by decide +kernel

private theorem box21995_3_gram39_run : box21995_3_gram37_right.bind (run row21995Orientation.signs 44 0xb475b7a4b754b4537453753254714371745143515431437571949762713274b176b07450921074ba97b8738571537053b73275327132703254b1b781b4603210738598b37153b762765275327132b351b251b05121505310) = box21995_3_gram39_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb475b7a4b754b4537453753254714371745143515431437571949762713274b176b07450921074ba97b8738571537053b73275327132703254b1b781b4603210738598b37153b762765275327132b351b251b05121505310 box21995_3_gram39_run0_eq (box21995_3_gram39_run32_eq)

def box21995_3_gram39 : Tree 12 := .close 44 0xb475b7a4b754b4537453753254714371745143515431437571949762713274b176b07450921074ba97b8738571537053b73275327132703254b1b781b4603210738598b37153b762765275327132b351b251b05121505310
private theorem box21995_3_gram39_checked : box21995_3_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram39_run (by decide +kernel)

def box21995_3_gram37 : Tree 12 := .split 17 0x73857532738575327385753265b154b191b061b0b690b49073857532b05121303210 0 5 (172922148648415) box21995_3_gram38 box21995_3_gram39
private theorem box21995_3_gram37_checked : box21995_3_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram37_run box21995_3_gram37_left_eq box21995_3_gram37_right_eq box21995_3_gram38_checked box21995_3_gram39_checked

private def box21995_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram36_right.bind (run row21995Orientation.signs 14 0x9783738575327385753254b1b46073857532b6907385753298b1b051))).map Grid.toRows)
private def box21995_3_gram40_run0 : Option (Grid 12) := box21995_3_gram40_run0Rows.map Grid.ofRows
private theorem box21995_3_gram40_run0_eq : (box21995_3_gram36_right.bind (run row21995Orientation.signs 14 0x9783738575327385753254b1b46073857532b6907385753298b1b051)) = box21995_3_gram40_run0 := by decide +kernel

private theorem box21995_3_gram40_run : box21995_3_gram36_right.bind (run row21995Orientation.signs 14 0x9783738575327385753254b1b46073857532b6907385753298b1b051) = box21995_3_gram40_run0 :=
  box21995_3_gram40_run0_eq

private def box21995_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram40_run0 0 0 0 5 (172922148648415) false).map Grid.toRows)
private def box21995_3_gram40_left : Option (Grid 12) := box21995_3_gram40_leftRows.map Grid.ofRows
private theorem box21995_3_gram40_left_eq : splitChild? row21995Orientation.signs box21995_3_gram40_run0 0 0 0 5 (172922148648415) false = box21995_3_gram40_left := by decide +kernel

private def box21995_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram40_run0 0 0 0 5 (172922148648415) true).map Grid.toRows)
private def box21995_3_gram40_right : Option (Grid 12) := box21995_3_gram40_rightRows.map Grid.ofRows
private theorem box21995_3_gram40_right_eq : splitChild? row21995Orientation.signs box21995_3_gram40_run0 0 0 0 5 (172922148648415) true = box21995_3_gram40_right := by decide +kernel

private def box21995_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram40_left.bind (run row21995Orientation.signs 28 0x9174745343727532713297b197815471b741423191b074502130321074ba73857185815371537053b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_3_gram41_run0 : Option (Grid 12) := box21995_3_gram41_run0Rows.map Grid.ofRows
private theorem box21995_3_gram41_run0_eq : (box21995_3_gram40_left.bind (run row21995Orientation.signs 28 0x9174745343727532713297b197815471b741423191b074502130321074ba73857185815371537053b7327532b351b251b051325021505310)) = box21995_3_gram41_run0 := by decide +kernel

private theorem box21995_3_gram41_run : box21995_3_gram40_left.bind (run row21995Orientation.signs 28 0x9174745343727532713297b197815471b741423191b074502130321074ba73857185815371537053b7327532b351b251b051325021505310) = box21995_3_gram41_run0 :=
  box21995_3_gram41_run0_eq

def box21995_3_gram41 : Tree 12 := .close 28 0x9174745343727532713297b197815471b741423191b074502130321074ba73857185815371537053b7327532b351b251b051325021505310
private theorem box21995_3_gram41_checked : box21995_3_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram41_run (by decide +kernel)

private def box21995_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram40_right.bind (run row21995Orientation.signs 24 0x754174ba71947153713254b17491b74197b091b0b460745074ba738571537053b7327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_3_gram42_run0 : Option (Grid 12) := box21995_3_gram42_run0Rows.map Grid.ofRows
private theorem box21995_3_gram42_run0_eq : (box21995_3_gram40_right.bind (run row21995Orientation.signs 24 0x754174ba71947153713254b17491b74197b091b0b460745074ba738571537053b7327132b351b251b051325021505310)) = box21995_3_gram42_run0 := by decide +kernel

private theorem box21995_3_gram42_run : box21995_3_gram40_right.bind (run row21995Orientation.signs 24 0x754174ba71947153713254b17491b74197b091b0b460745074ba738571537053b7327132b351b251b051325021505310) = box21995_3_gram42_run0 :=
  box21995_3_gram42_run0_eq

def box21995_3_gram42 : Tree 12 := .close 24 0x754174ba71947153713254b17491b74197b091b0b460745074ba738571537053b7327132b351b251b051325021505310
private theorem box21995_3_gram42_checked : box21995_3_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram42_run (by decide +kernel)

def box21995_3_gram40 : Tree 12 := .split 14 0x9783738575327385753254b1b46073857532b6907385753298b1b051 0 5 (172922148648415) box21995_3_gram41 box21995_3_gram42
private theorem box21995_3_gram40_checked : box21995_3_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram40_run box21995_3_gram40_left_eq box21995_3_gram40_right_eq box21995_3_gram41_checked box21995_3_gram42_checked

def box21995_3_gram36 : Tree 12 := .split 7 0x2130321073852130321021505310 1 11 (99269610860842) box21995_3_gram37 box21995_3_gram40
private theorem box21995_3_gram36_checked : box21995_3_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram36_run box21995_3_gram36_left_eq box21995_3_gram36_right_eq box21995_3_gram37_checked box21995_3_gram40_checked

private theorem box21995_3_gram43_run : box21995_3_gram35_right.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram35_right :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram35_right

private def box21995_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram35_right 0 0 1 11 (99269610860842) false).map Grid.toRows)
private def box21995_3_gram43_left : Option (Grid 12) := box21995_3_gram43_leftRows.map Grid.ofRows
private theorem box21995_3_gram43_left_eq : splitChild? row21995Orientation.signs box21995_3_gram35_right 0 0 1 11 (99269610860842) false = box21995_3_gram43_left := by decide +kernel

private def box21995_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram35_right 0 0 1 11 (99269610860842) true).map Grid.toRows)
private def box21995_3_gram43_right : Option (Grid 12) := box21995_3_gram43_rightRows.map Grid.ofRows
private theorem box21995_3_gram43_right_eq : splitChild? row21995Orientation.signs box21995_3_gram35_right 0 0 1 11 (99269610860842) true = box21995_3_gram43_right := by decide +kernel

private theorem box21995_3_gram44_run : box21995_3_gram43_left.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram43_left :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram43_left

private def box21995_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram43_left 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box21995_3_gram44_left : Option (Grid 12) := box21995_3_gram44_leftRows.map Grid.ofRows
private theorem box21995_3_gram44_left_eq : splitChild? row21995Orientation.signs box21995_3_gram43_left 0 0 0 5 (194484467393635) false = box21995_3_gram44_left := by decide +kernel

private def box21995_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram43_left 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box21995_3_gram44_right : Option (Grid 12) := box21995_3_gram44_rightRows.map Grid.ofRows
private theorem box21995_3_gram44_right_eq : splitChild? row21995Orientation.signs box21995_3_gram43_left 0 0 0 5 (194484467393635) true = box21995_3_gram44_right := by decide +kernel

private def box21995_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram44_left.bind (run row21995Orientation.signs 16 0x7385753286b97385753292b0b690b4903210738598b3b351b251b05121505310))).map Grid.toRows)
private def box21995_3_gram45_run0 : Option (Grid 12) := box21995_3_gram45_run0Rows.map Grid.ofRows
private theorem box21995_3_gram45_run0_eq : (box21995_3_gram44_left.bind (run row21995Orientation.signs 16 0x7385753286b97385753292b0b690b4903210738598b3b351b251b05121505310)) = box21995_3_gram45_run0 := by decide +kernel

private theorem box21995_3_gram45_run : box21995_3_gram44_left.bind (run row21995Orientation.signs 16 0x7385753286b97385753292b0b690b4903210738598b3b351b251b05121505310) = box21995_3_gram45_run0 :=
  box21995_3_gram45_run0_eq

private def box21995_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram45_run0 0 0 1 11 (93380943310542) false).map Grid.toRows)
private def box21995_3_gram45_left : Option (Grid 12) := box21995_3_gram45_leftRows.map Grid.ofRows
private theorem box21995_3_gram45_left_eq : splitChild? row21995Orientation.signs box21995_3_gram45_run0 0 0 1 11 (93380943310542) false = box21995_3_gram45_left := by decide +kernel

private def box21995_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram45_run0 0 0 1 11 (93380943310542) true).map Grid.toRows)
private def box21995_3_gram45_right : Option (Grid 12) := box21995_3_gram45_rightRows.map Grid.ofRows
private theorem box21995_3_gram45_right_eq : splitChild? row21995Orientation.signs box21995_3_gram45_run0 0 0 1 11 (93380943310542) true = box21995_3_gram45_right := by decide +kernel

private def box21995_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram45_left.bind (run row21995Orientation.signs 32 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b154b1a891b7815481405192b091b061b0b690a690b460946074ba84a7a0877385a1b49783908371537053b73275327132703274b154b1b7814051b690b46074ba738598b390837153a8b2b7327532713254b1749191b0b690b460b31084b6738598b3978382538053a0b2976276527532713286b185b165b1b351b251b05161b0))).map Grid.toRows)
private def box21995_3_gram46_run0 : Option (Grid 12) := box21995_3_gram46_run0Rows.map Grid.ofRows
private theorem box21995_3_gram46_run0_eq : (box21995_3_gram45_left.bind (run row21995Orientation.signs 32 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b154b1a891b7815481405192b091b061b0b690a690b460946074ba84a7a0877385a1b49783908371537053b73275327132703274b154b1b7814051b690b46074ba738598b390837153a8b2b7327532713254b1749191b0b690b460b31084b6738598b3978382538053a0b2976276527532713286b185b165b1b351b251b05161b0)) = box21995_3_gram46_run0 := by decide +kernel

private def box21995_3_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram46_run0.bind (run row21995Orientation.signs 32 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b154b1a891b7815481405192b091b061b0b690a690b460946074ba84a7a0877385a1b49783908371537053b73275327132703274b154b1b7814051b690b46074ba))).map Grid.toRows)
private def box21995_3_gram46_run32 : Option (Grid 12) := box21995_3_gram46_run32Rows.map Grid.ofRows
private theorem box21995_3_gram46_run32_eq : (box21995_3_gram46_run0.bind (run row21995Orientation.signs 32 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b154b1a891b7815481405192b091b061b0b690a690b460946074ba84a7a0877385a1b49783908371537053b73275327132703274b154b1b7814051b690b46074ba)) = box21995_3_gram46_run32 := by decide +kernel

private def box21995_3_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram46_run32.bind (run row21995Orientation.signs 32 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b1))).map Grid.toRows)
private def box21995_3_gram46_run64 : Option (Grid 12) := box21995_3_gram46_run64Rows.map Grid.ofRows
private theorem box21995_3_gram46_run64_eq : (box21995_3_gram46_run32.bind (run row21995Orientation.signs 32 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b1)) = box21995_3_gram46_run64 := by decide +kernel

private def box21995_3_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram46_run64.bind (run row21995Orientation.signs 10 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3))).map Grid.toRows)
private def box21995_3_gram46_run96 : Option (Grid 12) := box21995_3_gram46_run96Rows.map Grid.ofRows
private theorem box21995_3_gram46_run96_eq : (box21995_3_gram46_run64.bind (run row21995Orientation.signs 10 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3)) = box21995_3_gram46_run96 := by decide +kernel

private theorem box21995_3_gram46_run : box21995_3_gram45_left.bind (run row21995Orientation.signs 106 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b154b1a891b7815481405192b091b061b0b690a690b460946074ba84a7a0877385a1b49783908371537053b73275327132703274b154b1b7814051b690b46074ba738598b390837153a8b2b7327532713254b1749191b0b690b460b31084b6738598b3978382538053a0b2976276527532713286b185b165b1b351b251b05161b0) = box21995_3_gram46_run96 :=
  run_from_eq row21995Orientation.signs 32 74 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b154b1a891b7815481405192b091b061b0b690a690b460946074ba84a7a0877385a1b49783908371537053b73275327132703274b154b1b7814051b690b46074ba738598b390837153a8b2b7327532713254b1749191b0b690b460b31084b6738598b3978382538053a0b2976276527532713286b185b165b1b351b251b05161b0 box21995_3_gram46_run0_eq (run_from_eq row21995Orientation.signs 32 42 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b154b1a891b7815481405192b091b061b0b690a690b460946074ba84a7a0877385a1b49783908371537053b73275327132703274b154b1b7814051b690b46074ba box21995_3_gram46_run32_eq (run_from_eq row21995Orientation.signs 32 10 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b1 box21995_3_gram46_run64_eq (box21995_3_gram46_run96_eq)))

def box21995_3_gram46 : Tree 12 := .close 106 0xa1b8a8b781a7a187b7a4a1947194a164a85497b3a5b39762713276b1a5b154b1b7815481b451845174515431a6b0b460946074baa3b884a7a087738543757194a16497b397627652b73275327132703265b174b154b1a891b7815481405192b091b061b0b690a690b460946074ba84a7a0877385a1b49783908371537053b73275327132703274b154b1b7814051b690b46074ba738598b390837153a8b2b7327532713254b1749191b0b690b460b31084b6738598b3978382538053a0b2976276527532713286b185b165b1b351b251b05161b0
private theorem box21995_3_gram46_checked : box21995_3_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram46_run (by decide +kernel)

private def box21995_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram45_right.bind (run row21995Orientation.signs 32 0xb17571b4b7a4b45374534372753274b142b1b7815471b4517451435154314231b46074ba7385437571949783b7327532713254b174514051b46074ba7385715397627652b732753265b154b1749191b061b0b690b460b310738598b392b397837153976276527532713285b165b1b351b251b05161b0))).map Grid.toRows)
private def box21995_3_gram47_run0 : Option (Grid 12) := box21995_3_gram47_run0Rows.map Grid.ofRows
private theorem box21995_3_gram47_run0_eq : (box21995_3_gram45_right.bind (run row21995Orientation.signs 32 0xb17571b4b7a4b45374534372753274b142b1b7815471b4517451435154314231b46074ba7385437571949783b7327532713254b174514051b46074ba7385715397627652b732753265b154b1749191b061b0b690b460b310738598b392b397837153976276527532713285b165b1b351b251b05161b0)) = box21995_3_gram47_run0 := by decide +kernel

private def box21995_3_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram47_run0.bind (run row21995Orientation.signs 27 0xb17571b4b7a4b45374534372753274b142b1b7815471b4517451435154314231b46074ba7385437571949783b7327532713254b17451))).map Grid.toRows)
private def box21995_3_gram47_run32 : Option (Grid 12) := box21995_3_gram47_run32Rows.map Grid.ofRows
private theorem box21995_3_gram47_run32_eq : (box21995_3_gram47_run0.bind (run row21995Orientation.signs 27 0xb17571b4b7a4b45374534372753274b142b1b7815471b4517451435154314231b46074ba7385437571949783b7327532713254b17451)) = box21995_3_gram47_run32 := by decide +kernel

private theorem box21995_3_gram47_run : box21995_3_gram45_right.bind (run row21995Orientation.signs 59 0xb17571b4b7a4b45374534372753274b142b1b7815471b4517451435154314231b46074ba7385437571949783b7327532713254b174514051b46074ba7385715397627652b732753265b154b1749191b061b0b690b460b310738598b392b397837153976276527532713285b165b1b351b251b05161b0) = box21995_3_gram47_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xb17571b4b7a4b45374534372753274b142b1b7815471b4517451435154314231b46074ba7385437571949783b7327532713254b174514051b46074ba7385715397627652b732753265b154b1749191b061b0b690b460b310738598b392b397837153976276527532713285b165b1b351b251b05161b0 box21995_3_gram47_run0_eq (box21995_3_gram47_run32_eq)

def box21995_3_gram47 : Tree 12 := .close 59 0xb17571b4b7a4b45374534372753274b142b1b7815471b4517451435154314231b46074ba7385437571949783b7327532713254b174514051b46074ba7385715397627652b732753265b154b1749191b061b0b690b460b310738598b392b397837153976276527532713285b165b1b351b251b05161b0
private theorem box21995_3_gram47_checked : box21995_3_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram47_run (by decide +kernel)

def box21995_3_gram45 : Tree 12 := .split 16 0x7385753286b97385753292b0b690b4903210738598b3b351b251b05121505310 1 11 (93380943310542) box21995_3_gram46 box21995_3_gram47
private theorem box21995_3_gram45_checked : box21995_3_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram45_run box21995_3_gram45_left_eq box21995_3_gram45_right_eq box21995_3_gram46_checked box21995_3_gram47_checked

private def box21995_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram44_right.bind (run row21995Orientation.signs 8 0x82532153b720b251b051325021505310))).map Grid.toRows)
private def box21995_3_gram48_run0 : Option (Grid 12) := box21995_3_gram48_run0Rows.map Grid.ofRows
private theorem box21995_3_gram48_run0_eq : (box21995_3_gram44_right.bind (run row21995Orientation.signs 8 0x82532153b720b251b051325021505310)) = box21995_3_gram48_run0 := by decide +kernel

private theorem box21995_3_gram48_run : box21995_3_gram44_right.bind (run row21995Orientation.signs 8 0x82532153b720b251b051325021505310) = box21995_3_gram48_run0 :=
  box21995_3_gram48_run0_eq

private def box21995_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram48_run0 0 0 1 11 (93380943310542) false).map Grid.toRows)
private def box21995_3_gram48_left : Option (Grid 12) := box21995_3_gram48_leftRows.map Grid.ofRows
private theorem box21995_3_gram48_left_eq : splitChild? row21995Orientation.signs box21995_3_gram48_run0 0 0 1 11 (93380943310542) false = box21995_3_gram48_left := by decide +kernel

private def box21995_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram48_run0 0 0 1 11 (93380943310542) true).map Grid.toRows)
private def box21995_3_gram48_right : Option (Grid 12) := box21995_3_gram48_rightRows.map Grid.ofRows
private theorem box21995_3_gram48_right_eq : splitChild? row21995Orientation.signs box21995_3_gram48_run0 0 0 1 11 (93380943310542) true = box21995_3_gram48_right := by decide +kernel

private def box21995_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram48_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a3b5a194a1647132b78191b061b0b690a69094607385a0b390837153a8b275327132a2b1a3b8738598b382538053a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_3_gram49_run0 : Option (Grid 12) := box21995_3_gram49_run0Rows.map Grid.ofRows
private theorem box21995_3_gram49_run0_eq : (box21995_3_gram48_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a3b5a194a1647132b78191b061b0b690a69094607385a0b390837153a8b275327132a2b1a3b8738598b382538053a8b2a0b285b1b351b251b051)) = box21995_3_gram49_run0 := by decide +kernel

private def box21995_3_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram49_run0.bind (run row21995Orientation.signs 1 0xa271))).map Grid.toRows)
private def box21995_3_gram49_run32 : Option (Grid 12) := box21995_3_gram49_run32Rows.map Grid.ofRows
private theorem box21995_3_gram49_run32_eq : (box21995_3_gram49_run0.bind (run row21995Orientation.signs 1 0xa271)) = box21995_3_gram49_run32 := by decide +kernel

private theorem box21995_3_gram49_run : box21995_3_gram48_left.bind (run row21995Orientation.signs 33 0xa271a23171baa3b8a3b5a194a1647132b78191b061b0b690a69094607385a0b390837153a8b275327132a2b1a3b8738598b382538053a8b2a0b285b1b351b251b051) = box21995_3_gram49_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa271a23171baa3b8a3b5a194a1647132b78191b061b0b690a69094607385a0b390837153a8b275327132a2b1a3b8738598b382538053a8b2a0b285b1b351b251b051 box21995_3_gram49_run0_eq (box21995_3_gram49_run32_eq)

def box21995_3_gram49 : Tree 12 := .close 33 0xa271a23171baa3b8a3b5a194a1647132b78191b061b0b690a69094607385a0b390837153a8b275327132a2b1a3b8738598b382538053a8b2a0b285b1b351b251b051
private theorem box21995_3_gram49_checked : box21995_3_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram49_run (by decide +kernel)

private def box21995_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram48_right.bind (run row21995Orientation.signs 27 0xa871a82171baa194a164b78191b061b0b690a6909460a0b3908371537132a3b8738598b38053a8b2a0b2753285b1a2b1b351b251b051))).map Grid.toRows)
private def box21995_3_gram50_run0 : Option (Grid 12) := box21995_3_gram50_run0Rows.map Grid.ofRows
private theorem box21995_3_gram50_run0_eq : (box21995_3_gram48_right.bind (run row21995Orientation.signs 27 0xa871a82171baa194a164b78191b061b0b690a6909460a0b3908371537132a3b8738598b38053a8b2a0b2753285b1a2b1b351b251b051)) = box21995_3_gram50_run0 := by decide +kernel

private theorem box21995_3_gram50_run : box21995_3_gram48_right.bind (run row21995Orientation.signs 27 0xa871a82171baa194a164b78191b061b0b690a6909460a0b3908371537132a3b8738598b38053a8b2a0b2753285b1a2b1b351b251b051) = box21995_3_gram50_run0 :=
  box21995_3_gram50_run0_eq

def box21995_3_gram50 : Tree 12 := .close 27 0xa871a82171baa194a164b78191b061b0b690a6909460a0b3908371537132a3b8738598b38053a8b2a0b2753285b1a2b1b351b251b051
private theorem box21995_3_gram50_checked : box21995_3_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram50_run (by decide +kernel)

def box21995_3_gram48 : Tree 12 := .split 8 0x82532153b720b251b051325021505310 1 11 (93380943310542) box21995_3_gram49 box21995_3_gram50
private theorem box21995_3_gram48_checked : box21995_3_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram48_run box21995_3_gram48_left_eq box21995_3_gram48_right_eq box21995_3_gram49_checked box21995_3_gram50_checked

def box21995_3_gram44 : Tree 12 := .split 0 0x0 0 5 (194484467393635) box21995_3_gram45 box21995_3_gram48
private theorem box21995_3_gram44_checked : box21995_3_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram44_run box21995_3_gram44_left_eq box21995_3_gram44_right_eq box21995_3_gram45_checked box21995_3_gram48_checked

private theorem box21995_3_gram51_run : box21995_3_gram43_right.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram43_right :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram43_right

private def box21995_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram43_right 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box21995_3_gram51_left : Option (Grid 12) := box21995_3_gram51_leftRows.map Grid.ofRows
private theorem box21995_3_gram51_left_eq : splitChild? row21995Orientation.signs box21995_3_gram43_right 0 0 0 5 (194484467393635) false = box21995_3_gram51_left := by decide +kernel

private def box21995_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram43_right 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box21995_3_gram51_right : Option (Grid 12) := box21995_3_gram51_rightRows.map Grid.ofRows
private theorem box21995_3_gram51_right_eq : splitChild? row21995Orientation.signs box21995_3_gram43_right 0 0 0 5 (194484467393635) true = box21995_3_gram51_right := by decide +kernel

private def box21995_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram51_left.bind (run row21995Orientation.signs 32 0xb471b46074ba71baa1b4b7a4713274b1b45154314031b4604375b7a47453b4515431403174ba73854375b7327532435154317385437575327132543174ba73854375b732753274ba7385b732753254b1b46073857532b690321073857532b351b251b051325021505310))).map Grid.toRows)
private def box21995_3_gram52_run0 : Option (Grid 12) := box21995_3_gram52_run0Rows.map Grid.ofRows
private theorem box21995_3_gram52_run0_eq : (box21995_3_gram51_left.bind (run row21995Orientation.signs 32 0xb471b46074ba71baa1b4b7a4713274b1b45154314031b4604375b7a47453b4515431403174ba73854375b7327532435154317385437575327132543174ba73854375b732753274ba7385b732753254b1b46073857532b690321073857532b351b251b051325021505310)) = box21995_3_gram52_run0 := by decide +kernel

private def box21995_3_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram52_run0.bind (run row21995Orientation.signs 21 0xb471b46074ba71baa1b4b7a4713274b1b45154314031b4604375b7a47453b4515431403174ba73854375))).map Grid.toRows)
private def box21995_3_gram52_run32 : Option (Grid 12) := box21995_3_gram52_run32Rows.map Grid.ofRows
private theorem box21995_3_gram52_run32_eq : (box21995_3_gram52_run0.bind (run row21995Orientation.signs 21 0xb471b46074ba71baa1b4b7a4713274b1b45154314031b4604375b7a47453b4515431403174ba73854375)) = box21995_3_gram52_run32 := by decide +kernel

private theorem box21995_3_gram52_run : box21995_3_gram51_left.bind (run row21995Orientation.signs 53 0xb471b46074ba71baa1b4b7a4713274b1b45154314031b4604375b7a47453b4515431403174ba73854375b7327532435154317385437575327132543174ba73854375b732753274ba7385b732753254b1b46073857532b690321073857532b351b251b051325021505310) = box21995_3_gram52_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xb471b46074ba71baa1b4b7a4713274b1b45154314031b4604375b7a47453b4515431403174ba73854375b7327532435154317385437575327132543174ba73854375b732753274ba7385b732753254b1b46073857532b690321073857532b351b251b051325021505310 box21995_3_gram52_run0_eq (box21995_3_gram52_run32_eq)

def box21995_3_gram52 : Tree 12 := .close 53 0xb471b46074ba71baa1b4b7a4713274b1b45154314031b4604375b7a47453b4515431403174ba73854375b7327532435154317385437575327132543174ba73854375b732753274ba7385b732753254b1b46073857532b690321073857532b351b251b051325021505310
private theorem box21995_3_gram52_checked : box21995_3_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram51_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram52_run (by decide +kernel)

private def box21995_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram51_right.bind (run row21995Orientation.signs 24 0x3210738521537532b4603210738521537532b69032107385908321537532738598b380537532b351b051325021505310))).map Grid.toRows)
private def box21995_3_gram53_run0 : Option (Grid 12) := box21995_3_gram53_run0Rows.map Grid.ofRows
private theorem box21995_3_gram53_run0_eq : (box21995_3_gram51_right.bind (run row21995Orientation.signs 24 0x3210738521537532b4603210738521537532b69032107385908321537532738598b380537532b351b051325021505310)) = box21995_3_gram53_run0 := by decide +kernel

private theorem box21995_3_gram53_run : box21995_3_gram51_right.bind (run row21995Orientation.signs 24 0x3210738521537532b4603210738521537532b69032107385908321537532738598b380537532b351b051325021505310) = box21995_3_gram53_run0 :=
  box21995_3_gram53_run0_eq

private def box21995_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram53_run0 0 0 1 11 (105158278411142) false).map Grid.toRows)
private def box21995_3_gram53_left : Option (Grid 12) := box21995_3_gram53_leftRows.map Grid.ofRows
private theorem box21995_3_gram53_left_eq : splitChild? row21995Orientation.signs box21995_3_gram53_run0 0 0 1 11 (105158278411142) false = box21995_3_gram53_left := by decide +kernel

private def box21995_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram53_run0 0 0 1 11 (105158278411142) true).map Grid.toRows)
private def box21995_3_gram53_right : Option (Grid 12) := box21995_3_gram53_rightRows.map Grid.ofRows
private theorem box21995_3_gram53_right_eq : splitChild? row21995Orientation.signs box21995_3_gram53_run0 0 0 1 11 (105158278411142) true = box21995_3_gram53_right := by decide +kernel

private def box21995_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram53_left.bind (run row21995Orientation.signs 32 0x5374753274b154714351543174ba738543757194b7327532713274b154b1b460946074ba7385753271324091b78191b0b690b46094609783908374537153b732435143b0b690b720738598b3b253753285b154b1b351b251b051))).map Grid.toRows)
private def box21995_3_gram54_run0 : Option (Grid 12) := box21995_3_gram54_run0Rows.map Grid.ofRows
private theorem box21995_3_gram54_run0_eq : (box21995_3_gram53_left.bind (run row21995Orientation.signs 32 0x5374753274b154714351543174ba738543757194b7327532713274b154b1b460946074ba7385753271324091b78191b0b690b46094609783908374537153b732435143b0b690b720738598b3b253753285b154b1b351b251b051)) = box21995_3_gram54_run0 := by decide +kernel

private def box21995_3_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram54_run0.bind (run row21995Orientation.signs 13 0x5374753274b154714351543174ba738543757194b73275327132))).map Grid.toRows)
private def box21995_3_gram54_run32 : Option (Grid 12) := box21995_3_gram54_run32Rows.map Grid.ofRows
private theorem box21995_3_gram54_run32_eq : (box21995_3_gram54_run0.bind (run row21995Orientation.signs 13 0x5374753274b154714351543174ba738543757194b73275327132)) = box21995_3_gram54_run32 := by decide +kernel

private theorem box21995_3_gram54_run : box21995_3_gram53_left.bind (run row21995Orientation.signs 45 0x5374753274b154714351543174ba738543757194b7327532713274b154b1b460946074ba7385753271324091b78191b0b690b46094609783908374537153b732435143b0b690b720738598b3b253753285b154b1b351b251b051) = box21995_3_gram54_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x5374753274b154714351543174ba738543757194b7327532713274b154b1b460946074ba7385753271324091b78191b0b690b46094609783908374537153b732435143b0b690b720738598b3b253753285b154b1b351b251b051 box21995_3_gram54_run0_eq (box21995_3_gram54_run32_eq)

def box21995_3_gram54 : Tree 12 := .close 45 0x5374753274b154714351543174ba738543757194b7327532713274b154b1b460946074ba7385753271324091b78191b0b690b46094609783908374537153b732435143b0b690b720738598b3b253753285b154b1b351b251b051
private theorem box21995_3_gram54_checked : box21995_3_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram53_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram54_run (by decide +kernel)

private def box21995_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram53_right.bind (run row21995Orientation.signs 32 0x74b1b781b481b4718471b45174515431b46074ba84754375b7a4719497837453b7327532713254b143515431403191b0b690b460946074ba97b884a773854375849390837453b732753254b1435143b0b690b46074ba738598b3b753b253753285b154b1b351b251b051))).map Grid.toRows)
private def box21995_3_gram55_run0 : Option (Grid 12) := box21995_3_gram55_run0Rows.map Grid.ofRows
private theorem box21995_3_gram55_run0_eq : (box21995_3_gram53_right.bind (run row21995Orientation.signs 32 0x74b1b781b481b4718471b45174515431b46074ba84754375b7a4719497837453b7327532713254b143515431403191b0b690b460946074ba97b884a773854375849390837453b732753254b1435143b0b690b46074ba738598b3b753b253753285b154b1b351b251b051)) = box21995_3_gram55_run0 := by decide +kernel

private def box21995_3_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram55_run0.bind (run row21995Orientation.signs 21 0x74b1b781b481b4718471b45174515431b46074ba84754375b7a4719497837453b7327532713254b14351))).map Grid.toRows)
private def box21995_3_gram55_run32 : Option (Grid 12) := box21995_3_gram55_run32Rows.map Grid.ofRows
private theorem box21995_3_gram55_run32_eq : (box21995_3_gram55_run0.bind (run row21995Orientation.signs 21 0x74b1b781b481b4718471b45174515431b46074ba84754375b7a4719497837453b7327532713254b14351)) = box21995_3_gram55_run32 := by decide +kernel

private theorem box21995_3_gram55_run : box21995_3_gram53_right.bind (run row21995Orientation.signs 53 0x74b1b781b481b4718471b45174515431b46074ba84754375b7a4719497837453b7327532713254b143515431403191b0b690b460946074ba97b884a773854375849390837453b732753254b1435143b0b690b46074ba738598b3b753b253753285b154b1b351b251b051) = box21995_3_gram55_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x74b1b781b481b4718471b45174515431b46074ba84754375b7a4719497837453b7327532713254b143515431403191b0b690b460946074ba97b884a773854375849390837453b732753254b1435143b0b690b46074ba738598b3b753b253753285b154b1b351b251b051 box21995_3_gram55_run0_eq (box21995_3_gram55_run32_eq)

def box21995_3_gram55 : Tree 12 := .close 53 0x74b1b781b481b4718471b45174515431b46074ba84754375b7a4719497837453b7327532713254b143515431403191b0b690b460946074ba97b884a773854375849390837453b732753254b1435143b0b690b46074ba738598b3b753b253753285b154b1b351b251b051
private theorem box21995_3_gram55_checked : box21995_3_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram53_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram55_run (by decide +kernel)

def box21995_3_gram53 : Tree 12 := .split 24 0x3210738521537532b4603210738521537532b69032107385908321537532738598b380537532b351b051325021505310 1 11 (105158278411142) box21995_3_gram54 box21995_3_gram55
private theorem box21995_3_gram53_checked : box21995_3_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram51_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram53_run box21995_3_gram53_left_eq box21995_3_gram53_right_eq box21995_3_gram54_checked box21995_3_gram55_checked

def box21995_3_gram51 : Tree 12 := .split 0 0x0 0 5 (194484467393635) box21995_3_gram52 box21995_3_gram53
private theorem box21995_3_gram51_checked : box21995_3_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram43_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram51_run box21995_3_gram51_left_eq box21995_3_gram51_right_eq box21995_3_gram52_checked box21995_3_gram53_checked

def box21995_3_gram43 : Tree 12 := .split 0 0x0 1 11 (99269610860842) box21995_3_gram44 box21995_3_gram51
private theorem box21995_3_gram43_checked : box21995_3_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram43_run box21995_3_gram43_left_eq box21995_3_gram43_right_eq box21995_3_gram44_checked box21995_3_gram51_checked

def box21995_3_gram35 : Tree 12 := .split 0 0x0 0 5 (183703308021025) box21995_3_gram36 box21995_3_gram43
theorem box21995_3_gram35_checked : box21995_3_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram35_run box21995_3_gram35_left_eq box21995_3_gram35_right_eq box21995_3_gram36_checked box21995_3_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
