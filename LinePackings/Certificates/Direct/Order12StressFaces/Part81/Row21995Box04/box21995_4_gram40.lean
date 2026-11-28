module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

/-! # Gram checks for row 21995 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram39_left.bind (run row21995Orientation.signs 4 0x2130321021505310))).map Grid.toRows)
private def box21995_4_gram40_run0 : Option (Grid 12) := box21995_4_gram40_run0Rows.map Grid.ofRows
private theorem box21995_4_gram40_run0_eq : (box21995_4_gram39_left.bind (run row21995Orientation.signs 4 0x2130321021505310)) = box21995_4_gram40_run0 := by decide +kernel

private theorem box21995_4_gram40_run : box21995_4_gram39_left.bind (run row21995Orientation.signs 4 0x2130321021505310) = box21995_4_gram40_run0 :=
  box21995_4_gram40_run0_eq

private def box21995_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram40_run0 0 0 1 11 (100036868628963) false).map Grid.toRows)
private def box21995_4_gram40_left : Option (Grid 12) := box21995_4_gram40_leftRows.map Grid.ofRows
private theorem box21995_4_gram40_left_eq : splitChild? row21995Orientation.signs box21995_4_gram40_run0 0 0 1 11 (100036868628963) false = box21995_4_gram40_left := by decide +kernel

private def box21995_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram40_run0 0 0 1 11 (100036868628963) true).map Grid.toRows)
private def box21995_4_gram40_right : Option (Grid 12) := box21995_4_gram40_rightRows.map Grid.ofRows
private theorem box21995_4_gram40_right_eq : splitChild? row21995Orientation.signs box21995_4_gram40_run0 0 0 1 11 (100036868628963) true = box21995_4_gram40_right := by decide +kernel

private def box21995_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram40_left.bind (run row21995Orientation.signs 15 0x738575327385753273857532b4607385753291b0b6907385b05121303210))).map Grid.toRows)
private def box21995_4_gram41_run0 : Option (Grid 12) := box21995_4_gram41_run0Rows.map Grid.ofRows
private theorem box21995_4_gram41_run0_eq : (box21995_4_gram40_left.bind (run row21995Orientation.signs 15 0x738575327385753273857532b4607385753291b0b6907385b05121303210)) = box21995_4_gram41_run0 := by decide +kernel

private theorem box21995_4_gram41_run : box21995_4_gram40_left.bind (run row21995Orientation.signs 15 0x738575327385753273857532b4607385753291b0b6907385b05121303210) = box21995_4_gram41_run0 :=
  box21995_4_gram41_run0_eq

private def box21995_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram41_run0 0 0 0 5 (173314947513215) false).map Grid.toRows)
private def box21995_4_gram41_left : Option (Grid 12) := box21995_4_gram41_leftRows.map Grid.ofRows
private theorem box21995_4_gram41_left_eq : splitChild? row21995Orientation.signs box21995_4_gram41_run0 0 0 0 5 (173314947513215) false = box21995_4_gram41_left := by decide +kernel

private def box21995_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram41_run0 0 0 0 5 (173314947513215) true).map Grid.toRows)
private def box21995_4_gram41_right : Option (Grid 12) := box21995_4_gram41_rightRows.map Grid.ofRows
private theorem box21995_4_gram41_right_eq : splitChild? row21995Orientation.signs box21995_4_gram41_run0 0 0 0 5 (173314947513215) true = box21995_4_gram41_right := by decide +kernel

private def box21995_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram41_left.bind (run row21995Orientation.signs 32 0xb475b7a4b4537453753254b1547143717451b741b460321074ba71ba73854375a16461b2b7627652b7327532713285b165b154b1b251b321a6b061b0b690b490b4602130321074baa0877385815380537053a8b2a0b2b732753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_4_gram42_run0 : Option (Grid 12) := box21995_4_gram42_run0Rows.map Grid.ofRows
private theorem box21995_4_gram42_run0_eq : (box21995_4_gram41_left.bind (run row21995Orientation.signs 32 0xb475b7a4b4537453753254b1547143717451b741b460321074ba71ba73854375a16461b2b7627652b7327532713285b165b154b1b251b321a6b061b0b690b490b4602130321074baa0877385815380537053a8b2a0b2b732753282b1b351b251b051325021505310)) = box21995_4_gram42_run0 := by decide +kernel

private def box21995_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram42_run0.bind (run row21995Orientation.signs 20 0xb475b7a4b4537453753254b1547143717451b741b460321074ba71ba73854375a16461b2b7627652))).map Grid.toRows)
private def box21995_4_gram42_run32 : Option (Grid 12) := box21995_4_gram42_run32Rows.map Grid.ofRows
private theorem box21995_4_gram42_run32_eq : (box21995_4_gram42_run0.bind (run row21995Orientation.signs 20 0xb475b7a4b4537453753254b1547143717451b741b460321074ba71ba73854375a16461b2b7627652)) = box21995_4_gram42_run32 := by decide +kernel

private theorem box21995_4_gram42_run : box21995_4_gram41_left.bind (run row21995Orientation.signs 52 0xb475b7a4b4537453753254b1547143717451b741b460321074ba71ba73854375a16461b2b7627652b7327532713285b165b154b1b251b321a6b061b0b690b490b4602130321074baa0877385815380537053a8b2a0b2b732753282b1b351b251b051325021505310) = box21995_4_gram42_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xb475b7a4b4537453753254b1547143717451b741b460321074ba71ba73854375a16461b2b7627652b7327532713285b165b154b1b251b321a6b061b0b690b490b4602130321074baa0877385815380537053a8b2a0b2b732753282b1b351b251b051325021505310 box21995_4_gram42_run0_eq (box21995_4_gram42_run32_eq)

def box21995_4_gram42 : Tree 12 := .close 52 0xb475b7a4b4537453753254b1547143717451b741b460321074ba71ba73854375a16461b2b7627652b7327532713285b165b154b1b251b321a6b061b0b690b490b4602130321074baa0877385815380537053a8b2a0b2b732753282b1b351b251b051325021505310
private theorem box21995_4_gram42_checked : box21995_4_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram42_run (by decide +kernel)

private def box21995_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram41_right.bind (run row21995Orientation.signs 32 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b460946074ba97b87385847543757053b732753271327032b78154814051543174ba73858475437571949762b7327532548176b074ba97b873858475b732753274b17491b781921084ba74ba7385978371537053a8b2b76297627652b7327532713265b154b191b061b0b46092103210738598b382537532b351b251b051325021505310))).map Grid.toRows)
private def box21995_4_gram43_run0 : Option (Grid 12) := box21995_4_gram43_run0Rows.map Grid.ofRows
private theorem box21995_4_gram43_run0_eq : (box21995_4_gram41_right.bind (run row21995Orientation.signs 32 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b460946074ba97b87385847543757053b732753271327032b78154814051543174ba73858475437571949762b7327532548176b074ba97b873858475b732753274b17491b781921084ba74ba7385978371537053a8b2b76297627652b7327532713265b154b191b061b0b46092103210738598b382537532b351b251b051325021505310)) = box21995_4_gram43_run0 := by decide +kernel

private def box21995_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram43_run0.bind (run row21995Orientation.signs 32 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b460946074ba97b87385847543757053b732753271327032b78154814051543174ba73858475437571949762b7327532548176b074ba97b873858475b732753274b17491))).map Grid.toRows)
private def box21995_4_gram43_run32 : Option (Grid 12) := box21995_4_gram43_run32Rows.map Grid.ofRows
private theorem box21995_4_gram43_run32_eq : (box21995_4_gram43_run0.bind (run row21995Orientation.signs 32 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b460946074ba97b87385847543757053b732753271327032b78154814051543174ba73858475437571949762b7327532548176b074ba97b873858475b732753274b17491)) = box21995_4_gram43_run32 := by decide +kernel

private def box21995_4_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram43_run32.bind (run row21995Orientation.signs 32 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b4609460))).map Grid.toRows)
private def box21995_4_gram43_run64 : Option (Grid 12) := box21995_4_gram43_run64Rows.map Grid.ofRows
private theorem box21995_4_gram43_run64_eq : (box21995_4_gram43_run32.bind (run row21995Orientation.signs 32 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b4609460)) = box21995_4_gram43_run64 := by decide +kernel

private def box21995_4_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram43_run64.bind (run row21995Orientation.signs 21 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba))).map Grid.toRows)
private def box21995_4_gram43_run96 : Option (Grid 12) := box21995_4_gram43_run96Rows.map Grid.ofRows
private theorem box21995_4_gram43_run96_eq : (box21995_4_gram43_run64.bind (run row21995Orientation.signs 21 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba)) = box21995_4_gram43_run96 := by decide +kernel

private theorem box21995_4_gram43_run : box21995_4_gram41_right.bind (run row21995Orientation.signs 117 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b460946074ba97b87385847543757053b732753271327032b78154814051543174ba73858475437571949762b7327532548176b074ba97b873858475b732753274b17491b781921084ba74ba7385978371537053a8b2b76297627652b7327532713265b154b191b061b0b46092103210738598b382537532b351b251b051325021505310) = box21995_4_gram43_run96 :=
  run_from_eq row21995Orientation.signs 32 85 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b460946074ba97b87385847543757053b732753271327032b78154814051543174ba73858475437571949762b7327532548176b074ba97b873858475b732753274b17491b781921084ba74ba7385978371537053a8b2b76297627652b7327532713265b154b191b061b0b46092103210738598b382537532b351b251b051325021505310 box21995_4_gram43_run0_eq (run_from_eq row21995Orientation.signs 32 53 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b460946074ba97b87385847543757053b732753271327032b78154814051543174ba73858475437571949762b7327532548176b074ba97b873858475b732753274b17491 box21995_4_gram43_run32_eq (run_from_eq row21995Orientation.signs 32 21 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b4609460 box21995_4_gram43_run64_eq (box21995_4_gram43_run96_eq)))

def box21995_4_gram43 : Tree 12 := .close 117 0xb741b46074ba71baa1b8a8b7b4a7a1b5a1b4b7a4a574b75474b154b1b7815471b45154314031b46074ba437571b4b7327532713274b154b1b7815481b451435140515431b46074ba73858475437571949762b7327532713274b154b15481b4514051543176b0b460946074ba97b87385847543757053b732753271327032b78154814051543174ba73858475437571949762b7327532548176b074ba97b873858475b732753274b17491b781921084ba74ba7385978371537053a8b2b76297627652b7327532713265b154b191b061b0b46092103210738598b382537532b351b251b051325021505310
private theorem box21995_4_gram43_checked : box21995_4_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram43_run (by decide +kernel)

def box21995_4_gram41 : Tree 12 := .split 15 0x738575327385753273857532b4607385753291b0b6907385b05121303210 0 5 (173314947513215) box21995_4_gram42 box21995_4_gram43
private theorem box21995_4_gram41_checked : box21995_4_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram41_run box21995_4_gram41_left_eq box21995_4_gram41_right_eq box21995_4_gram42_checked box21995_4_gram43_checked

private def box21995_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram40_right.bind (run row21995Orientation.signs 14 0x73857053753254b1b460738597837532b6907385753298b1b0513210))).map Grid.toRows)
private def box21995_4_gram44_run0 : Option (Grid 12) := box21995_4_gram44_run0Rows.map Grid.ofRows
private theorem box21995_4_gram44_run0_eq : (box21995_4_gram40_right.bind (run row21995Orientation.signs 14 0x73857053753254b1b460738597837532b6907385753298b1b0513210)) = box21995_4_gram44_run0 := by decide +kernel

private theorem box21995_4_gram44_run : box21995_4_gram40_right.bind (run row21995Orientation.signs 14 0x73857053753254b1b460738597837532b6907385753298b1b0513210) = box21995_4_gram44_run0 :=
  box21995_4_gram44_run0_eq

private def box21995_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram44_run0 0 0 0 5 (173314947513215) false).map Grid.toRows)
private def box21995_4_gram44_left : Option (Grid 12) := box21995_4_gram44_leftRows.map Grid.ofRows
private theorem box21995_4_gram44_left_eq : splitChild? row21995Orientation.signs box21995_4_gram44_run0 0 0 0 5 (173314947513215) false = box21995_4_gram44_left := by decide +kernel

private def box21995_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram44_run0 0 0 0 5 (173314947513215) true).map Grid.toRows)
private def box21995_4_gram44_right : Option (Grid 12) := box21995_4_gram44_rightRows.map Grid.ofRows
private theorem box21995_4_gram44_right_eq : splitChild? row21995Orientation.signs box21995_4_gram44_run0 0 0 0 5 (173314947513215) true = box21995_4_gram44_right := by decide +kernel

private def box21995_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram44_left.bind (run row21995Orientation.signs 32 0x974174ba97b8b7a4719498b374537532713297b197815471b74191b0b46021307120321074ba738581537153b7327532b3514351b251b0517450325021505310))).map Grid.toRows)
private def box21995_4_gram45_run0 : Option (Grid 12) := box21995_4_gram45_run0Rows.map Grid.ofRows
private theorem box21995_4_gram45_run0_eq : (box21995_4_gram44_left.bind (run row21995Orientation.signs 32 0x974174ba97b8b7a4719498b374537532713297b197815471b74191b0b46021307120321074ba738581537153b7327532b3514351b251b0517450325021505310)) = box21995_4_gram45_run0 := by decide +kernel

private theorem box21995_4_gram45_run : box21995_4_gram44_left.bind (run row21995Orientation.signs 32 0x974174ba97b8b7a4719498b374537532713297b197815471b74191b0b46021307120321074ba738581537153b7327532b3514351b251b0517450325021505310) = box21995_4_gram45_run0 :=
  box21995_4_gram45_run0_eq

def box21995_4_gram45 : Tree 12 := .close 32 0x974174ba97b8b7a4719498b374537532713297b197815471b74191b0b46021307120321074ba738581537153b7327532b3514351b251b0517450325021505310
private theorem box21995_4_gram45_checked : box21995_4_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram45_run (by decide +kernel)

private def box21995_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram44_right.bind (run row21995Orientation.signs 31 0x754174ba71947132b74174ba73857153b7327532713254b17491978197b091b0b4603210738598b371537053b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_4_gram46_run0 : Option (Grid 12) := box21995_4_gram46_run0Rows.map Grid.ofRows
private theorem box21995_4_gram46_run0_eq : (box21995_4_gram44_right.bind (run row21995Orientation.signs 31 0x754174ba71947132b74174ba73857153b7327532713254b17491978197b091b0b4603210738598b371537053b73275327132b351b251b051325021505310)) = box21995_4_gram46_run0 := by decide +kernel

private theorem box21995_4_gram46_run : box21995_4_gram44_right.bind (run row21995Orientation.signs 31 0x754174ba71947132b74174ba73857153b7327532713254b17491978197b091b0b4603210738598b371537053b73275327132b351b251b051325021505310) = box21995_4_gram46_run0 :=
  box21995_4_gram46_run0_eq

def box21995_4_gram46 : Tree 12 := .close 31 0x754174ba71947132b74174ba73857153b7327532713254b17491978197b091b0b4603210738598b371537053b73275327132b351b251b051325021505310
private theorem box21995_4_gram46_checked : box21995_4_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram46_run (by decide +kernel)

def box21995_4_gram44 : Tree 12 := .split 14 0x73857053753254b1b460738597837532b6907385753298b1b0513210 0 5 (173314947513215) box21995_4_gram45 box21995_4_gram46
private theorem box21995_4_gram44_checked : box21995_4_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram44_run box21995_4_gram44_left_eq box21995_4_gram44_right_eq box21995_4_gram45_checked box21995_4_gram46_checked

def box21995_4_gram40 : Tree 12 := .split 4 0x2130321021505310 1 11 (100036868628963) box21995_4_gram41 box21995_4_gram44
theorem box21995_4_gram40_checked : box21995_4_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram40_run box21995_4_gram40_left_eq box21995_4_gram40_right_eq box21995_4_gram41_checked box21995_4_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
