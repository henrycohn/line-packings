module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1064_right.bind (run row27686Orientation.signs 2 0xa0515073))).map Grid.toRows)
private def box27686_17_gram1076_run0 : Option (Grid 12) := box27686_17_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1076_run0_eq : (box27686_17_gram1064_right.bind (run row27686Orientation.signs 2 0xa0515073)) = box27686_17_gram1076_run0 := by decide +kernel

private theorem box27686_17_gram1076_run : box27686_17_gram1064_right.bind (run row27686Orientation.signs 2 0xa0515073) = box27686_17_gram1076_run0 :=
  box27686_17_gram1076_run0_eq

private def box27686_17_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1076_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1076_left : Option (Grid 12) := box27686_17_gram1076_leftRows.map Grid.ofRows
private theorem box27686_17_gram1076_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1076_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1076_left := by decide +kernel

private def box27686_17_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1076_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1076_right : Option (Grid 12) := box27686_17_gram1076_rightRows.map Grid.ofRows
private theorem box27686_17_gram1076_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1076_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1076_right := by decide +kernel

private def box27686_17_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1076_left.bind (run row27686Orientation.signs 3 0x87a3a3414371))).map Grid.toRows)
private def box27686_17_gram1077_run0 : Option (Grid 12) := box27686_17_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1077_run0_eq : (box27686_17_gram1076_left.bind (run row27686Orientation.signs 3 0x87a3a3414371)) = box27686_17_gram1077_run0 := by decide +kernel

private theorem box27686_17_gram1077_run : box27686_17_gram1076_left.bind (run row27686Orientation.signs 3 0x87a3a3414371) = box27686_17_gram1077_run0 :=
  box27686_17_gram1077_run0_eq

private def box27686_17_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1077_run0 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1077_left : Option (Grid 12) := box27686_17_gram1077_leftRows.map Grid.ofRows
private theorem box27686_17_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1077_run0 0 0 1 7 (-80379861973071) false = box27686_17_gram1077_left := by decide +kernel

private def box27686_17_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1077_run0 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1077_right : Option (Grid 12) := box27686_17_gram1077_rightRows.map Grid.ofRows
private theorem box27686_17_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1077_run0 0 0 1 7 (-80379861973071) true = box27686_17_gram1077_right := by decide +kernel

private def box27686_17_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1077_left.bind (run row27686Orientation.signs 23 0x984084a78793807398408493a9409840974084a787a39273a073a341403132708073507375a1a471437197317031))).map Grid.toRows)
private def box27686_17_gram1078_run0 : Option (Grid 12) := box27686_17_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1078_run0_eq : (box27686_17_gram1077_left.bind (run row27686Orientation.signs 23 0x984084a78793807398408493a9409840974084a787a39273a073a341403132708073507375a1a471437197317031)) = box27686_17_gram1078_run0 := by decide +kernel

private theorem box27686_17_gram1078_run : box27686_17_gram1077_left.bind (run row27686Orientation.signs 23 0x984084a78793807398408493a9409840974084a787a39273a073a341403132708073507375a1a471437197317031) = box27686_17_gram1078_run0 :=
  box27686_17_gram1078_run0_eq

private def box27686_17_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1078_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1078_left : Option (Grid 12) := box27686_17_gram1078_leftRows.map Grid.ofRows
private theorem box27686_17_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1078_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1078_left := by decide +kernel

private def box27686_17_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1078_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1078_right : Option (Grid 12) := box27686_17_gram1078_rightRows.map Grid.ofRows
private theorem box27686_17_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1078_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1078_right := by decide +kernel

private def box27686_17_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1078_left.bind (run row27686Orientation.signs 32 0x52b3b573b2735273b753b7925372b562b39852b6b26598a3b2a3ba83b573b79292a0a9409740b398b79498a390a397839873a0515031a94087a392a390a3a983a2735273a0735371a341a940984090a380a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1079_run0 : Option (Grid 12) := box27686_17_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1079_run0_eq : (box27686_17_gram1078_left.bind (run row27686Orientation.signs 32 0x52b3b573b2735273b753b7925372b562b39852b6b26598a3b2a3ba83b573b79292a0a9409740b398b79498a390a397839873a0515031a94087a392a390a3a983a2735273a0735371a341a940984090a380a3a983a07375a1a471a051a341)) = box27686_17_gram1079_run0 := by decide +kernel

private def box27686_17_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1079_run0.bind (run row27686Orientation.signs 15 0x52b3b573b2735273b753b7925372b562b39852b6b26598a3b2a3ba83b573))).map Grid.toRows)
private def box27686_17_gram1079_run32 : Option (Grid 12) := box27686_17_gram1079_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1079_run32_eq : (box27686_17_gram1079_run0.bind (run row27686Orientation.signs 15 0x52b3b573b2735273b753b7925372b562b39852b6b26598a3b2a3ba83b573)) = box27686_17_gram1079_run32 := by decide +kernel

private theorem box27686_17_gram1079_run : box27686_17_gram1078_left.bind (run row27686Orientation.signs 47 0x52b3b573b2735273b753b7925372b562b39852b6b26598a3b2a3ba83b573b79292a0a9409740b398b79498a390a397839873a0515031a94087a392a390a3a983a2735273a0735371a341a940984090a380a3a983a07375a1a471a051a341) = box27686_17_gram1079_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52b3b573b2735273b753b7925372b562b39852b6b26598a3b2a3ba83b573b79292a0a9409740b398b79498a390a397839873a0515031a94087a392a390a3a983a2735273a0735371a341a940984090a380a3a983a07375a1a471a051a341 box27686_17_gram1079_run0_eq (box27686_17_gram1079_run32_eq)

def box27686_17_gram1079 : Tree 12 := .close 47 0x52b3b573b2735273b753b7925372b562b39852b6b26598a3b2a3ba83b573b79292a0a9409740b398b79498a390a397839873a0515031a94087a392a390a3a983a2735273a0735371a341a940984090a380a3a983a07375a1a471a051a341
private theorem box27686_17_gram1079_checked : box27686_17_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1078_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1079_run (by decide +kernel)

private def box27686_17_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1078_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b961a5819398738273217380739671a651a621762132a09740914061a590a3a27376a2a621a94061a587a390a32173a653635232a0a2735273914363725371a341403132a0a94043a7a675a273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1080_run0 : Option (Grid 12) := box27686_17_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1080_run0_eq : (box27686_17_gram1078_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b961a5819398738273217380739671a651a621762132a09740914061a590a3a27376a2a621a94061a587a390a32173a653635232a0a2735273914363725371a341403132a0a94043a7a675a273a07375a182a1a471a051a341)) = box27686_17_gram1080_run0 := by decide +kernel

private def box27686_17_gram1080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1080_run0.bind (run row27686Orientation.signs 21 0x409884a798b68732967182618621762186b961a5819398738273217380739671a651a621762132a09740))).map Grid.toRows)
private def box27686_17_gram1080_run32 : Option (Grid 12) := box27686_17_gram1080_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1080_run32_eq : (box27686_17_gram1080_run0.bind (run row27686Orientation.signs 21 0x409884a798b68732967182618621762186b961a5819398738273217380739671a651a621762132a09740)) = box27686_17_gram1080_run32 := by decide +kernel

private theorem box27686_17_gram1080_run : box27686_17_gram1078_right.bind (run row27686Orientation.signs 53 0x409884a798b68732967182618621762186b961a5819398738273217380739671a651a621762132a09740914061a590a3a27376a2a621a94061a587a390a32173a653635232a0a2735273914363725371a341403132a0a94043a7a675a273a07375a182a1a471a051a341) = box27686_17_gram1080_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409884a798b68732967182618621762186b961a5819398738273217380739671a651a621762132a09740914061a590a3a27376a2a621a94061a587a390a32173a653635232a0a2735273914363725371a341403132a0a94043a7a675a273a07375a182a1a471a051a341 box27686_17_gram1080_run0_eq (box27686_17_gram1080_run32_eq)

def box27686_17_gram1080 : Tree 12 := .close 53 0x409884a798b68732967182618621762186b961a5819398738273217380739671a651a621762132a09740914061a590a3a27376a2a621a94061a587a390a32173a653635232a0a2735273914363725371a341403132a0a94043a7a675a273a07375a182a1a471a051a341
private theorem box27686_17_gram1080_checked : box27686_17_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1078_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1080_run (by decide +kernel)

def box27686_17_gram1078 : Tree 12 := .split 23 0x984084a78793807398408493a9409840974084a787a39273a073a341403132708073507375a1a471437197317031 1 10 (149506922515527) box27686_17_gram1079 box27686_17_gram1080
private theorem box27686_17_gram1078_checked : box27686_17_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1077_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1078_run box27686_17_gram1078_left_eq box27686_17_gram1078_right_eq box27686_17_gram1079_checked box27686_17_gram1080_checked

private def box27686_17_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1077_right.bind (run row27686Orientation.signs 9 0x2173507363725371327075a1a47143717031))).map Grid.toRows)
private def box27686_17_gram1081_run0 : Option (Grid 12) := box27686_17_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1081_run0_eq : (box27686_17_gram1077_right.bind (run row27686Orientation.signs 9 0x2173507363725371327075a1a47143717031)) = box27686_17_gram1081_run0 := by decide +kernel

private theorem box27686_17_gram1081_run : box27686_17_gram1077_right.bind (run row27686Orientation.signs 9 0x2173507363725371327075a1a47143717031) = box27686_17_gram1081_run0 :=
  box27686_17_gram1081_run0_eq

private def box27686_17_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1081_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1081_left : Option (Grid 12) := box27686_17_gram1081_leftRows.map Grid.ofRows
private theorem box27686_17_gram1081_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1081_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1081_left := by decide +kernel

private def box27686_17_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1081_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1081_right : Option (Grid 12) := box27686_17_gram1081_rightRows.map Grid.ofRows
private theorem box27686_17_gram1081_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1081_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1081_right := by decide +kernel

private def box27686_17_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1081_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5987396718261a6218621762186b961a59671a6217621974061a5819376a2a621914061a590a3a98398738273a621a9409840974061a597a387a390a38493a983a27380739143a051a34150314031a621a940984084a743a761a587a3a273a65363525371a341403143a75273a073807387a175a182a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1082_run0 : Option (Grid 12) := box27686_17_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1082_run0_eq : (box27686_17_gram1081_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5987396718261a6218621762186b961a59671a6217621974061a5819376a2a621914061a590a3a98398738273a621a9409840974061a597a387a390a38493a983a27380739143a051a34150314031a621a940984084a743a761a587a3a273a65363525371a341403143a75273a073807387a175a182a1a471a051a341)) = box27686_17_gram1082_run0 := by decide +kernel

private def box27686_17_gram1082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1082_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5987396718261a6218621762186b961a59671a6217621974061a5819376a2a621914061a590a3a98398738273a621a9409840974061a597a387a390a3))).map Grid.toRows)
private def box27686_17_gram1082_run32 : Option (Grid 12) := box27686_17_gram1082_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1082_run32_eq : (box27686_17_gram1082_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5987396718261a6218621762186b961a59671a6217621974061a5819376a2a621914061a590a3a98398738273a621a9409840974061a597a387a390a3)) = box27686_17_gram1082_run32 := by decide +kernel

private def box27686_17_gram1082_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1082_run32.bind (run row27686Orientation.signs 4 0x8691862186b996b8))).map Grid.toRows)
private def box27686_17_gram1082_run64 : Option (Grid 12) := box27686_17_gram1082_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1082_run64_eq : (box27686_17_gram1082_run32.bind (run row27686Orientation.signs 4 0x8691862186b996b8)) = box27686_17_gram1082_run64 := by decide +kernel

private theorem box27686_17_gram1082_run : box27686_17_gram1081_left.bind (run row27686Orientation.signs 68 0x8691862186b996b898b661a5987396718261a6218621762186b961a59671a6217621974061a5819376a2a621914061a590a3a98398738273a621a9409840974061a597a387a390a38493a983a27380739143a051a34150314031a621a940984084a743a761a587a3a273a65363525371a341403143a75273a073807387a175a182a1a471a051a341) = box27686_17_gram1082_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x8691862186b996b898b661a5987396718261a6218621762186b961a59671a6217621974061a5819376a2a621914061a590a3a98398738273a621a9409840974061a597a387a390a38493a983a27380739143a051a34150314031a621a940984084a743a761a587a3a273a65363525371a341403143a75273a073807387a175a182a1a471a051a341 box27686_17_gram1082_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x8691862186b996b898b661a5987396718261a6218621762186b961a59671a6217621974061a5819376a2a621914061a590a3a98398738273a621a9409840974061a597a387a390a3 box27686_17_gram1082_run32_eq (box27686_17_gram1082_run64_eq))

def box27686_17_gram1082 : Tree 12 := .close 68 0x8691862186b996b898b661a5987396718261a6218621762186b961a59671a6217621974061a5819376a2a621914061a590a3a98398738273a621a9409840974061a597a387a390a38493a983a27380739143a051a34150314031a621a940984084a743a761a587a3a273a65363525371a341403143a75273a073807387a175a182a1a471a051a341
private theorem box27686_17_gram1082_checked : box27686_17_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1081_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1082_run (by decide +kernel)

private def box27686_17_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1081_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031a621862176219740914086b943a796a561a581939873a2738273914396719571a341973190314031a621a9409740914043a761a587a3a273914376a2a051a3419731903150314031a6219840914043a761a58493a2738073a6539143904363525371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1083_run0 : Option (Grid 12) := box27686_17_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1083_run0_eq : (box27686_17_gram1081_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031a621862176219740914086b943a796a561a581939873a2738273914396719571a341973190314031a621a9409740914043a761a587a3a273914376a2a051a3419731903150314031a6219840914043a761a58493a2738073a6539143904363525371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341)) = box27686_17_gram1083_run0 := by decide +kernel

private def box27686_17_gram1083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1083_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031a621862176219740914086b943a796a561a581939873a2738273914396719571a341973190314031a621a9409740914043a761a587a3a273914376a2a051a341))).map Grid.toRows)
private def box27686_17_gram1083_run32 : Option (Grid 12) := box27686_17_gram1083_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1083_run32_eq : (box27686_17_gram1083_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031a621862176219740914086b943a796a561a581939873a2738273914396719571a341973190314031a621a9409740914043a761a587a3a273914376a2a051a341)) = box27686_17_gram1083_run32 := by decide +kernel

private def box27686_17_gram1083_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1083_run32.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031))).map Grid.toRows)
private def box27686_17_gram1083_run64 : Option (Grid 12) := box27686_17_gram1083_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1083_run64_eq : (box27686_17_gram1083_run32.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031)) = box27686_17_gram1083_run64 := by decide +kernel

private theorem box27686_17_gram1083_run : box27686_17_gram1081_right.bind (run row27686Orientation.signs 86 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031a621862176219740914086b943a796a561a581939873a2738273914396719571a341973190314031a621a9409740914043a761a587a3a273914376a2a051a3419731903150314031a6219840914043a761a58493a2738073a6539143904363525371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341) = box27686_17_gram1083_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031a621862176219740914086b943a796a561a581939873a2738273914396719571a341973190314031a621a9409740914043a761a587a3a273914376a2a051a3419731903150314031a6219840914043a761a58493a2738073a6539143904363525371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341 box27686_17_gram1083_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031a621862176219740914086b943a796a561a581939873a2738273914396719571a341973190314031a621a9409740914043a761a587a3a273914376a2a051a341 box27686_17_gram1083_run32_eq (box27686_17_gram1083_run64_eq))

def box27686_17_gram1083 : Tree 12 := .close 86 0x63b996b8b39898b69873967197318621762163219740914086b998b661a5819398739671a651973190314031a621862176219740914086b943a796a561a581939873a2738273914396719571a341973190314031a621a9409740914043a761a587a3a273914376a2a051a3419731903150314031a6219840914043a761a58493a2738073a6539143904363525371a3414031984084a743a7a67587a380a3527387a175a182a1a471a051a341
private theorem box27686_17_gram1083_checked : box27686_17_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1081_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1083_run (by decide +kernel)

def box27686_17_gram1081 : Tree 12 := .split 9 0x2173507363725371327075a1a47143717031 1 10 (149506922515527) box27686_17_gram1082 box27686_17_gram1083
private theorem box27686_17_gram1081_checked : box27686_17_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1077_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1081_run box27686_17_gram1081_left_eq box27686_17_gram1081_right_eq box27686_17_gram1082_checked box27686_17_gram1083_checked

def box27686_17_gram1077 : Tree 12 := .split 3 0x87a3a3414371 1 7 (-80379861973071) box27686_17_gram1078 box27686_17_gram1081
private theorem box27686_17_gram1077_checked : box27686_17_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1076_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1077_run box27686_17_gram1077_left_eq box27686_17_gram1077_right_eq box27686_17_gram1078_checked box27686_17_gram1081_checked

private theorem box27686_17_gram1084_run : box27686_17_gram1076_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1076_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1076_right

private def box27686_17_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1076_right 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1084_left : Option (Grid 12) := box27686_17_gram1084_leftRows.map Grid.ofRows
private theorem box27686_17_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1076_right 0 0 1 7 (-80379861973071) false = box27686_17_gram1084_left := by decide +kernel

private def box27686_17_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1076_right 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1084_right : Option (Grid 12) := box27686_17_gram1084_rightRows.map Grid.ofRows
private theorem box27686_17_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1076_right 0 0 1 7 (-80379861973071) true = box27686_17_gram1084_right := by decide +kernel

private def box27686_17_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1084_left.bind (run row27686Orientation.signs 23 0x984084a78793849398408493807350319840974084a787a3927380735371a3414031327075a1a471437197317031))).map Grid.toRows)
private def box27686_17_gram1085_run0 : Option (Grid 12) := box27686_17_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1085_run0_eq : (box27686_17_gram1084_left.bind (run row27686Orientation.signs 23 0x984084a78793849398408493807350319840974084a787a3927380735371a3414031327075a1a471437197317031)) = box27686_17_gram1085_run0 := by decide +kernel

private theorem box27686_17_gram1085_run : box27686_17_gram1084_left.bind (run row27686Orientation.signs 23 0x984084a78793849398408493807350319840974084a787a3927380735371a3414031327075a1a471437197317031) = box27686_17_gram1085_run0 :=
  box27686_17_gram1085_run0_eq

private def box27686_17_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1085_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1085_left : Option (Grid 12) := box27686_17_gram1085_leftRows.map Grid.ofRows
private theorem box27686_17_gram1085_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1085_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1085_left := by decide +kernel

private def box27686_17_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1085_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1085_right : Option (Grid 12) := box27686_17_gram1085_rightRows.map Grid.ofRows
private theorem box27686_17_gram1085_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1085_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1085_right := by decide +kernel

private def box27686_17_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1085_left.bind (run row27686Orientation.signs 32 0x7152753232a0215052b6b2a3b573a2735273b79292a032a0a9409740b398b26598a3b2a390a3b793ba83a983b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a940a07375a1a471a051))).map Grid.toRows)
private def box27686_17_gram1086_run0 : Option (Grid 12) := box27686_17_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1086_run0_eq : (box27686_17_gram1085_left.bind (run row27686Orientation.signs 32 0x7152753232a0215052b6b2a3b573a2735273b79292a032a0a9409740b398b26598a3b2a390a3b793ba83a983b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a940a07375a1a471a051)) = box27686_17_gram1086_run0 := by decide +kernel

private def box27686_17_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1086_run0.bind (run row27686Orientation.signs 21 0x7152753232a0215052b6b2a3b573a2735273b79292a032a0a9409740b398b26598a3b2a390a3b793ba83))).map Grid.toRows)
private def box27686_17_gram1086_run32 : Option (Grid 12) := box27686_17_gram1086_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1086_run32_eq : (box27686_17_gram1086_run0.bind (run row27686Orientation.signs 21 0x7152753232a0215052b6b2a3b573a2735273b79292a032a0a9409740b398b26598a3b2a390a3b793ba83)) = box27686_17_gram1086_run32 := by decide +kernel

private theorem box27686_17_gram1086_run : box27686_17_gram1085_left.bind (run row27686Orientation.signs 53 0x7152753232a0215052b6b2a3b573a2735273b79292a032a0a9409740b398b26598a3b2a390a3b793ba83a983b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a940a07375a1a471a051) = box27686_17_gram1086_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x7152753232a0215052b6b2a3b573a2735273b79292a032a0a9409740b398b26598a3b2a390a3b793ba83a983b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a940a07375a1a471a051 box27686_17_gram1086_run0_eq (box27686_17_gram1086_run32_eq)

def box27686_17_gram1086 : Tree 12 := .close 53 0x7152753232a0215052b6b2a3b573a2735273b79292a032a0a9409740b398b26598a3b2a390a3b793ba83a983b573a2735273b79292a032a0a9409740b398b79498a390a397839873a273a051503132a0a94087a390a3a983a273a0735371a341a940a07375a1a471a051
private theorem box27686_17_gram1086_checked : box27686_17_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1085_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1086_run (by decide +kernel)

private def box27686_17_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1085_right.bind (run row27686Orientation.signs 32 0x9762769196719761926196b898b661a592a39671a651a6218621762132a086b996a561a5819398739573a273827321739672a62132a0a9409740914061a587a392a390a3a2732173914376a295714031a62132a0a9409740914043a790a3a2732173a341403132a0a94043a761a5a675a273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1087_run0 : Option (Grid 12) := box27686_17_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1087_run0_eq : (box27686_17_gram1085_right.bind (run row27686Orientation.signs 32 0x9762769196719761926196b898b661a592a39671a651a6218621762132a086b996a561a5819398739573a273827321739672a62132a0a9409740914061a587a392a390a3a2732173914376a295714031a62132a0a9409740914043a790a3a2732173a341403132a0a94043a761a5a675a273a07375a182a1a471a051a341)) = box27686_17_gram1087_run0 := by decide +kernel

private def box27686_17_gram1087_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1087_run0.bind (run row27686Orientation.signs 31 0x9762769196719761926196b898b661a592a39671a651a6218621762132a086b996a561a5819398739573a273827321739672a62132a0a9409740914061a5))).map Grid.toRows)
private def box27686_17_gram1087_run32 : Option (Grid 12) := box27686_17_gram1087_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1087_run32_eq : (box27686_17_gram1087_run0.bind (run row27686Orientation.signs 31 0x9762769196719761926196b898b661a592a39671a651a6218621762132a086b996a561a5819398739573a273827321739672a62132a0a9409740914061a5)) = box27686_17_gram1087_run32 := by decide +kernel

private theorem box27686_17_gram1087_run : box27686_17_gram1085_right.bind (run row27686Orientation.signs 63 0x9762769196719761926196b898b661a592a39671a651a6218621762132a086b996a561a5819398739573a273827321739672a62132a0a9409740914061a587a392a390a3a2732173914376a295714031a62132a0a9409740914043a790a3a2732173a341403132a0a94043a761a5a675a273a07375a182a1a471a051a341) = box27686_17_gram1087_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x9762769196719761926196b898b661a592a39671a651a6218621762132a086b996a561a5819398739573a273827321739672a62132a0a9409740914061a587a392a390a3a2732173914376a295714031a62132a0a9409740914043a790a3a2732173a341403132a0a94043a761a5a675a273a07375a182a1a471a051a341 box27686_17_gram1087_run0_eq (box27686_17_gram1087_run32_eq)

def box27686_17_gram1087 : Tree 12 := .close 63 0x9762769196719761926196b898b661a592a39671a651a6218621762132a086b996a561a5819398739573a273827321739672a62132a0a9409740914061a587a392a390a3a2732173914376a295714031a62132a0a9409740914043a790a3a2732173a341403132a0a94043a761a5a675a273a07375a182a1a471a051a341
private theorem box27686_17_gram1087_checked : box27686_17_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1085_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1087_run (by decide +kernel)

def box27686_17_gram1085 : Tree 12 := .split 23 0x984084a78793849398408493807350319840974084a787a3927380735371a3414031327075a1a471437197317031 1 10 (149506922515527) box27686_17_gram1086 box27686_17_gram1087
private theorem box27686_17_gram1085_checked : box27686_17_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1084_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1085_run box27686_17_gram1085_left_eq box27686_17_gram1085_right_eq box27686_17_gram1086_checked box27686_17_gram1087_checked

private def box27686_17_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1084_right.bind (run row27686Orientation.signs 10 0x637221737653637253713270507375a143717031))).map Grid.toRows)
private def box27686_17_gram1088_run0 : Option (Grid 12) := box27686_17_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1088_run0_eq : (box27686_17_gram1084_right.bind (run row27686Orientation.signs 10 0x637221737653637253713270507375a143717031)) = box27686_17_gram1088_run0 := by decide +kernel

private theorem box27686_17_gram1088_run : box27686_17_gram1084_right.bind (run row27686Orientation.signs 10 0x637221737653637253713270507375a143717031) = box27686_17_gram1088_run0 :=
  box27686_17_gram1088_run0_eq

private def box27686_17_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1088_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1088_left : Option (Grid 12) := box27686_17_gram1088_leftRows.map Grid.ofRows
private theorem box27686_17_gram1088_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1088_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1088_left := by decide +kernel

private def box27686_17_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1088_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1088_right : Option (Grid 12) := box27686_17_gram1088_rightRows.map Grid.ofRows
private theorem box27686_17_gram1088_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1088_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1088_right := by decide +kernel

private def box27686_17_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1088_left.bind (run row27686Orientation.signs 15 0x80736372a94076a284a787a3a2735273a0735371a341403175a182a1a471))).map Grid.toRows)
private def box27686_17_gram1089_run0 : Option (Grid 12) := box27686_17_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1089_run0_eq : (box27686_17_gram1088_left.bind (run row27686Orientation.signs 15 0x80736372a94076a284a787a3a2735273a0735371a341403175a182a1a471)) = box27686_17_gram1089_run0 := by decide +kernel

private theorem box27686_17_gram1089_run : box27686_17_gram1088_left.bind (run row27686Orientation.signs 15 0x80736372a94076a284a787a3a2735273a0735371a341403175a182a1a471) = box27686_17_gram1089_run0 :=
  box27686_17_gram1089_run0_eq

private def box27686_17_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1089_run0 0 0 3 7 (58072877636642) false).map Grid.toRows)
private def box27686_17_gram1089_left : Option (Grid 12) := box27686_17_gram1089_leftRows.map Grid.ofRows
private theorem box27686_17_gram1089_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1089_run0 0 0 3 7 (58072877636642) false = box27686_17_gram1089_left := by decide +kernel

private def box27686_17_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1089_run0 0 0 3 7 (58072877636642) true).map Grid.toRows)
private def box27686_17_gram1089_right : Option (Grid 12) := box27686_17_gram1089_rightRows.map Grid.ofRows
private theorem box27686_17_gram1089_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1089_run0 0 0 3 7 (58072877636642) true = box27686_17_gram1089_right := by decide +kernel

private def box27686_17_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1089_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a58193a98398738273967195718741a341a6218621a9409740914084a743a761a597a387a382a384938193a9839873a2738273217391439043a051a34150314031a62132709740914043a761a597a387a3a2732173a65390436352a37153714371703132709840))).map Grid.toRows)
private def box27686_17_gram1090_run0 : Option (Grid 12) := box27686_17_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1090_run0_eq : (box27686_17_gram1089_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a58193a98398738273967195718741a341a6218621a9409740914084a743a761a597a387a382a384938193a9839873a2738273217391439043a051a34150314031a62132709740914043a761a597a387a3a2732173a65390436352a37153714371703132709840)) = box27686_17_gram1090_run0 := by decide +kernel

private def box27686_17_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1090_run0.bind (run row27686Orientation.signs 25 0x862186b996b898b696a561a58193a98398738273967195718741a341a6218621a9409740914084a743a761a597a387a382a3))).map Grid.toRows)
private def box27686_17_gram1090_run32 : Option (Grid 12) := box27686_17_gram1090_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1090_run32_eq : (box27686_17_gram1090_run0.bind (run row27686Orientation.signs 25 0x862186b996b898b696a561a58193a98398738273967195718741a341a6218621a9409740914084a743a761a597a387a382a3)) = box27686_17_gram1090_run32 := by decide +kernel

private theorem box27686_17_gram1090_run : box27686_17_gram1089_left.bind (run row27686Orientation.signs 57 0x862186b996b898b696a561a58193a98398738273967195718741a341a6218621a9409740914084a743a761a597a387a382a384938193a9839873a2738273217391439043a051a34150314031a62132709740914043a761a597a387a3a2732173a65390436352a37153714371703132709840) = box27686_17_gram1090_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x862186b996b898b696a561a58193a98398738273967195718741a341a6218621a9409740914084a743a761a597a387a382a384938193a9839873a2738273217391439043a051a34150314031a62132709740914043a761a597a387a3a2732173a65390436352a37153714371703132709840 box27686_17_gram1090_run0_eq (box27686_17_gram1090_run32_eq)

def box27686_17_gram1090 : Tree 12 := .close 57 0x862186b996b898b696a561a58193a98398738273967195718741a341a6218621a9409740914084a743a761a597a387a382a384938193a9839873a2738273217391439043a051a34150314031a62132709740914043a761a597a387a3a2732173a65390436352a37153714371703132709840
private theorem box27686_17_gram1090_checked : box27686_17_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1089_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1090_run (by decide +kernel)

private def box27686_17_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1089_right.bind (run row27686Orientation.signs 32 0x96b898b696759783987396719571862176219740914061a597a387a382a38193a9839873a273827321739143a3414031a62132709840974043a761a597a387a3a2732173a65376536352a371537170313270))).map Grid.toRows)
private def box27686_17_gram1091_run0 : Option (Grid 12) := box27686_17_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1091_run0_eq : (box27686_17_gram1089_right.bind (run row27686Orientation.signs 32 0x96b898b696759783987396719571862176219740914061a597a387a382a38193a9839873a273827321739143a3414031a62132709840974043a761a597a387a3a2732173a65376536352a371537170313270)) = box27686_17_gram1091_run0 := by decide +kernel

private def box27686_17_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1091_run0.bind (run row27686Orientation.signs 9 0x96b898b69675978398739671957186217621))).map Grid.toRows)
private def box27686_17_gram1091_run32 : Option (Grid 12) := box27686_17_gram1091_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1091_run32_eq : (box27686_17_gram1091_run0.bind (run row27686Orientation.signs 9 0x96b898b69675978398739671957186217621)) = box27686_17_gram1091_run32 := by decide +kernel

private theorem box27686_17_gram1091_run : box27686_17_gram1089_right.bind (run row27686Orientation.signs 41 0x96b898b696759783987396719571862176219740914061a597a387a382a38193a9839873a273827321739143a3414031a62132709840974043a761a597a387a3a2732173a65376536352a371537170313270) = box27686_17_gram1091_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b696759783987396719571862176219740914061a597a387a382a38193a9839873a273827321739143a3414031a62132709840974043a761a597a387a3a2732173a65376536352a371537170313270 box27686_17_gram1091_run0_eq (box27686_17_gram1091_run32_eq)

def box27686_17_gram1091 : Tree 12 := .close 41 0x96b898b696759783987396719571862176219740914061a597a387a382a38193a9839873a273827321739143a3414031a62132709840974043a761a597a387a3a2732173a65376536352a371537170313270
private theorem box27686_17_gram1091_checked : box27686_17_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1089_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1091_run (by decide +kernel)

def box27686_17_gram1089 : Tree 12 := .split 15 0x80736372a94076a284a787a3a2735273a0735371a341403175a182a1a471 3 7 (58072877636642) box27686_17_gram1090 box27686_17_gram1091
private theorem box27686_17_gram1089_checked : box27686_17_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1088_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1089_run box27686_17_gram1089_left_eq box27686_17_gram1089_right_eq box27686_17_gram1090_checked box27686_17_gram1091_checked

private def box27686_17_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1088_right.bind (run row27686Orientation.signs 32 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a761a5a2738273217387a196719741a621762132a061a587a38193a27321739143a3414031a62132a098409740914084a743a761a587a380a38493a27321738073765390436352a0519741a34150314031a62132a09840914084a743a761a587a3a27352738073a65363525371a341403143a7a675527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1092_run0 : Option (Grid 12) := box27686_17_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1092_run0_eq : (box27686_17_gram1088_right.bind (run row27686Orientation.signs 32 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a761a5a2738273217387a196719741a621762132a061a587a38193a27321739143a3414031a62132a098409740914084a743a761a587a380a38493a27321738073765390436352a0519741a34150314031a62132a09840914084a743a761a587a3a27352738073a65363525371a341403143a7a675527375a182a1a471a051a341)) = box27686_17_gram1092_run0 := by decide +kernel

private def box27686_17_gram1092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1092_run0.bind (run row27686Orientation.signs 32 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a761a5a2738273217387a196719741a621762132a061a587a38193a27321739143a3414031a62132a098409740914084a743a761a587a380a38493a27321738073))).map Grid.toRows)
private def box27686_17_gram1092_run32 : Option (Grid 12) := box27686_17_gram1092_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1092_run32_eq : (box27686_17_gram1092_run0.bind (run row27686Orientation.signs 32 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a761a5a2738273217387a196719741a621762132a061a587a38193a27321739143a3414031a62132a098409740914084a743a761a587a380a38493a27321738073)) = box27686_17_gram1092_run32 := by decide +kernel

private def box27686_17_gram1092_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1092_run32.bind (run row27686Orientation.signs 24 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a7))).map Grid.toRows)
private def box27686_17_gram1092_run64 : Option (Grid 12) := box27686_17_gram1092_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1092_run64_eq : (box27686_17_gram1092_run32.bind (run row27686Orientation.signs 24 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a7)) = box27686_17_gram1092_run64 := by decide +kernel

private theorem box27686_17_gram1092_run : box27686_17_gram1088_right.bind (run row27686Orientation.signs 88 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a761a5a2738273217387a196719741a621762132a061a587a38193a27321739143a3414031a62132a098409740914084a743a761a587a380a38493a27321738073765390436352a0519741a34150314031a62132a09840914084a743a761a587a3a27352738073a65363525371a341403143a7a675527375a182a1a471a051a341) = box27686_17_gram1092_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a761a5a2738273217387a196719741a621762132a061a587a38193a27321739143a3414031a62132a098409740914084a743a761a587a380a38493a27321738073765390436352a0519741a34150314031a62132a09840914084a743a761a587a3a27352738073a65363525371a341403143a7a675527375a182a1a471a051a341 box27686_17_gram1092_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a761a5a2738273217387a196719741a621762132a061a587a38193a27321739143a3414031a62132a098409740914084a743a761a587a380a38493a27321738073 box27686_17_gram1092_run32_eq (box27686_17_gram1092_run64_eq))

def box27686_17_gram1092 : Tree 12 := .close 88 0x409884a798b69873873296718261974186217621914086b996b898b661a59671a651a621862176219840974086b984a761a5a2738273217387a196719741a621762132a061a587a38193a27321739143a3414031a62132a098409740914084a743a761a587a380a38493a27321738073765390436352a0519741a34150314031a62132a09840914084a743a761a587a3a27352738073a65363525371a341403143a7a675527375a182a1a471a051a341
private theorem box27686_17_gram1092_checked : box27686_17_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1088_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1092_run (by decide +kernel)

def box27686_17_gram1088 : Tree 12 := .split 10 0x637221737653637253713270507375a143717031 1 10 (149506922515527) box27686_17_gram1089 box27686_17_gram1092
private theorem box27686_17_gram1088_checked : box27686_17_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1084_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1088_run box27686_17_gram1088_left_eq box27686_17_gram1088_right_eq box27686_17_gram1089_checked box27686_17_gram1092_checked

def box27686_17_gram1084 : Tree 12 := .split 0 0x0 1 7 (-80379861973071) box27686_17_gram1085 box27686_17_gram1088
private theorem box27686_17_gram1084_checked : box27686_17_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1076_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1084_run box27686_17_gram1084_left_eq box27686_17_gram1084_right_eq box27686_17_gram1085_checked box27686_17_gram1088_checked

def box27686_17_gram1076 : Tree 12 := .split 2 0xa0515073 3 7 (52111280490072) box27686_17_gram1077 box27686_17_gram1084
theorem box27686_17_gram1076_checked : box27686_17_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1064_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1076_run box27686_17_gram1076_left_eq box27686_17_gram1076_right_eq box27686_17_gram1077_checked box27686_17_gram1084_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
