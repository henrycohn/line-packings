module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram110_left.bind (run row21995Orientation.signs 12 0x213032102130321021303210213032102130325021505310))).map Grid.toRows)
private def box21995_10_gram111_run0 : Option (Grid 12) := box21995_10_gram111_run0Rows.map Grid.ofRows
private theorem box21995_10_gram111_run0_eq : (box21995_10_gram110_left.bind (run row21995Orientation.signs 12 0x213032102130321021303210213032102130325021505310)) = box21995_10_gram111_run0 := by decide +kernel

private theorem box21995_10_gram111_run : box21995_10_gram110_left.bind (run row21995Orientation.signs 12 0x213032102130321021303210213032102130325021505310) = box21995_10_gram111_run0 :=
  box21995_10_gram111_run0_eq

private def box21995_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram111_run0 0 0 1 11 (109305216437151) false).map Grid.toRows)
private def box21995_10_gram111_left : Option (Grid 12) := box21995_10_gram111_leftRows.map Grid.ofRows
private theorem box21995_10_gram111_left_eq : splitChild? row21995Orientation.signs box21995_10_gram111_run0 0 0 1 11 (109305216437151) false = box21995_10_gram111_left := by decide +kernel

private def box21995_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram111_run0 0 0 1 11 (109305216437151) true).map Grid.toRows)
private def box21995_10_gram111_right : Option (Grid 12) := box21995_10_gram111_rightRows.map Grid.ofRows
private theorem box21995_10_gram111_right_eq : splitChild? row21995Orientation.signs box21995_10_gram111_run0 0 0 1 11 (109305216437151) true = box21995_10_gram111_right := by decide +kernel

private def box21995_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram111_left.bind (run row21995Orientation.signs 20 0x7385753273857532738575327385753273857532738575327385753273857532b690738585b1b051))).map Grid.toRows)
private def box21995_10_gram112_run0 : Option (Grid 12) := box21995_10_gram112_run0Rows.map Grid.ofRows
private theorem box21995_10_gram112_run0_eq : (box21995_10_gram111_left.bind (run row21995Orientation.signs 20 0x7385753273857532738575327385753273857532738575327385753273857532b690738585b1b051)) = box21995_10_gram112_run0 := by decide +kernel

private theorem box21995_10_gram112_run : box21995_10_gram111_left.bind (run row21995Orientation.signs 20 0x7385753273857532738575327385753273857532738575327385753273857532b690738585b1b051) = box21995_10_gram112_run0 :=
  box21995_10_gram112_run0_eq

private def box21995_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram112_run0 0 0 0 5 (170248868958323) false).map Grid.toRows)
private def box21995_10_gram112_left : Option (Grid 12) := box21995_10_gram112_leftRows.map Grid.ofRows
private theorem box21995_10_gram112_left_eq : splitChild? row21995Orientation.signs box21995_10_gram112_run0 0 0 0 5 (170248868958323) false = box21995_10_gram112_left := by decide +kernel

private def box21995_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram112_run0 0 0 0 5 (170248868958323) true).map Grid.toRows)
private def box21995_10_gram112_right : Option (Grid 12) := box21995_10_gram112_rightRows.map Grid.ofRows
private theorem box21995_10_gram112_right_eq : splitChild? row21995Orientation.signs box21995_10_gram112_run0 0 0 0 5 (170248868958323) true = box21995_10_gram112_right := by decide +kernel

private def box21995_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram112_left.bind (run row21995Orientation.signs 31 0x71baa1b7a187a16461b2b732b781b251b321a6b0b690213071203210a087738580b380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram113_run0 : Option (Grid 12) := box21995_10_gram113_run0Rows.map Grid.ofRows
private theorem box21995_10_gram113_run0_eq : (box21995_10_gram112_left.bind (run row21995Orientation.signs 31 0x71baa1b7a187a16461b2b732b781b251b321a6b0b690213071203210a087738580b380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310)) = box21995_10_gram113_run0 := by decide +kernel

private theorem box21995_10_gram113_run : box21995_10_gram112_left.bind (run row21995Orientation.signs 31 0x71baa1b7a187a16461b2b732b781b251b321a6b0b690213071203210a087738580b380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310) = box21995_10_gram113_run0 :=
  box21995_10_gram113_run0_eq

def box21995_10_gram113 : Tree 12 := .close 31 0x71baa1b7a187a16461b2b732b781b251b321a6b0b690213071203210a087738580b380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310
private theorem box21995_10_gram113_checked : box21995_10_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram112_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram113_run (by decide +kernel)

private def box21995_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram112_right.bind (run row21995Orientation.signs 32 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71baa1b7a1877385a16465b261b260b2b732753285b1b7815471b251b321a6b0b690b46021307120321074ba71baa0877385a16480b381537053a8b261b2a0b260b2b732753285b154b182b1b781b251b321a6b0b690b460213071203210a087738580b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram114_run0 : Option (Grid 12) := box21995_10_gram114_run0Rows.map Grid.ofRows
private theorem box21995_10_gram114_run0_eq : (box21995_10_gram112_right.bind (run row21995Orientation.signs 32 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71baa1b7a1877385a16465b261b260b2b732753285b1b7815471b251b321a6b0b690b46021307120321074ba71baa0877385a16480b381537053a8b261b2a0b260b2b732753285b154b182b1b781b251b321a6b0b690b460213071203210a087738580b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310)) = box21995_10_gram114_run0 := by decide +kernel

private def box21995_10_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram114_run0.bind (run row21995Orientation.signs 32 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71baa1b7a1877385a16465b261b260b2b732753285b1b7815471b251b321a6b0b690b46021307120321074ba71baa0877385a16480b381537053a8b261b2a0b260b2))).map Grid.toRows)
private def box21995_10_gram114_run32 : Option (Grid 12) := box21995_10_gram114_run32Rows.map Grid.ofRows
private theorem box21995_10_gram114_run32_eq : (box21995_10_gram114_run0.bind (run row21995Orientation.signs 32 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71baa1b7a1877385a16465b261b260b2b732753285b1b7815471b251b321a6b0b690b46021307120321074ba71baa0877385a16480b381537053a8b261b2a0b260b2)) = box21995_10_gram114_run32 := by decide +kernel

private def box21995_10_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram114_run32.bind (run row21995Orientation.signs 21 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71ba))).map Grid.toRows)
private def box21995_10_gram114_run64 : Option (Grid 12) := box21995_10_gram114_run64Rows.map Grid.ofRows
private theorem box21995_10_gram114_run64_eq : (box21995_10_gram114_run32.bind (run row21995Orientation.signs 21 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71ba)) = box21995_10_gram114_run64 := by decide +kernel

private theorem box21995_10_gram114_run : box21995_10_gram112_right.bind (run row21995Orientation.signs 85 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71baa1b7a1877385a16465b261b260b2b732753285b1b7815471b251b321a6b0b690b46021307120321074ba71baa0877385a16480b381537053a8b261b2a0b260b2b732753285b154b182b1b781b251b321a6b0b690b460213071203210a087738580b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310) = box21995_10_gram114_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71baa1b7a1877385a16465b261b260b2b732753285b1b7815471b251b321a6b0b690b46021307120321074ba71baa0877385a16480b381537053a8b261b2a0b260b2b732753285b154b182b1b781b251b321a6b0b690b460213071203210a087738580b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310 box21995_10_gram114_run0_eq (run_from_eq row21995Orientation.signs 32 21 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71baa1b7a1877385a16465b261b260b2b732753285b1b7815471b251b321a6b0b690b46021307120321074ba71baa0877385a16480b381537053a8b261b2a0b260b2 box21995_10_gram114_run32_eq (box21995_10_gram114_run64_eq))

def box21995_10_gram114 : Tree 12 := .close 85 0xb1a4a174716461b2b46276527642753274b142b1b781b471b451b251b690b46021307120321074ba71baa1b7a1877385a16465b261b260b2b732753285b1b7815471b251b321a6b0b690b46021307120321074ba71baa0877385a16480b381537053a8b261b2a0b260b2b732753285b154b182b1b781b251b321a6b0b690b460213071203210a087738580b3815380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310
private theorem box21995_10_gram114_checked : box21995_10_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram112_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram114_run (by decide +kernel)

def box21995_10_gram112 : Tree 12 := .split 20 0x7385753273857532738575327385753273857532738575327385753273857532b690738585b1b051 0 5 (170248868958323) box21995_10_gram113 box21995_10_gram114
private theorem box21995_10_gram112_checked : box21995_10_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram111_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram112_run box21995_10_gram112_left_eq box21995_10_gram112_right_eq box21995_10_gram113_checked box21995_10_gram114_checked

private def box21995_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram111_right.bind (run row21995Orientation.signs 10 0x73857532b690738560b27532b6907385b251b051))).map Grid.toRows)
private def box21995_10_gram115_run0 : Option (Grid 12) := box21995_10_gram115_run0Rows.map Grid.ofRows
private theorem box21995_10_gram115_run0_eq : (box21995_10_gram111_right.bind (run row21995Orientation.signs 10 0x73857532b690738560b27532b6907385b251b051)) = box21995_10_gram115_run0 := by decide +kernel

private theorem box21995_10_gram115_run : box21995_10_gram111_right.bind (run row21995Orientation.signs 10 0x73857532b690738560b27532b6907385b251b051) = box21995_10_gram115_run0 :=
  box21995_10_gram115_run0_eq

private def box21995_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram115_run0 0 0 0 5 (170248868958323) false).map Grid.toRows)
private def box21995_10_gram115_left : Option (Grid 12) := box21995_10_gram115_leftRows.map Grid.ofRows
private theorem box21995_10_gram115_left_eq : splitChild? row21995Orientation.signs box21995_10_gram115_run0 0 0 0 5 (170248868958323) false = box21995_10_gram115_left := by decide +kernel

private def box21995_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram115_run0 0 0 0 5 (170248868958323) true).map Grid.toRows)
private def box21995_10_gram115_right : Option (Grid 12) := box21995_10_gram115_rightRows.map Grid.ofRows
private theorem box21995_10_gram115_right_eq : splitChild? row21995Orientation.signs box21995_10_gram115_run0 0 0 0 5 (170248868958323) true = box21995_10_gram115_right := by decide +kernel

private def box21995_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram115_left.bind (run row21995Orientation.signs 32 0x73212130321071ba73b8a197a16461b2b732b7819781b251b321a6b091b0b690813021307120321097b873b8a087738598b380b380537053a8b2a0b260b2b732713282b190b1b351b251b051b32121505310))).map Grid.toRows)
private def box21995_10_gram116_run0 : Option (Grid 12) := box21995_10_gram116_run0Rows.map Grid.ofRows
private theorem box21995_10_gram116_run0_eq : (box21995_10_gram115_left.bind (run row21995Orientation.signs 32 0x73212130321071ba73b8a197a16461b2b732b7819781b251b321a6b091b0b690813021307120321097b873b8a087738598b380b380537053a8b2a0b260b2b732713282b190b1b351b251b051b32121505310)) = box21995_10_gram116_run0 := by decide +kernel

private def box21995_10_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram116_run0.bind (run row21995Orientation.signs 9 0x73212130321071ba73b8a197a16461b2b732))).map Grid.toRows)
private def box21995_10_gram116_run32 : Option (Grid 12) := box21995_10_gram116_run32Rows.map Grid.ofRows
private theorem box21995_10_gram116_run32_eq : (box21995_10_gram116_run0.bind (run row21995Orientation.signs 9 0x73212130321071ba73b8a197a16461b2b732)) = box21995_10_gram116_run32 := by decide +kernel

private theorem box21995_10_gram116_run : box21995_10_gram115_left.bind (run row21995Orientation.signs 41 0x73212130321071ba73b8a197a16461b2b732b7819781b251b321a6b091b0b690813021307120321097b873b8a087738598b380b380537053a8b2a0b260b2b732713282b190b1b351b251b051b32121505310) = box21995_10_gram116_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x73212130321071ba73b8a197a16461b2b732b7819781b251b321a6b091b0b690813021307120321097b873b8a087738598b380b380537053a8b2a0b260b2b732713282b190b1b351b251b051b32121505310 box21995_10_gram116_run0_eq (box21995_10_gram116_run32_eq)

def box21995_10_gram116 : Tree 12 := .close 41 0x73212130321071ba73b8a197a16461b2b732b7819781b251b321a6b091b0b690813021307120321097b873b8a087738598b380b380537053a8b2a0b260b2b732713282b190b1b351b251b051b32121505310
private theorem box21995_10_gram116_checked : box21995_10_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram115_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram116_run (by decide +kernel)

private def box21995_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram115_right.bind (run row21995Orientation.signs 32 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732a091b78194715471b2519741b321a6b092b0b690b460946021307120321074ba71ba97b873b8a197a0877385a16480b3a8b265b261b2a0b260b27052b732753254b1b781b251b321a6b091b0b690b4602130b7207120321097b8a087738598b380b3825380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram117_run0 : Option (Grid 12) := box21995_10_gram117_run0Rows.map Grid.ofRows
private theorem box21995_10_gram117_run0_eq : (box21995_10_gram115_right.bind (run row21995Orientation.signs 32 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732a091b78194715471b2519741b321a6b092b0b690b460946021307120321074ba71ba97b873b8a197a0877385a16480b3a8b265b261b2a0b260b27052b732753254b1b781b251b321a6b091b0b690b4602130b7207120321097b8a087738598b380b3825380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310)) = box21995_10_gram117_run0 := by decide +kernel

private def box21995_10_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram117_run0.bind (run row21995Orientation.signs 32 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732a091b78194715471b2519741b321a6b092b0b690b460946021307120321074ba71ba97b873b8a197a0877385a16480b3a8b265b261b2a0b260b27052b7327532))).map Grid.toRows)
private def box21995_10_gram117_run32 : Option (Grid 12) := box21995_10_gram117_run32Rows.map Grid.ofRows
private theorem box21995_10_gram117_run32_eq : (box21995_10_gram117_run0.bind (run row21995Orientation.signs 32 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732a091b78194715471b2519741b321a6b092b0b690b460946021307120321074ba71ba97b873b8a197a0877385a16480b3a8b265b261b2a0b260b27052b7327532)) = box21995_10_gram117_run32 := by decide +kernel

private def box21995_10_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram117_run32.bind (run row21995Orientation.signs 24 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732))).map Grid.toRows)
private def box21995_10_gram117_run64 : Option (Grid 12) := box21995_10_gram117_run64Rows.map Grid.ofRows
private theorem box21995_10_gram117_run64_eq : (box21995_10_gram117_run32.bind (run row21995Orientation.signs 24 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732)) = box21995_10_gram117_run64 := by decide +kernel

private theorem box21995_10_gram117_run : box21995_10_gram115_right.bind (run row21995Orientation.signs 88 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732a091b78194715471b2519741b321a6b092b0b690b460946021307120321074ba71ba97b873b8a197a0877385a16480b3a8b265b261b2a0b260b27052b732753254b1b781b251b321a6b091b0b690b4602130b7207120321097b8a087738598b380b3825380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310) = box21995_10_gram117_run64 :=
  run_from_eq row21995Orientation.signs 32 56 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732a091b78194715471b2519741b321a6b092b0b690b460946021307120321074ba71ba97b873b8a197a0877385a16480b3a8b265b261b2a0b260b27052b732753254b1b781b251b321a6b091b0b690b4602130b7207120321097b8a087738598b380b3825380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310 box21995_10_gram117_run0_eq (run_from_eq row21995Orientation.signs 32 24 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732a091b78194715471b2519741b321a6b092b0b690b460946021307120321074ba71ba97b873b8a197a0877385a16480b3a8b265b261b2a0b260b27052b7327532 box21995_10_gram117_run32_eq (box21995_10_gram117_run64_eq))

def box21995_10_gram117 : Tree 12 := .close 88 0x906440726052654274b154b142b140b1b781b4719471b46065407120b41074ba71ba40ba97b8a0974296a16460b2b732a091b78194715471b2519741b321a6b092b0b690b460946021307120321074ba71ba97b873b8a197a0877385a16480b3a8b265b261b2a0b260b27052b732753254b1b781b251b321a6b091b0b690b4602130b7207120321097b8a087738598b380b3825380537053a8b2a0b260b2b7327532713282b1b351b251b05121505310
private theorem box21995_10_gram117_checked : box21995_10_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram115_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram117_run (by decide +kernel)

def box21995_10_gram115 : Tree 12 := .split 10 0x73857532b690738560b27532b6907385b251b051 0 5 (170248868958323) box21995_10_gram116 box21995_10_gram117
private theorem box21995_10_gram115_checked : box21995_10_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram111_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram115_run box21995_10_gram115_left_eq box21995_10_gram115_right_eq box21995_10_gram116_checked box21995_10_gram117_checked

def box21995_10_gram111 : Tree 12 := .split 12 0x213032102130321021303210213032102130325021505310 1 11 (109305216437151) box21995_10_gram112 box21995_10_gram115
theorem box21995_10_gram111_checked : box21995_10_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram110_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram111_run box21995_10_gram111_left_eq box21995_10_gram111_right_eq box21995_10_gram112_checked box21995_10_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
