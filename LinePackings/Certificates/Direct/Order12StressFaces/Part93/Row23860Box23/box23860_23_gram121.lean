module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.Bounds

/-! # Gram checks for row 23860 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_23_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram103_right.bind (run row23860Orientation.signs 5 0x21b5b26161b5654054b1))).map Grid.toRows)
private def box23860_23_gram121_run0 : Option (Grid 12) := box23860_23_gram121_run0Rows.map Grid.ofRows
private theorem box23860_23_gram121_run0_eq : (box23860_23_gram103_right.bind (run row23860Orientation.signs 5 0x21b5b26161b5654054b1)) = box23860_23_gram121_run0 := by decide +kernel

private theorem box23860_23_gram121_run : box23860_23_gram103_right.bind (run row23860Orientation.signs 5 0x21b5b26161b5654054b1) = box23860_23_gram121_run0 :=
  box23860_23_gram121_run0_eq

private def box23860_23_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram121_run0 0 0 0 5 (187753047391564) false).map Grid.toRows)
private def box23860_23_gram121_left : Option (Grid 12) := box23860_23_gram121_leftRows.map Grid.ofRows
private theorem box23860_23_gram121_left_eq : splitChild? row23860Orientation.signs box23860_23_gram121_run0 0 0 0 5 (187753047391564) false = box23860_23_gram121_left := by decide +kernel

private def box23860_23_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram121_run0 0 0 0 5 (187753047391564) true).map Grid.toRows)
private def box23860_23_gram121_right : Option (Grid 12) := box23860_23_gram121_rightRows.map Grid.ofRows
private theorem box23860_23_gram121_right_eq : splitChild? row23860Orientation.signs box23860_23_gram121_run0 0 0 0 5 (187753047391564) true = box23860_23_gram121_right := by decide +kernel

private def box23860_23_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram121_left.bind (run row23860Orientation.signs 10 0x521021b5b26121b0612021b56052b261b0512150))).map Grid.toRows)
private def box23860_23_gram122_run0 : Option (Grid 12) := box23860_23_gram122_run0Rows.map Grid.ofRows
private theorem box23860_23_gram122_run0_eq : (box23860_23_gram121_left.bind (run row23860Orientation.signs 10 0x521021b5b26121b0612021b56052b261b0512150)) = box23860_23_gram122_run0 := by decide +kernel

private theorem box23860_23_gram122_run : box23860_23_gram121_left.bind (run row23860Orientation.signs 10 0x521021b5b26121b0612021b56052b261b0512150) = box23860_23_gram122_run0 :=
  box23860_23_gram122_run0_eq

def box23860_23_gram122 : Tree 12 := .close 10 0x521021b5b26121b0612021b56052b261b0512150
private theorem box23860_23_gram122_checked : box23860_23_gram122.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram121_left = true :=
  Tree.checkToFrom_close_eq box23860_23_gram122_run (by decide +kernel)

private def box23860_23_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram121_right.bind (run row23860Orientation.signs 25 0x2153321061b521b5b261215365b2321061b521b5b2532153b2616540321061b521b573852153b261b3514051654053103210))).map Grid.toRows)
private def box23860_23_gram123_run0 : Option (Grid 12) := box23860_23_gram123_run0Rows.map Grid.ofRows
private theorem box23860_23_gram123_run0_eq : (box23860_23_gram121_right.bind (run row23860Orientation.signs 25 0x2153321061b521b5b261215365b2321061b521b5b2532153b2616540321061b521b573852153b261b3514051654053103210)) = box23860_23_gram123_run0 := by decide +kernel

private theorem box23860_23_gram123_run : box23860_23_gram121_right.bind (run row23860Orientation.signs 25 0x2153321061b521b5b261215365b2321061b521b5b2532153b2616540321061b521b573852153b261b3514051654053103210) = box23860_23_gram123_run0 :=
  box23860_23_gram123_run0_eq

private def box23860_23_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram123_run0 0 0 1 11 (147937750126205) false).map Grid.toRows)
private def box23860_23_gram123_left : Option (Grid 12) := box23860_23_gram123_leftRows.map Grid.ofRows
private theorem box23860_23_gram123_left_eq : splitChild? row23860Orientation.signs box23860_23_gram123_run0 0 0 1 11 (147937750126205) false = box23860_23_gram123_left := by decide +kernel

private def box23860_23_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram123_run0 0 0 1 11 (147937750126205) true).map Grid.toRows)
private def box23860_23_gram123_right : Option (Grid 12) := box23860_23_gram123_rightRows.map Grid.ofRows
private theorem box23860_23_gram123_right_eq : splitChild? row23860Orientation.signs box23860_23_gram123_run0 0 0 1 11 (147937750126205) true = box23860_23_gram123_right := by decide +kernel

private def box23860_23_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram123_left.bind (run row23860Orientation.signs 32 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153a0727032b261b321ba40321021b5b2532153a243a372a0727032b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b52153a243a3726052b261423143214260321021b5ba64b26143514251405161b521b554b1b261b051))).map Grid.toRows)
private def box23860_23_gram124_run0 : Option (Grid 12) := box23860_23_gram124_run0Rows.map Grid.ofRows
private theorem box23860_23_gram124_run0_eq : (box23860_23_gram123_left.bind (run row23860Orientation.signs 32 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153a0727032b261b321ba40321021b5b2532153a243a372a0727032b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b52153a243a3726052b261423143214260321021b5ba64b26143514251405161b521b554b1b261b051)) = box23860_23_gram124_run0 := by decide +kernel

private def box23860_23_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram124_run0.bind (run row23860Orientation.signs 32 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153a0727032b261b321ba40321021b5b2532153a243a372a0727032b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b5))).map Grid.toRows)
private def box23860_23_gram124_run32 : Option (Grid 12) := box23860_23_gram124_run32Rows.map Grid.ofRows
private theorem box23860_23_gram124_run32_eq : (box23860_23_gram124_run0.bind (run row23860Orientation.signs 32 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153a0727032b261b321ba40321021b5b2532153a243a372a0727032b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b5)) = box23860_23_gram124_run32 := by decide +kernel

private def box23860_23_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram124_run32.bind (run row23860Orientation.signs 29 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153))).map Grid.toRows)
private def box23860_23_gram124_run64 : Option (Grid 12) := box23860_23_gram124_run64Rows.map Grid.ofRows
private theorem box23860_23_gram124_run64_eq : (box23860_23_gram124_run32.bind (run row23860Orientation.signs 29 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153)) = box23860_23_gram124_run64 := by decide +kernel

private theorem box23860_23_gram124_run : box23860_23_gram123_left.bind (run row23860Orientation.signs 93 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153a0727032b261b321ba40321021b5b2532153a243a372a0727032b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b52153a243a3726052b261423143214260321021b5ba64b26143514251405161b521b554b1b261b051) = box23860_23_gram124_run64 :=
  run_from_eq row23860Orientation.signs 32 61 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153a0727032b261b321ba40321021b5b2532153a243a372a0727032b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b52153a243a3726052b261423143214260321021b5ba64b26143514251405161b521b554b1b261b051 box23860_23_gram124_run0_eq (run_from_eq row23860Orientation.signs 32 29 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153a0727032b261b321ba40321021b5b2532153a243a372a0727032b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b5 box23860_23_gram124_run32_eq (box23860_23_gram124_run64_eq))

private def box23860_23_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram124_run64 0 0 0 5 (197987080706635) false).map Grid.toRows)
private def box23860_23_gram124_left : Option (Grid 12) := box23860_23_gram124_leftRows.map Grid.ofRows
private theorem box23860_23_gram124_left_eq : splitChild? row23860Orientation.signs box23860_23_gram124_run64 0 0 0 5 (197987080706635) false = box23860_23_gram124_left := by decide +kernel

private def box23860_23_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram124_run64 0 0 0 5 (197987080706635) true).map Grid.toRows)
private def box23860_23_gram124_right : Option (Grid 12) := box23860_23_gram124_rightRows.map Grid.ofRows
private theorem box23860_23_gram124_right_eq : splitChild? row23860Orientation.signs box23860_23_gram124_run64 0 0 0 5 (197987080706635) true = box23860_23_gram124_right := by decide +kernel

private def box23860_23_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram124_left.bind (run row23860Orientation.signs 16 0xb052b261b061602161b021b06120b21021b560526042b26142614251b0512150))).map Grid.toRows)
private def box23860_23_gram125_run0 : Option (Grid 12) := box23860_23_gram125_run0Rows.map Grid.ofRows
private theorem box23860_23_gram125_run0_eq : (box23860_23_gram124_left.bind (run row23860Orientation.signs 16 0xb052b261b061602161b021b06120b21021b560526042b26142614251b0512150)) = box23860_23_gram125_run0 := by decide +kernel

private theorem box23860_23_gram125_run : box23860_23_gram124_left.bind (run row23860Orientation.signs 16 0xb052b261b061602161b021b06120b21021b560526042b26142614251b0512150) = box23860_23_gram125_run0 :=
  box23860_23_gram125_run0_eq

def box23860_23_gram125 : Tree 12 := .close 16 0xb052b261b061602161b021b06120b21021b560526042b26142614251b0512150
private theorem box23860_23_gram125_checked : box23860_23_gram125.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram124_left = true :=
  Tree.checkToFrom_close_eq box23860_23_gram125_run (by decide +kernel)

private def box23860_23_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram124_right.bind (run row23860Orientation.signs 32 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b597a5738595b390b32153a543a243a04365b2a07295626052a5327532b2617621a2b092b0b9604260ba40a34071203210a3b9a0b961b521b5738592b390b342532153a54365b260b2a07275327132a2b1b261b960ba40321021b57385a1b4a0b390b3b2532153a372a0726052a2b1b261b3514351b0514051b960ba4053103210))).map Grid.toRows)
private def box23860_23_gram126_run0 : Option (Grid 12) := box23860_23_gram126_run0Rows.map Grid.ofRows
private theorem box23860_23_gram126_run0_eq : (box23860_23_gram124_right.bind (run row23860Orientation.signs 32 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b597a5738595b390b32153a543a243a04365b2a07295626052a5327532b2617621a2b092b0b9604260ba40a34071203210a3b9a0b961b521b5738592b390b342532153a54365b260b2a07275327132a2b1b261b960ba40321021b57385a1b4a0b390b3b2532153a372a0726052a2b1b261b3514351b0514051b960ba4053103210)) = box23860_23_gram126_run0 := by decide +kernel

private def box23860_23_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram126_run0.bind (run row23860Orientation.signs 32 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b597a5738595b390b32153a543a243a04365b2a07295626052a5327532b2617621a2b092b0b9604260ba40a34071203210a3b9a0b961b521b5738592b390b34253))).map Grid.toRows)
private def box23860_23_gram126_run32 : Option (Grid 12) := box23860_23_gram126_run32Rows.map Grid.ofRows
private theorem box23860_23_gram126_run32_eq : (box23860_23_gram126_run0.bind (run row23860Orientation.signs 32 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b597a5738595b390b32153a543a243a04365b2a07295626052a5327532b2617621a2b092b0b9604260ba40a34071203210a3b9a0b961b521b5738592b390b34253)) = box23860_23_gram126_run32 := by decide +kernel

private def box23860_23_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram126_run32.bind (run row23860Orientation.signs 32 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b5))).map Grid.toRows)
private def box23860_23_gram126_run64 : Option (Grid 12) := box23860_23_gram126_run64Rows.map Grid.ofRows
private theorem box23860_23_gram126_run64_eq : (box23860_23_gram126_run32.bind (run row23860Orientation.signs 32 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b5)) = box23860_23_gram126_run64 := by decide +kernel

private def box23860_23_gram126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram126_run64.bind (run row23860Orientation.signs 4 0xa39595a4a35454a3))).map Grid.toRows)
private def box23860_23_gram126_run96 : Option (Grid 12) := box23860_23_gram126_run96Rows.map Grid.ofRows
private theorem box23860_23_gram126_run96_eq : (box23860_23_gram126_run64.bind (run row23860Orientation.signs 4 0xa39595a4a35454a3)) = box23860_23_gram126_run96 := by decide +kernel

private theorem box23860_23_gram126_run : box23860_23_gram124_right.bind (run row23860Orientation.signs 100 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b597a5738595b390b32153a543a243a04365b2a07295626052a5327532b2617621a2b092b0b9604260ba40a34071203210a3b9a0b961b521b5738592b390b342532153a54365b260b2a07275327132a2b1b261b960ba40321021b57385a1b4a0b390b3b2532153a372a0726052a2b1b261b3514351b0514051b960ba4053103210) = box23860_23_gram126_run96 :=
  run_from_eq row23860Orientation.signs 32 68 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b597a5738595b390b32153a543a243a04365b2a07295626052a5327532b2617621a2b092b0b9604260ba40a34071203210a3b9a0b961b521b5738592b390b342532153a54365b260b2a07275327132a2b1b261b960ba40321021b57385a1b4a0b390b3b2532153a372a0726052a2b1b261b3514351b0514051b960ba4053103210 box23860_23_gram126_run0_eq (run_from_eq row23860Orientation.signs 32 36 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b597a5738595b390b32153a543a243a04365b2a07295626052a5327532b2617621a2b092b0b9604260ba40a34071203210a3b9a0b961b521b5738592b390b34253 box23860_23_gram126_run32_eq (run_from_eq row23860Orientation.signs 32 4 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b5 box23860_23_gram126_run64_eq (box23860_23_gram126_run96_eq)))

def box23860_23_gram126 : Tree 12 := .close 100 0xa39595a4a35454a39453a5439543a53294a043a0a3403210957621b597a5a395a2532153a5439543a043a072a5327532b261432161b094a076904260a3403210a3b97096957621b597a5738595b390b32153a543a243a04365b2a07295626052a5327532b2617621a2b092b0b9604260ba40a34071203210a3b9a0b961b521b5738592b390b342532153a54365b260b2a07275327132a2b1b261b960ba40321021b57385a1b4a0b390b3b2532153a372a0726052a2b1b261b3514351b0514051b960ba4053103210
private theorem box23860_23_gram126_checked : box23860_23_gram126.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram124_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram126_run (by decide +kernel)

def box23860_23_gram124 : Tree 12 := .split 93 0x21b5a1b4b253215365b2a07260527032a2b1b261b321ba40321021b5a1b4b253215365b2a0727032a2b1b261b321ba40321021b5a1b4b2532153a0727032b261b321ba40321021b5b2532153a243a372a0727032b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b5b2532153a243a3726042b2614231b32143214260321021b52153a243a3726052b261423143214260321021b5ba64b26143514251405161b521b554b1b261b051 0 5 (197987080706635) box23860_23_gram125 box23860_23_gram126
private theorem box23860_23_gram124_checked : box23860_23_gram124.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram123_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram124_run box23860_23_gram124_left_eq box23860_23_gram124_right_eq box23860_23_gram125_checked box23860_23_gram126_checked

private def box23860_23_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram123_right.bind (run row23860Orientation.signs 22 0xb26121b0612021b661b5b25365b261b2b352b2613251b3215321b02121b061b521b5b25365b2b261b351b051))).map Grid.toRows)
private def box23860_23_gram127_run0 : Option (Grid 12) := box23860_23_gram127_run0Rows.map Grid.ofRows
private theorem box23860_23_gram127_run0_eq : (box23860_23_gram123_right.bind (run row23860Orientation.signs 22 0xb26121b0612021b661b5b25365b261b2b352b2613251b3215321b02121b061b521b5b25365b2b261b351b051)) = box23860_23_gram127_run0 := by decide +kernel

private theorem box23860_23_gram127_run : box23860_23_gram123_right.bind (run row23860Orientation.signs 22 0xb26121b0612021b661b5b25365b261b2b352b2613251b3215321b02121b061b521b5b25365b2b261b351b051) = box23860_23_gram127_run0 :=
  box23860_23_gram127_run0_eq

def box23860_23_gram127 : Tree 12 := .close 22 0xb26121b0612021b661b5b25365b261b2b352b2613251b3215321b02121b061b521b5b25365b2b261b351b051
private theorem box23860_23_gram127_checked : box23860_23_gram127.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram123_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram127_run (by decide +kernel)

def box23860_23_gram123 : Tree 12 := .split 25 0x2153321061b521b5b261215365b2321061b521b5b2532153b2616540321061b521b573852153b261b3514051654053103210 1 11 (147937750126205) box23860_23_gram124 box23860_23_gram127
private theorem box23860_23_gram123_checked : box23860_23_gram123.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram121_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram123_run box23860_23_gram123_left_eq box23860_23_gram123_right_eq box23860_23_gram124_checked box23860_23_gram127_checked

def box23860_23_gram121 : Tree 12 := .split 5 0x21b5b26161b5654054b1 0 5 (187753047391564) box23860_23_gram122 box23860_23_gram123
theorem box23860_23_gram121_checked : box23860_23_gram121.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram103_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram121_run box23860_23_gram121_left_eq box23860_23_gram121_right_eq box23860_23_gram122_checked box23860_23_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
