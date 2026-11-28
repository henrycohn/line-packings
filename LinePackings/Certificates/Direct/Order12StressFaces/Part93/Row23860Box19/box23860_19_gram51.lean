module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

/-! # Gram checks for row 23860 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_19_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram41_right.bind (run row23860Orientation.signs 1 0x4350))).map Grid.toRows)
private def box23860_19_gram51_run0 : Option (Grid 12) := box23860_19_gram51_run0Rows.map Grid.ofRows
private theorem box23860_19_gram51_run0_eq : (box23860_19_gram41_right.bind (run row23860Orientation.signs 1 0x4350)) = box23860_19_gram51_run0 := by decide +kernel

private theorem box23860_19_gram51_run : box23860_19_gram41_right.bind (run row23860Orientation.signs 1 0x4350) = box23860_19_gram51_run0 :=
  box23860_19_gram51_run0_eq

private def box23860_19_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram51_run0 0 0 1 11 (103189187650852) false).map Grid.toRows)
private def box23860_19_gram51_left : Option (Grid 12) := box23860_19_gram51_leftRows.map Grid.ofRows
private theorem box23860_19_gram51_left_eq : splitChild? row23860Orientation.signs box23860_19_gram51_run0 0 0 1 11 (103189187650852) false = box23860_19_gram51_left := by decide +kernel

private def box23860_19_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram51_run0 0 0 1 11 (103189187650852) true).map Grid.toRows)
private def box23860_19_gram51_right : Option (Grid 12) := box23860_19_gram51_rightRows.map Grid.ofRows
private theorem box23860_19_gram51_right_eq : splitChild? row23860Orientation.signs box23860_19_gram51_run0 0 0 1 11 (103189187650852) true = box23860_19_gram51_right := by decide +kernel

private def box23860_19_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram51_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_19_gram52_run0 : Option (Grid 12) := box23860_19_gram52_run0Rows.map Grid.ofRows
private theorem box23860_19_gram52_run0_eq : (box23860_19_gram51_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_19_gram52_run0 := by decide +kernel

private theorem box23860_19_gram52_run : box23860_19_gram51_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_19_gram52_run0 :=
  box23860_19_gram52_run0_eq

private def box23860_19_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram52_run0 0 0 0 5 (197231533176521) false).map Grid.toRows)
private def box23860_19_gram52_left : Option (Grid 12) := box23860_19_gram52_leftRows.map Grid.ofRows
private theorem box23860_19_gram52_left_eq : splitChild? row23860Orientation.signs box23860_19_gram52_run0 0 0 0 5 (197231533176521) false = box23860_19_gram52_left := by decide +kernel

private def box23860_19_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram52_run0 0 0 0 5 (197231533176521) true).map Grid.toRows)
private def box23860_19_gram52_right : Option (Grid 12) := box23860_19_gram52_rightRows.map Grid.ofRows
private theorem box23860_19_gram52_right_eq : splitChild? row23860Orientation.signs box23860_19_gram52_run0 0 0 0 5 (197231533176521) true = box23860_19_gram52_right := by decide +kernel

private def box23860_19_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram52_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310))).map Grid.toRows)
private def box23860_19_gram53_run0 : Option (Grid 12) := box23860_19_gram53_run0Rows.map Grid.ofRows
private theorem box23860_19_gram53_run0_eq : (box23860_19_gram52_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310)) = box23860_19_gram53_run0 := by decide +kernel

private theorem box23860_19_gram53_run : box23860_19_gram52_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310) = box23860_19_gram53_run0 :=
  box23860_19_gram53_run0_eq

private def box23860_19_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram53_run0 0 0 1 11 (97522911420131) false).map Grid.toRows)
private def box23860_19_gram53_left : Option (Grid 12) := box23860_19_gram53_leftRows.map Grid.ofRows
private theorem box23860_19_gram53_left_eq : splitChild? row23860Orientation.signs box23860_19_gram53_run0 0 0 1 11 (97522911420131) false = box23860_19_gram53_left := by decide +kernel

private def box23860_19_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram53_run0 0 0 1 11 (97522911420131) true).map Grid.toRows)
private def box23860_19_gram53_right : Option (Grid 12) := box23860_19_gram53_rightRows.map Grid.ofRows
private theorem box23860_19_gram53_right_eq : splitChild? row23860Orientation.signs box23860_19_gram53_run0 0 0 1 11 (97522911420131) true = box23860_19_gram53_right := by decide +kernel

private def box23860_19_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram53_left.bind (run row23860Orientation.signs 32 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba406340a3b963a943a9a3b8a895a87598b3a543a243a043a072b960ba40a640a240a3b9a0b9a396a0726342604264b061b0a690b960ba40a640a0b94253a243a0726042ba40a395a543a243a0723240a3954253a5439543a243703294b032407385a394425343514051953194b064b091b0b9603240b31061b5425385b154b1b051))).map Grid.toRows)
private def box23860_19_gram54_run0 : Option (Grid 12) := box23860_19_gram54_run0Rows.map Grid.ofRows
private theorem box23860_19_gram54_run0_eq : (box23860_19_gram53_left.bind (run row23860Orientation.signs 32 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba406340a3b963a943a9a3b8a895a87598b3a543a243a043a072b960ba40a640a240a3b9a0b9a396a0726342604264b061b0a690b960ba40a640a0b94253a243a0726042ba40a395a543a243a0723240a3954253a5439543a243703294b032407385a394425343514051953194b064b091b0b9603240b31061b5425385b154b1b051)) = box23860_19_gram54_run0 := by decide +kernel

private def box23860_19_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram54_run0.bind (run row23860Orientation.signs 32 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba406340a3b963a943a9a3b8a895a87598b3a543a243a043a072b960ba40a640a240a3b9a0b9a396a0726342604264b061b0a690b960ba40a640a0b94253a243a072))).map Grid.toRows)
private def box23860_19_gram54_run32 : Option (Grid 12) := box23860_19_gram54_run32Rows.map Grid.ofRows
private theorem box23860_19_gram54_run32_eq : (box23860_19_gram54_run0.bind (run row23860Orientation.signs 32 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba406340a3b963a943a9a3b8a895a87598b3a543a243a043a072b960ba40a640a240a3b9a0b9a396a0726342604264b061b0a690b960ba40a640a0b94253a243a072)) = box23860_19_gram54_run32 := by decide +kernel

private def box23860_19_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram54_run32.bind (run row23860Orientation.signs 21 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba40))).map Grid.toRows)
private def box23860_19_gram54_run64 : Option (Grid 12) := box23860_19_gram54_run64Rows.map Grid.ofRows
private theorem box23860_19_gram54_run64_eq : (box23860_19_gram54_run32.bind (run row23860Orientation.signs 21 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba40)) = box23860_19_gram54_run64 := by decide +kernel

private theorem box23860_19_gram54_run : box23860_19_gram53_left.bind (run row23860Orientation.signs 85 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba406340a3b963a943a9a3b8a895a87598b3a543a243a043a072b960ba40a640a240a3b9a0b9a396a0726342604264b061b0a690b960ba40a640a0b94253a243a0726042ba40a395a543a243a0723240a3954253a5439543a243703294b032407385a394425343514051953194b064b091b0b9603240b31061b5425385b154b1b051) = box23860_19_gram54_run64 :=
  run_from_eq row23860Orientation.signs 32 53 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba406340a3b963a943a9a3b8a895a87598b3a543a243a043a072b960ba40a640a240a3b9a0b9a396a0726342604264b061b0a690b960ba40a640a0b94253a243a0726042ba40a395a543a243a0723240a3954253a5439543a243703294b032407385a394425343514051953194b064b091b0b9603240b31061b5425385b154b1b051 box23860_19_gram54_run0_eq (run_from_eq row23860Orientation.signs 32 21 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba406340a3b963a943a9a3b8a895a87598b3a543a243a043a072b960ba40a640a240a3b9a0b9a396a0726342604264b061b0a690b960ba40a640a0b94253a243a072 box23860_19_gram54_run32_eq (box23860_19_gram54_run64_eq))

def box23860_19_gram54 : Tree 12 := .close 85 0x106561a4a693a19391639143653294a03240a3b963a943a9a3b8a895a875a1b4a643a5439543a072ba406340a3b963a943a9a3b8a895a87598b3a543a243a043a072b960ba40a640a240a3b9a0b9a396a0726342604264b061b0a690b960ba40a640a0b94253a243a0726042ba40a395a543a243a0723240a3954253a5439543a243703294b032407385a394425343514051953194b064b091b0b9603240b31061b5425385b154b1b051
private theorem box23860_19_gram54_checked : box23860_19_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram53_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram54_run (by decide +kernel)

private def box23860_19_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram53_right.bind (run row23860Orientation.signs 32 0x60a4a6936043a072a3b963a943a9a3b8a875a853a543a243ba40a6406340a3b9a0b9a395a07264b0ba40a543a243a072a3954253a543a2433240a39442537053703243514051954194b091b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_19_gram55_run0 : Option (Grid 12) := box23860_19_gram55_run0Rows.map Grid.ofRows
private theorem box23860_19_gram55_run0_eq : (box23860_19_gram53_right.bind (run row23860Orientation.signs 32 0x60a4a6936043a072a3b963a943a9a3b8a875a853a543a243ba40a6406340a3b9a0b9a395a07264b0ba40a543a243a072a3954253a543a2433240a39442537053703243514051954194b091b0b9603240b3107385425385b154b1b051)) = box23860_19_gram55_run0 := by decide +kernel

private def box23860_19_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram55_run0.bind (run row23860Orientation.signs 14 0x60a4a6936043a072a3b963a943a9a3b8a875a853a543a243ba40a640))).map Grid.toRows)
private def box23860_19_gram55_run32 : Option (Grid 12) := box23860_19_gram55_run32Rows.map Grid.ofRows
private theorem box23860_19_gram55_run32_eq : (box23860_19_gram55_run0.bind (run row23860Orientation.signs 14 0x60a4a6936043a072a3b963a943a9a3b8a875a853a543a243ba40a640)) = box23860_19_gram55_run32 := by decide +kernel

private theorem box23860_19_gram55_run : box23860_19_gram53_right.bind (run row23860Orientation.signs 46 0x60a4a6936043a072a3b963a943a9a3b8a875a853a543a243ba40a6406340a3b9a0b9a395a07264b0ba40a543a243a072a3954253a543a2433240a39442537053703243514051954194b091b0b9603240b3107385425385b154b1b051) = box23860_19_gram55_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0x60a4a6936043a072a3b963a943a9a3b8a875a853a543a243ba40a6406340a3b9a0b9a395a07264b0ba40a543a243a072a3954253a543a2433240a39442537053703243514051954194b091b0b9603240b3107385425385b154b1b051 box23860_19_gram55_run0_eq (box23860_19_gram55_run32_eq)

def box23860_19_gram55 : Tree 12 := .close 46 0x60a4a6936043a072a3b963a943a9a3b8a875a853a543a243ba40a6406340a3b9a0b9a395a07264b0ba40a543a243a072a3954253a543a2433240a39442537053703243514051954194b091b0b9603240b3107385425385b154b1b051
private theorem box23860_19_gram55_checked : box23860_19_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram53_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram55_run (by decide +kernel)

def box23860_19_gram53 : Tree 12 := .split 8 0xa541a143605243514051654095305310 1 11 (97522911420131) box23860_19_gram54 box23860_19_gram55
private theorem box23860_19_gram53_checked : box23860_19_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram52_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram53_run box23860_19_gram53_left_eq box23860_19_gram53_right_eq box23860_19_gram54_checked box23860_19_gram55_checked

private def box23860_19_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram52_right.bind (run row23860Orientation.signs 17 0xa243a372321042532153a243a372a541324073854253a14343514051215095305310))).map Grid.toRows)
private def box23860_19_gram56_run0 : Option (Grid 12) := box23860_19_gram56_run0Rows.map Grid.ofRows
private theorem box23860_19_gram56_run0_eq : (box23860_19_gram52_right.bind (run row23860Orientation.signs 17 0xa243a372321042532153a243a372a541324073854253a14343514051215095305310)) = box23860_19_gram56_run0 := by decide +kernel

private theorem box23860_19_gram56_run : box23860_19_gram52_right.bind (run row23860Orientation.signs 17 0xa243a372321042532153a243a372a541324073854253a14343514051215095305310) = box23860_19_gram56_run0 :=
  box23860_19_gram56_run0_eq

private def box23860_19_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram56_run0 0 0 1 11 (97522911420131) false).map Grid.toRows)
private def box23860_19_gram56_left : Option (Grid 12) := box23860_19_gram56_leftRows.map Grid.ofRows
private theorem box23860_19_gram56_left_eq : splitChild? row23860Orientation.signs box23860_19_gram56_run0 0 0 1 11 (97522911420131) false = box23860_19_gram56_left := by decide +kernel

private def box23860_19_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram56_run0 0 0 1 11 (97522911420131) true).map Grid.toRows)
private def box23860_19_gram56_right : Option (Grid 12) := box23860_19_gram56_rightRows.map Grid.ofRows
private theorem box23860_19_gram56_right_eq : splitChild? row23860Orientation.signs box23860_19_gram56_run0 0 0 1 11 (97522911420131) true = box23860_19_gram56_right := by decide +kernel

private def box23860_19_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram56_left.bind (run row23860Orientation.signs 32 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b064b094a0b960ba40a640a3b9a0b9a243a072604264b0b960ba40a395a0944253a543a243a0439043a0726042703294b064b0b9603240a3954253a5439543a243604294b064b0b9603240a3954253a54395439043a372604294b0b960324073854253a243a3726042753243514051953191b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_19_gram57_run0 : Option (Grid 12) := box23860_19_gram57_run0Rows.map Grid.ofRows
private theorem box23860_19_gram57_run0_eq : (box23860_19_gram56_left.bind (run row23860Orientation.signs 32 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b064b094a0b960ba40a640a3b9a0b9a243a072604264b0b960ba40a395a0944253a543a243a0439043a0726042703294b064b0b9603240a3954253a5439543a243604294b064b0b9603240a3954253a54395439043a372604294b0b960324073854253a243a3726042753243514051953191b0b9603240425385b154b1b351b051)) = box23860_19_gram57_run0 := by decide +kernel

private def box23860_19_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram57_run0.bind (run row23860Orientation.signs 32 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b064b094a0b960ba40a640a3b9a0b9a243a072604264b0b960ba40a395a0944253a543a243a0439043a0726042703294b064b0b9603240a3954253a5439543a243))).map Grid.toRows)
private def box23860_19_gram57_run32 : Option (Grid 12) := box23860_19_gram57_run32Rows.map Grid.ofRows
private theorem box23860_19_gram57_run32_eq : (box23860_19_gram57_run0.bind (run row23860Orientation.signs 32 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b064b094a0b960ba40a640a3b9a0b9a243a072604264b0b960ba40a395a0944253a543a243a0439043a0726042703294b064b0b9603240a3954253a5439543a243)) = box23860_19_gram57_run32 := by decide +kernel

private def box23860_19_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram57_run32.bind (run row23860Orientation.signs 30 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b0))).map Grid.toRows)
private def box23860_19_gram57_run64 : Option (Grid 12) := box23860_19_gram57_run64Rows.map Grid.ofRows
private theorem box23860_19_gram57_run64_eq : (box23860_19_gram57_run32.bind (run row23860Orientation.signs 30 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b0)) = box23860_19_gram57_run64 := by decide +kernel

private theorem box23860_19_gram57_run : box23860_19_gram56_left.bind (run row23860Orientation.signs 94 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b064b094a0b960ba40a640a3b9a0b9a243a072604264b0b960ba40a395a0944253a543a243a0439043a0726042703294b064b0b9603240a3954253a5439543a243604294b064b0b9603240a3954253a54395439043a372604294b0b960324073854253a243a3726042753243514051953191b0b9603240425385b154b1b351b051) = box23860_19_gram57_run64 :=
  run_from_eq row23860Orientation.signs 32 62 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b064b094a0b960ba40a640a3b9a0b9a243a072604264b0b960ba40a395a0944253a543a243a0439043a0726042703294b064b0b9603240a3954253a5439543a243604294b064b0b9603240a3954253a54395439043a372604294b0b960324073854253a243a3726042753243514051953191b0b9603240425385b154b1b351b051 box23860_19_gram57_run0_eq (run_from_eq row23860Orientation.signs 32 30 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b064b094a0b960ba40a640a3b9a0b9a243a072604264b0b960ba40a395a0944253a543a243a0439043a0726042703294b064b0b9603240a3954253a5439543a243 box23860_19_gram57_run32_eq (box23860_19_gram57_run64_eq))

def box23860_19_gram57 : Tree 12 := .close 94 0x643161b06430613063a943a9a3b8a895a87595a3a643a543604394b064b0ba406340a3b963a943a9a3b8a895a87598b3a54395439043a072604294b064b094a0b960ba40a640a3b9a0b9a243a072604264b0b960ba40a395a0944253a543a243a0439043a0726042703294b064b0b9603240a3954253a5439543a243604294b064b0b9603240a3954253a54395439043a372604294b0b960324073854253a243a3726042753243514051953191b0b9603240425385b154b1b351b051
private theorem box23860_19_gram57_checked : box23860_19_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram56_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram57_run (by decide +kernel)

private def box23860_19_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram56_right.bind (run row23860Orientation.signs 32 0xa693a643435153415431a3b963a943a9a3b8a895a87598b3a54394b064b0ba40a6406340a3b9a0b9a072b960ba40a094a243a043a0726042a395a543a2433240a395a3944253a5439543a372703294b064b032404253a243a37243514051953191b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_19_gram58_run0 : Option (Grid 12) := box23860_19_gram58_run0Rows.map Grid.ofRows
private theorem box23860_19_gram58_run0_eq : (box23860_19_gram56_right.bind (run row23860Orientation.signs 32 0xa693a643435153415431a3b963a943a9a3b8a895a87598b3a54394b064b0ba40a6406340a3b9a0b9a072b960ba40a094a243a043a0726042a395a543a2433240a395a3944253a5439543a372703294b064b032404253a243a37243514051953191b0b96085b154b1b351b051)) = box23860_19_gram58_run0 := by decide +kernel

private def box23860_19_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram58_run0.bind (run row23860Orientation.signs 22 0xa693a643435153415431a3b963a943a9a3b8a895a87598b3a54394b064b0ba40a6406340a3b9a0b9a072b960))).map Grid.toRows)
private def box23860_19_gram58_run32 : Option (Grid 12) := box23860_19_gram58_run32Rows.map Grid.ofRows
private theorem box23860_19_gram58_run32_eq : (box23860_19_gram58_run0.bind (run row23860Orientation.signs 22 0xa693a643435153415431a3b963a943a9a3b8a895a87598b3a54394b064b0ba40a6406340a3b9a0b9a072b960)) = box23860_19_gram58_run32 := by decide +kernel

private theorem box23860_19_gram58_run : box23860_19_gram56_right.bind (run row23860Orientation.signs 54 0xa693a643435153415431a3b963a943a9a3b8a895a87598b3a54394b064b0ba40a6406340a3b9a0b9a072b960ba40a094a243a043a0726042a395a543a2433240a395a3944253a5439543a372703294b064b032404253a243a37243514051953191b0b96085b154b1b351b051) = box23860_19_gram58_run32 :=
  run_from_eq row23860Orientation.signs 32 22 0xa693a643435153415431a3b963a943a9a3b8a895a87598b3a54394b064b0ba40a6406340a3b9a0b9a072b960ba40a094a243a043a0726042a395a543a2433240a395a3944253a5439543a372703294b064b032404253a243a37243514051953191b0b96085b154b1b351b051 box23860_19_gram58_run0_eq (box23860_19_gram58_run32_eq)

def box23860_19_gram58 : Tree 12 := .close 54 0xa693a643435153415431a3b963a943a9a3b8a895a87598b3a54394b064b0ba40a6406340a3b9a0b9a072b960ba40a094a243a043a0726042a395a543a2433240a395a3944253a5439543a372703294b064b032404253a243a37243514051953191b0b96085b154b1b351b051
private theorem box23860_19_gram58_checked : box23860_19_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram56_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram58_run (by decide +kernel)

def box23860_19_gram56 : Tree 12 := .split 17 0xa243a372321042532153a243a372a541324073854253a14343514051215095305310 1 11 (97522911420131) box23860_19_gram57 box23860_19_gram58
private theorem box23860_19_gram56_checked : box23860_19_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram52_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram56_run box23860_19_gram56_left_eq box23860_19_gram56_right_eq box23860_19_gram57_checked box23860_19_gram58_checked

def box23860_19_gram52 : Tree 12 := .split 1 0x54b1 0 5 (197231533176521) box23860_19_gram53 box23860_19_gram56
private theorem box23860_19_gram52_checked : box23860_19_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram51_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram52_run box23860_19_gram52_left_eq box23860_19_gram52_right_eq box23860_19_gram53_checked box23860_19_gram56_checked

private def box23860_19_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram51_right.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
private def box23860_19_gram59_run0 : Option (Grid 12) := box23860_19_gram59_run0Rows.map Grid.ofRows
private theorem box23860_19_gram59_run0_eq : (box23860_19_gram51_right.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_19_gram59_run0 := by decide +kernel

private theorem box23860_19_gram59_run : box23860_19_gram51_right.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_19_gram59_run0 :=
  box23860_19_gram59_run0_eq

private def box23860_19_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram59_run0 0 0 0 5 (197231533176521) false).map Grid.toRows)
private def box23860_19_gram59_left : Option (Grid 12) := box23860_19_gram59_leftRows.map Grid.ofRows
private theorem box23860_19_gram59_left_eq : splitChild? row23860Orientation.signs box23860_19_gram59_run0 0 0 0 5 (197231533176521) false = box23860_19_gram59_left := by decide +kernel

private def box23860_19_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram59_run0 0 0 0 5 (197231533176521) true).map Grid.toRows)
private def box23860_19_gram59_right : Option (Grid 12) := box23860_19_gram59_rightRows.map Grid.ofRows
private theorem box23860_19_gram59_right_eq : splitChild? row23860Orientation.signs box23860_19_gram59_run0 0 0 0 5 (197231533176521) true = box23860_19_gram59_right := by decide +kernel

private def box23860_19_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram59_left.bind (run row23860Orientation.signs 23 0xa243a072a394ba647053a243a37294b064b0b960321073854253605270324351b051405132502150654095305310))).map Grid.toRows)
private def box23860_19_gram60_run0 : Option (Grid 12) := box23860_19_gram60_run0Rows.map Grid.ofRows
private theorem box23860_19_gram60_run0_eq : (box23860_19_gram59_left.bind (run row23860Orientation.signs 23 0xa243a072a394ba647053a243a37294b064b0b960321073854253605270324351b051405132502150654095305310)) = box23860_19_gram60_run0 := by decide +kernel

private theorem box23860_19_gram60_run : box23860_19_gram59_left.bind (run row23860Orientation.signs 23 0xa243a072a394ba647053a243a37294b064b0b960321073854253605270324351b051405132502150654095305310) = box23860_19_gram60_run0 :=
  box23860_19_gram60_run0_eq

private def box23860_19_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram60_run0 0 0 1 11 (108855463881572) false).map Grid.toRows)
private def box23860_19_gram60_left : Option (Grid 12) := box23860_19_gram60_leftRows.map Grid.ofRows
private theorem box23860_19_gram60_left_eq : splitChild? row23860Orientation.signs box23860_19_gram60_run0 0 0 1 11 (108855463881572) false = box23860_19_gram60_left := by decide +kernel

private def box23860_19_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram60_run0 0 0 1 11 (108855463881572) true).map Grid.toRows)
private def box23860_19_gram60_right : Option (Grid 12) := box23860_19_gram60_rightRows.map Grid.ofRows
private theorem box23860_19_gram60_right_eq : splitChild? row23860Orientation.signs box23860_19_gram60_run0 0 0 1 11 (108855463881572) true = box23860_19_gram60_right := by decide +kernel

private def box23860_19_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram60_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87598b3a5439543a53294a0ba40a64063403240a3b9a3b8a875a543a043a07260526541ba40a3b9a395a543a243a07264b061b0b960ba40a3944253a243a0726052435140519541654194b091b061b0b960b31061b5425385b154b1b051))).map Grid.toRows)
private def box23860_19_gram61_run0 : Option (Grid 12) := box23860_19_gram61_run0Rows.map Grid.ofRows
private theorem box23860_19_gram61_run0_eq : (box23860_19_gram60_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87598b3a5439543a53294a0ba40a64063403240a3b9a3b8a875a543a043a07260526541ba40a3b9a395a543a243a07264b061b0b960ba40a3944253a243a0726052435140519541654194b091b061b0b960b31061b5425385b154b1b051)) = box23860_19_gram61_run0 := by decide +kernel

private def box23860_19_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram61_run0.bind (run row23860Orientation.signs 18 0x63a9a3b8a895a87598b3a5439543a53294a0ba40a64063403240a3b9a3b8a875a543a043))).map Grid.toRows)
private def box23860_19_gram61_run32 : Option (Grid 12) := box23860_19_gram61_run32Rows.map Grid.ofRows
private theorem box23860_19_gram61_run32_eq : (box23860_19_gram61_run0.bind (run row23860Orientation.signs 18 0x63a9a3b8a895a87598b3a5439543a53294a0ba40a64063403240a3b9a3b8a875a543a043)) = box23860_19_gram61_run32 := by decide +kernel

private theorem box23860_19_gram61_run : box23860_19_gram60_left.bind (run row23860Orientation.signs 50 0x63a9a3b8a895a87598b3a5439543a53294a0ba40a64063403240a3b9a3b8a875a543a043a07260526541ba40a3b9a395a543a243a07264b061b0b960ba40a3944253a243a0726052435140519541654194b091b061b0b960b31061b5425385b154b1b051) = box23860_19_gram61_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0x63a9a3b8a895a87598b3a5439543a53294a0ba40a64063403240a3b9a3b8a875a543a043a07260526541ba40a3b9a395a543a243a07264b061b0b960ba40a3944253a243a0726052435140519541654194b091b061b0b960b31061b5425385b154b1b051 box23860_19_gram61_run0_eq (box23860_19_gram61_run32_eq)

def box23860_19_gram61 : Tree 12 := .close 50 0x63a9a3b8a895a87598b3a5439543a53294a0ba40a64063403240a3b9a3b8a875a543a043a07260526541ba40a3b9a395a543a243a07264b061b0b960ba40a3944253a243a0726052435140519541654194b091b061b0b960b31061b5425385b154b1b051
private theorem box23860_19_gram61_checked : box23860_19_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram60_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram61_run (by decide +kernel)

private def box23860_19_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram60_right.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a875a5439543a53294a0ba40a6406340a3b9a375a543a043a072b960ba40a3b9a395a5439543a243a07260529541654194b064b091b061b0b960ba403240a394a05498b34253a543a24360524351405194b0b9606540b31061b554b1b051))).map Grid.toRows)
private def box23860_19_gram62_run0 : Option (Grid 12) := box23860_19_gram62_run0Rows.map Grid.ofRows
private theorem box23860_19_gram62_run0_eq : (box23860_19_gram60_right.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a875a5439543a53294a0ba40a6406340a3b9a375a543a043a072b960ba40a3b9a395a5439543a243a07260529541654194b064b091b061b0b960ba403240a394a05498b34253a543a24360524351405194b0b9606540b31061b554b1b051)) = box23860_19_gram62_run0 := by decide +kernel

private def box23860_19_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram62_run0.bind (run row23860Orientation.signs 18 0x63a9a3b8a895a875a5439543a53294a0ba40a6406340a3b9a375a543a043a072b960ba40))).map Grid.toRows)
private def box23860_19_gram62_run32 : Option (Grid 12) := box23860_19_gram62_run32Rows.map Grid.ofRows
private theorem box23860_19_gram62_run32_eq : (box23860_19_gram62_run0.bind (run row23860Orientation.signs 18 0x63a9a3b8a895a875a5439543a53294a0ba40a6406340a3b9a375a543a043a072b960ba40)) = box23860_19_gram62_run32 := by decide +kernel

private theorem box23860_19_gram62_run : box23860_19_gram60_right.bind (run row23860Orientation.signs 50 0x63a9a3b8a895a875a5439543a53294a0ba40a6406340a3b9a375a543a043a072b960ba40a3b9a395a5439543a243a07260529541654194b064b091b061b0b960ba403240a394a05498b34253a543a24360524351405194b0b9606540b31061b554b1b051) = box23860_19_gram62_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0x63a9a3b8a895a875a5439543a53294a0ba40a6406340a3b9a375a543a043a072b960ba40a3b9a395a5439543a243a07260529541654194b064b091b061b0b960ba403240a394a05498b34253a543a24360524351405194b0b9606540b31061b554b1b051 box23860_19_gram62_run0_eq (box23860_19_gram62_run32_eq)

def box23860_19_gram62 : Tree 12 := .close 50 0x63a9a3b8a895a875a5439543a53294a0ba40a6406340a3b9a375a543a043a072b960ba40a3b9a395a5439543a243a07260529541654194b064b091b061b0b960ba403240a394a05498b34253a543a24360524351405194b0b9606540b31061b554b1b051
private theorem box23860_19_gram62_checked : box23860_19_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram60_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram62_run (by decide +kernel)

def box23860_19_gram60 : Tree 12 := .split 23 0xa243a072a394ba647053a243a37294b064b0b960321073854253605270324351b051405132502150654095305310 1 11 (108855463881572) box23860_19_gram61 box23860_19_gram62
private theorem box23860_19_gram60_checked : box23860_19_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram59_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram60_run box23860_19_gram60_left_eq box23860_19_gram60_right_eq box23860_19_gram61_checked box23860_19_gram62_checked

private def box23860_19_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram59_right.bind (run row23860Orientation.signs 13 0x3210ba642153a243a37232107385425343514051215095305310))).map Grid.toRows)
private def box23860_19_gram63_run0 : Option (Grid 12) := box23860_19_gram63_run0Rows.map Grid.ofRows
private theorem box23860_19_gram63_run0_eq : (box23860_19_gram59_right.bind (run row23860Orientation.signs 13 0x3210ba642153a243a37232107385425343514051215095305310)) = box23860_19_gram63_run0 := by decide +kernel

private theorem box23860_19_gram63_run : box23860_19_gram59_right.bind (run row23860Orientation.signs 13 0x3210ba642153a243a37232107385425343514051215095305310) = box23860_19_gram63_run0 :=
  box23860_19_gram63_run0_eq

private def box23860_19_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram63_run0 0 0 1 11 (108855463881572) false).map Grid.toRows)
private def box23860_19_gram63_left : Option (Grid 12) := box23860_19_gram63_leftRows.map Grid.ofRows
private theorem box23860_19_gram63_left_eq : splitChild? row23860Orientation.signs box23860_19_gram63_run0 0 0 1 11 (108855463881572) false = box23860_19_gram63_left := by decide +kernel

private def box23860_19_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram63_run0 0 0 1 11 (108855463881572) true).map Grid.toRows)
private def box23860_19_gram63_right : Option (Grid 12) := box23860_19_gram63_rightRows.map Grid.ofRows
private theorem box23860_19_gram63_right_eq : splitChild? row23860Orientation.signs box23860_19_gram63_run0 0 0 1 11 (108855463881572) true = box23860_19_gram63_right := by decide +kernel

private def box23860_19_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram63_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87595a3a543954394b094a0ba40a3b9a3b8a875a543a072ba40a3b9a0b9a395a543a243a072ba40a395a543a243a07270323240a39498b3a243a37243514051954194b091b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_19_gram64_run0 : Option (Grid 12) := box23860_19_gram64_run0Rows.map Grid.ofRows
private theorem box23860_19_gram64_run0_eq : (box23860_19_gram63_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87595a3a543954394b094a0ba40a3b9a3b8a875a543a072ba40a3b9a0b9a395a543a243a072ba40a395a543a243a07270323240a39498b3a243a37243514051954194b091b0b9603240425385b154b1b351b051)) = box23860_19_gram64_run0 := by decide +kernel

private def box23860_19_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram64_run0.bind (run row23860Orientation.signs 13 0x43a9a3b8a895a87595a3a543954394b094a0ba40a3b9a3b8a875))).map Grid.toRows)
private def box23860_19_gram64_run32 : Option (Grid 12) := box23860_19_gram64_run32Rows.map Grid.ofRows
private theorem box23860_19_gram64_run32_eq : (box23860_19_gram64_run0.bind (run row23860Orientation.signs 13 0x43a9a3b8a895a87595a3a543954394b094a0ba40a3b9a3b8a875)) = box23860_19_gram64_run32 := by decide +kernel

private theorem box23860_19_gram64_run : box23860_19_gram63_left.bind (run row23860Orientation.signs 45 0x43a9a3b8a895a87595a3a543954394b094a0ba40a3b9a3b8a875a543a072ba40a3b9a0b9a395a543a243a072ba40a395a543a243a07270323240a39498b3a243a37243514051954194b091b0b9603240425385b154b1b351b051) = box23860_19_gram64_run32 :=
  run_from_eq row23860Orientation.signs 32 13 0x43a9a3b8a895a87595a3a543954394b094a0ba40a3b9a3b8a875a543a072ba40a3b9a0b9a395a543a243a072ba40a395a543a243a07270323240a39498b3a243a37243514051954194b091b0b9603240425385b154b1b351b051 box23860_19_gram64_run0_eq (box23860_19_gram64_run32_eq)

def box23860_19_gram64 : Tree 12 := .close 45 0x43a9a3b8a895a87595a3a543954394b094a0ba40a3b9a3b8a875a543a072ba40a3b9a0b9a395a543a243a072ba40a395a543a243a07270323240a39498b3a243a37243514051954194b091b0b9603240425385b154b1b351b051
private theorem box23860_19_gram64_checked : box23860_19_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram63_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram64_run (by decide +kernel)

private def box23860_19_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram63_right.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a0726340a3b963a9a3b8a895a87598b3a5439543a243a532954194b064b091b094a0b960ba40a6403240a3b9a0b9a395a543a243a072604264b0b960ba404253a243a072604270323240a394a243a37243514051954194b091b0b960425354b1b351b051))).map Grid.toRows)
private def box23860_19_gram65_run0 : Option (Grid 12) := box23860_19_gram65_run0Rows.map Grid.ofRows
private theorem box23860_19_gram65_run0_eq : (box23860_19_gram63_right.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a0726340a3b963a9a3b8a895a87598b3a5439543a243a532954194b064b091b094a0b960ba40a6403240a3b9a0b9a395a543a243a072604264b0b960ba404253a243a072604270323240a394a243a37243514051954194b091b0b960425354b1b351b051)) = box23860_19_gram65_run0 := by decide +kernel

private def box23860_19_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram65_run0.bind (run row23860Orientation.signs 23 0xa06464a3a693a6436043a0726340a3b963a9a3b8a895a87598b3a5439543a243a532954194b064b091b094a0b960))).map Grid.toRows)
private def box23860_19_gram65_run32 : Option (Grid 12) := box23860_19_gram65_run32Rows.map Grid.ofRows
private theorem box23860_19_gram65_run32_eq : (box23860_19_gram65_run0.bind (run row23860Orientation.signs 23 0xa06464a3a693a6436043a0726340a3b963a9a3b8a895a87598b3a5439543a243a532954194b064b091b094a0b960)) = box23860_19_gram65_run32 := by decide +kernel

private theorem box23860_19_gram65_run : box23860_19_gram63_right.bind (run row23860Orientation.signs 55 0xa06464a3a693a6436043a0726340a3b963a9a3b8a895a87598b3a5439543a243a532954194b064b091b094a0b960ba40a6403240a3b9a0b9a395a543a243a072604264b0b960ba404253a243a072604270323240a394a243a37243514051954194b091b0b960425354b1b351b051) = box23860_19_gram65_run32 :=
  run_from_eq row23860Orientation.signs 32 23 0xa06464a3a693a6436043a0726340a3b963a9a3b8a895a87598b3a5439543a243a532954194b064b091b094a0b960ba40a6403240a3b9a0b9a395a543a243a072604264b0b960ba404253a243a072604270323240a394a243a37243514051954194b091b0b960425354b1b351b051 box23860_19_gram65_run0_eq (box23860_19_gram65_run32_eq)

def box23860_19_gram65 : Tree 12 := .close 55 0xa06464a3a693a6436043a0726340a3b963a9a3b8a895a87598b3a5439543a243a532954194b064b091b094a0b960ba40a6403240a3b9a0b9a395a543a243a072604264b0b960ba404253a243a072604270323240a394a243a37243514051954194b091b0b960425354b1b351b051
private theorem box23860_19_gram65_checked : box23860_19_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram63_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram65_run (by decide +kernel)

def box23860_19_gram63 : Tree 12 := .split 13 0x3210ba642153a243a37232107385425343514051215095305310 1 11 (108855463881572) box23860_19_gram64 box23860_19_gram65
private theorem box23860_19_gram63_checked : box23860_19_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram59_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram63_run box23860_19_gram63_left_eq box23860_19_gram63_right_eq box23860_19_gram64_checked box23860_19_gram65_checked

def box23860_19_gram59 : Tree 12 := .split 2 0xa5b454b1 0 5 (197231533176521) box23860_19_gram60 box23860_19_gram63
private theorem box23860_19_gram59_checked : box23860_19_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram51_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram59_run box23860_19_gram59_left_eq box23860_19_gram59_right_eq box23860_19_gram60_checked box23860_19_gram63_checked

def box23860_19_gram51 : Tree 12 := .split 1 0x4350 1 11 (103189187650852) box23860_19_gram52 box23860_19_gram59
theorem box23860_19_gram51_checked : box23860_19_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram41_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram51_run box23860_19_gram51_left_eq box23860_19_gram51_right_eq box23860_19_gram52_checked box23860_19_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
